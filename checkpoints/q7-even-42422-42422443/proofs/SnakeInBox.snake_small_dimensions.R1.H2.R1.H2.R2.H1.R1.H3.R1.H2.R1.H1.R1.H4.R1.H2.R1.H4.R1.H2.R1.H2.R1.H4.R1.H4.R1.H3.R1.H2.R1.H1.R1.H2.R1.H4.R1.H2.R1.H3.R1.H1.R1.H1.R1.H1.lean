import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s27436 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 129750157590584) (lf 57349)) (node (lf 10805813401) (lf 9298275989428408090648) (lf 10805813401) (lf 10805813401)) (node (lf 12249124496039062568972) (lf 1004384090159480844) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1126035163082014898) (lf 115456506323026) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 11476770955) (lf 11678277678) (lf 11476770955) (lf 11476770955)) (node (lf 57728185999369) (lf 138550143057966) (lf 57728185999369) (lf 57728185999369)) (node (lf 8120967193) (lf 1004418175557320724) (lf 8120967193) (lf 8120967193)) (node (lf 1139548160517701820) (lf 1044942872669356040) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1220629) (lf 136353670520952) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 1116988373153185838) (lf 135801968418983) (lf 135801968418983)) (node (lf 843877) (lf 860290894329774122) (lf 843877) (lf 843877)) (node (lf 3195157) (lf 6936714443421567451156) (lf 3195157) (lf 3195157))) (node (node (lf 8043618171440365453450) (lf 7084306412609045069848) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1153027620231151776) (lf 1117015867118256224) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282196226605860028456) (lf 990896933999181884) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3391821) (lf 7748515306650433257508) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597575) (lf 13087408144) (lf 7748524331441874059332) (lf 1597575)) (node (lf 1368227) (lf 116558702149660) (lf 1368227) (lf 1368227)) (node (lf 1695889) (lf 1004406080392364044) (lf 1695889) (lf 1695889)) (node (lf 16577880279) (lf 76969572139016) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321394720901) (lf 1597552) (lf 86321394720901) (lf 86321394720901)) (node (lf 1053944579064422562) (lf 113262583201856) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 138003407855819) (lf 90166329278500) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023647) (lf 666609718449569804) (lf 2023647) (lf 2023647))) (node (node (lf 14295441557) (lf 1135043458626453624) (lf 14295441557) (lf 14295441557)) (node (lf 66524816023577) (lf 8265123232001670463546) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925351) (lf 1062954526829281322) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 945837291111645204) (lf 3227941) (lf 3227941))) (node (node (lf 121506572230805) (lf 138548666662936) (lf 121506572230805) (lf 121506572230805)) (node (lf 1459221259480481796) (lf 1135030259722092640) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726091) (lf 1004418178778546244) (lf 15906726091) (lf 15906726091)) (node (lf 3211609) (lf 1062939679798427684) (lf 3211609) (lf 3211609)))) (node (node (node (lf 10000375941) (lf 878297595049787416) (lf 8560199086184591867974) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 14228455464) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8929188018558074372242) (lf 1044912086343999500) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17181909224) (lf 846766893925957640) (lf 17181909224) (lf 17181909224))) (node (node (lf 13892722831) (lf 1135014320159031342) (lf 13892722831) (lf 13892722831)) (node (lf 4362461201) (lf 13825343566) (lf 4362461201) (lf 4362461201)) (node (lf 68725718491165) (lf 1004423674189283364) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249050873) (lf 882782497342423052) (lf 17249050873) (lf 17249050873))) (node (node (lf 14429642899) (lf 105562780467216) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 963883575726948428) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693637) (lf 1062954527366152242) (lf 7315693637) (lf 7315693637)) (node (lf 3424567) (lf 882786898610257940) (lf 3424567) (lf 3424567))) (node (node (lf 8117414157133615890572) (lf 7896071238244798824472) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630405) (lf 12818251784) (lf 1630405) (lf 1630405)) (node (lf 138554371817700) (lf 945864779774967878) (lf 138554371817700) (lf 138554371817700)) (node (lf 3473761) (lf 8560136024794692288562) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13356032135) (lf 13087506460) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241189) (lf 963886879764824104) (lf 57727112241189) (lf 57727112241189)) (node (lf 5839151127) (lf 105013293023252) (lf 5839151127) (lf 5839151127)) (node (lf 68727329366109) (lf 111055640920072) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1812111379) (lf 119859854393420) (lf 1812111379) (lf 1812111379)) (node (lf 16308986035) (lf 136354475212896) (lf 16308986035) (lf 16308986035)) (node (lf 1135030266232520860) (lf 1004410480183771174) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3350935) (lf 882782500563746828) (lf 3350935) (lf 3350935))) (node (node (lf 10738671766) (lf 1116971880478769168) (lf 10738671766) (lf 10738671766)) (node (lf 16980091037) (lf 1117015860944044108) (lf 16980091037) (lf 16980091037)) (node (lf 16040927463) (lf 127550328922168) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 7231925407792333471780) (lf 3547567) (lf 3547567))) (node (node (lf 1564823) (lf 1008922874964869144) (lf 1564823) (lf 1564823)) (node (lf 1053962173398212802) (lf 122609640030216) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211053) (lf 990902975072010314) (lf 7584211053) (lf 7584211053)) (node (lf 3244397) (lf 1062957271447273528) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 155655) (lf 3416479) (lf 7453376421863937851452) (lf 155655)) (node (lf 10805780625) (lf 100066027552796) (lf 10805780625) (lf 10805780625)) (node (lf 61028197556295) (lf 860278797688422412) (lf 61028197556295) (lf 61028197556295)) (node (lf 1675407239156768882) (lf 1044957723861254236) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 11476885643) (lf 12886237248) (lf 11476885643) (lf 11476885643)) (node (lf 127554691580068) (lf 123157516910646) (lf 127554691580068) (lf 127554691580068)) (node (lf 189124053745688) (lf 1044916484390510612) (lf 189124053745688) (lf 189124053745688)) (node (lf 1007727) (lf 1062960569982205960) (lf 1007727) (lf 1007727))) (node (node (lf 1243008891927830546) (lf 117660831318102) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 1107989974220161190) (lf 8265105211006091182126) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 876647) (lf 1004410480452206634) (lf 876647) (lf 876647)) (node (lf 3375389) (lf 6936723450620822208532) (lf 3375389) (lf 3375389))) (node (node (lf 18143888187405) (lf 95667712540696) (lf 18143888187405) (lf 18143888187405)) (node (lf 565315) (lf 981902374027870294) (lf 565315) (lf 565315)) (node (lf 136904835899561) (lf 1062954528037240892) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440975) (lf 7453376408669798318116) (lf 3440975) (lf 3440975)))) (node (node (node (lf 7158066364012550996100) (lf 107212048007184) (lf 8117477227315245695044) (lf 7158066364012550996100)) (node (lf 1315073083908046852) (lf 7896134290838605381660) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1728595) (lf 891817738975625228) (lf 1728595) (lf 1728595)) (node (lf 9150697582724241866934) (lf 990868890009567240) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85771571798154) (lf 16644595832) (lf 85771571798154) (lf 85771571798154)) (node (lf 1433647) (lf 123158187999296) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029609626) (lf 882795693293994020) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445859000902036996286) (lf 7305649320498383061004) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 7822122132367603810436) (lf 6715299469142098378768) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 33539064487979) (lf 1116998268757835840) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990891) (lf 122607492333618) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 81371645542420) (lf 3162407) (lf 3162407))) (node (node (lf 88521223348365) (lf 954858788715085848) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026937276495052932) (lf 105012755791880) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846250187) (lf 1044942872669577284) (lf 16846250187) (lf 16846250187)) (node (lf 3359067) (lf 1062940778772758566) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221666949) (lf 89620398833688) (lf 1044943972986585158) (lf 13221666949)) (node (lf 100616656707719) (lf 11275206696) (lf 100616656707719) (lf 100616656707719)) (node (lf 121510330785941) (lf 1062972117002059788) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599027) (lf 90167738400776) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706439) (lf 1008913531129298998) (lf 13892706439) (lf 13892706439)) (node (lf 7583834153) (lf 15034122336) (lf 7583834153) (lf 7583834153)) (node (lf 139103322218715) (lf 1062954526426628132) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249018049) (lf 1062926485121597452) (lf 17249018049) (lf 17249018049))) (node (node (lf 7896026202252887867526) (lf 117657408552976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723839311931) (lf 123159530176588) (lf 68723839311931) (lf 68723839311931)) (node (lf 6778560549) (lf 107764957872184) (lf 6778560549) (lf 6778560549)) (node (lf 3326265) (lf 8707773011286746021908) (lf 3326265) (lf 3326265))) (node (node (lf 221199) (lf 9298023787849274884120) (lf 221199) (lf 221199)) (node (lf 15570878660) (lf 122608163454984) (lf 15570878660) (lf 15570878660)) (node (lf 138554371817700) (lf 1004423676470984774) (lf 138554371817700) (lf 138554371817700)) (node (lf 3162467) (lf 891810590539431986) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9739988966106397196292) (lf 116561320050716) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 31338833174537) (lf 9150548923247225389096) (lf 31338833174537) (lf 31338833174537)) (node (lf 103367511432038389123694614) (lf 1004406080929234964) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 114852675792889672658288700) (lf 129749620293640) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5570256915) (lf 138546787221539) (lf 5570256915) (lf 5570256915)) (node (lf 12013838485) (lf 138555109113976) (lf 12013838485) (lf 12013838485)) (node (lf 794719) (lf 945860936248999974) (lf 794719) (lf 794719)) (node (lf 3260681) (lf 7748542315054057996300) (lf 3260681) (lf 3260681))) (node (node (lf 3959660571) (lf 9150548910053085855760) (lf 3959660571) (lf 3959660571)) (node (lf 516155) (lf 8265105228598277226574) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 12818743352) (lf 16040911015) (lf 16040911015)) (node (lf 3260741) (lf 846766893926121508) (lf 3260741) (lf 3260741))) (node (node (lf 8191210140627507527822) (lf 8265105198911463276568) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478159274122) (lf 127550328659976) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990771) (lf 1062960575552520266) (lf 1990771) (lf 1990771)) (node (lf 3441009) (lf 1062958370958917688) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 8560199080687033729084) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 14228357148) (lf 15100813457) (lf 15100813457)) (node (lf 12322920488879339913230) (lf 1004396184787566604) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2023543) (lf 1062977062656868447) (lf 2023543) (lf 2023543))) (node (node (lf 1155085) (lf 1736899) (lf 1155085) (lf 1155085)) (node (lf 32438747488267) (lf 105565599039546) (lf 32438747488267) (lf 32438747488267)) (node (lf 67626206978075) (lf 105013293514772) (lf 67626206978075) (lf 67626206978075)) (node (lf 2105583) (lf 1062977062656868360) (lf 2105583) (lf 2105583))) (node (node (lf 10268876947) (lf 1008926176385433690) (lf 10268876947) (lf 10268876947)) (node (lf 35737953558569) (lf 9150593962542034059310) (lf 35737953558569) (lf 35737953558569)) (node (lf 942147) (lf 909832139498405930) (lf 942147) (lf 942147)) (node (lf 3359007) (lf 765693308298412052) (lf 3359007) (lf 3359007))) (node (node (lf 51129237020685) (lf 10201169944) (lf 51129237020685) (lf 51129237020685)) (node (lf 1614019) (lf 9150593984532266614870) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 891820491177246788) (lf 1925227) (lf 1925227)) (node (lf 3162451) (lf 7748542328248197529636) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2483101701) (lf 981891930814890000) (lf 8560235113882099269700) (lf 2483101701)) (node (lf 1315106069256880132) (lf 8265105201110486532124) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12470512453668770955282) (lf 909832137485139980) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528306077753) (lf 81367618715656) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3154255887) (lf 107214061273134) (lf 3154255887) (lf 3154255887)) (node (lf 131403384938639) (lf 14362001484) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725987057755) (lf 1004411579561197604) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067553) (lf 8707601870102859120652) (lf 8658067553) (lf 8658067553))) (node (node (lf 3691192343) (lf 684626315713904656) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550665754) (lf 8265105220901695832128) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990819) (lf 1004411580500721714) (lf 1990819) (lf 1990819)) (node (lf 3326251) (lf 7748479269057321205780) (lf 3326251) (lf 3326251))) (node (node (lf 121506572181645) (lf 9150368770466037219352) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027664488512300269574) (lf 122605478772744) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1941613) (lf 1062972120760156228) (lf 1941613) (lf 1941613)) (node (lf 3490139) (lf 1062942977796014122) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4764803079) (lf 963859940656201752) (lf 8707854105766852788298) (lf 4764803079)) (node (lf 8486322024707362447522) (lf 954863187835404328) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 990909030104334484) (lf 860277698713649172) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846315739) (lf 93462246801416) (lf 16846315739) (lf 16846315739))) (node (node (lf 1140973577) (lf 963877535123947578) (lf 1140973577) (lf 1140973577)) (node (lf 1369155862459121680) (lf 119861129461846) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 139103053766813) (lf 122606553301028) (lf 139103053766813) (lf 139103053766813)) (node (lf 3187075) (lf 8560136003903971360780) (lf 3187075) (lf 3187075))) (node (node (lf 31337759285257) (lf 136349106503696) (lf 31337759285257) (lf 31337759285257)) (node (lf 1423205656265465884) (lf 117655261069388) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 15906676933) (lf 108858027065400) (lf 15906676933) (lf 15906676933)) (node (lf 3522875) (lf 8560280123490093989908) (lf 3522875) (lf 3522875))) (node (node (lf 1319055) (lf 1116976278525280280) (lf 1319055) (lf 1319055)) (node (lf 43435877294091) (lf 108864469516296) (lf 43435877294091) (lf 43435877294091)) (node (lf 7584211023) (lf 1062958370959122502) (lf 7584211023) (lf 7584211023)) (node (lf 3309923) (lf 909830483788398648) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9740061028098951421956) (lf 107212853608476) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 2751766537) (lf 102266258800686) (lf 2751766537) (lf 2751766537)) (node (lf 1108007568553951430) (lf 891817739512496148) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224653533) (lf 909830483788398600) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10403094675) (lf 1008919579315667022) (lf 10403094675) (lf 10403094675)) (node (lf 11946721428) (lf 9297978763947629002798) (lf 11946721428) (lf 11946721428)) (node (lf 1843423) (lf 1044940128051331110) (lf 1843423) (lf 1843423)) (node (lf 3195149) (lf 909804098328018956) (lf 3195149) (lf 3195149))) (node (node (lf 10537361547) (lf 85772107743256) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 9298276019115222040654) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 882808887433527356) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211591) (lf 1044925280483213348) (lf 3211591) (lf 3211591))) (node (node (lf 4362346525) (lf 8265123213309972791320) (lf 4362346525) (lf 4362346525)) (node (lf 59929625469003) (lf 129755190755336) (lf 59929625469003) (lf 59929625469003)) (node (lf 7852679219) (lf 1004423677276291154) (lf 7852679219) (lf 7852679219)) (node (lf 3178869) (lf 990907372917112888) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 8707908141265799938108) (lf 1335429)) (node (lf 319523) (lf 136349911810076) (lf 319523) (lf 319523)) (node (lf 16040714439) (lf 76972189745164) (lf 16040714439) (lf 16040714439)) (node (lf 16712130803) (lf 127558315049064) (lf 16712130803) (lf 16712130803))) (node (node (lf 42333143965709) (lf 15033983072) (lf 42333143965709) (lf 42333143965709)) (node (lf 129205167055019) (lf 123157785346106) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510733439179) (lf 860280998322323492) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056431) (lf 7231790286609372577804) (lf 2056431) (lf 2056431))) (node (node (lf 10537345173) (lf 123158389456992) (lf 10537345173) (lf 10537345173)) (node (lf 66524279136297) (lf 9298023804341949300790) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925349) (lf 990896932791222314) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 846758097833099284) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663781805736280084) (lf 119856968712216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 9298167939321234718810) (lf 1613893) (lf 1613893)) (node (lf 8255266891) (lf 1004413780731969604) (lf 8255266891) (lf 8255266891)) (node (lf 3293523) (lf 945846089486581796) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4630618117) (lf 1135014318145765392) (lf 8707854102468317904964) (lf 4630618117)) (node (lf 1026913085091496068) (lf 102265856147496) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 133605361361107) (lf 945832893937762316) (lf 133605361361107) (lf 133605361361107)) (node (lf 140754200477928) (lf 1062930883167813640) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 5301985295) (lf 981891932828155950) (lf 5301985295) (lf 5301985295)) (node (lf 1071961176664227982) (lf 16643981388) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725718605853) (lf 945860936114782244) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034753) (lf 6936777489418304241676) (lf 8658034753) (lf 8658034753))) (node (node (lf 10268893319) (lf 92368640737296) (lf 10268893319) (lf 10268893319)) (node (lf 102816351084699) (lf 1008911877164236864) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852597349) (lf 990896933328093234) (lf 7852597349) (lf 7852597349)) (node (lf 3162419) (lf 846758101591228436) (lf 3162419) (lf 3162419))) (node (node (lf 8117288054694580748428) (lf 7896044216647034552344) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13893165191) (lf 122606686879752) (lf 13893165191) (lf 13893165191)) (node (lf 110016824881924623630630988) (lf 909835989198389318) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3318163) (lf 909824986230226994) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 107212585173016) (lf 8560280157574954451026) (lf 11208351879)) (node (lf 1384489) (lf 954868685393625128) (lf 1384489) (lf 1384489)) (node (lf 120960574849172) (lf 860280997248581652) (lf 120960574849172) (lf 120960574849172)) (node (lf 16846119099) (lf 945853783786012680) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805715085) (lf 1116999922857476160) (lf 10805715085) (lf 10805715085)) (node (lf 12550856883) (lf 138552827412566) (lf 12550856883) (lf 12550856883)) (node (lf 139103053717661) (lf 105014500982822) (lf 139103053717661) (lf 139103053717661)) (node (lf 3285391) (lf 7748515293456293724172) (lf 3285391) (lf 3285391))) (node (node (lf 87971199107220) (lf 9150368766067990708240) (lf 87971199107220) (lf 87971199107220)) (node (lf 139100906021021) (lf 119854284357708) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892455) (lf 120959097602104) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 1062930883705405460) (lf 3408193) (lf 3408193))) (node (node (lf 1269903) (lf 8043708241229526974488) (lf 1269903) (lf 1269903)) (node (lf 99740291179273090748661770) (lf 111057050353672) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 122608835002438) (lf 16040943791) (lf 16040943791)) (node (lf 3260777) (lf 891820483057057848) (lf 3260777) (lf 3260777)))) (node (node (node (lf 2885804043) (lf 13087604776) (lf 2885804043) (lf 2885804043)) (node (lf 57727112224777) (lf 14228504622) (lf 57727112224777) (lf 57727112224777)) (node (lf 9076798001593970114710) (lf 909808494965243924) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606910172) (lf 1062952873400696840) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14161207443) (lf 117661972848726) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 7896071250339426730030) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843297) (lf 105014501474342) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 8707854071681992327180) (lf 3326221) (lf 3326221))) (node (node (lf 14698111123) (lf 8264843990133075312664) (lf 14698111123) (lf 14698111123)) (node (lf 4362575929) (lf 1008926177526284378) (lf 4362575929) (lf 4362575929)) (node (lf 108807751488355205487820840) (lf 909830485197799484) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3342663) (lf 8707709969688055742500) (lf 3342663) (lf 3342663))) (node (node (lf 6509830169) (lf 9150593950447406153752) (lf 6509830169) (lf 6509830169)) (node (lf 51132458639373) (lf 7785406472) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880243) (lf 1062964968028889170) (lf 16577880243) (lf 16577880243)) (node (lf 3309941) (lf 1062970465587003448) (lf 3309941) (lf 3309941)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 7305793462074738245692) (lf 90117)) (node (lf 10805813393) (lf 92369446043676) (lf 10805813393) (lf 10805813393)) (node (lf 12249124504285601153036) (lf 860277698176778252) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727597867123) (lf 122609640308818) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13624254603) (lf 11677491246) (lf 13624254603) (lf 13624254603)) (node (lf 128104447402149) (lf 105565330604086) (lf 128104447402149) (lf 128104447402149)) (node (lf 189124053827670) (lf 990896931314827284) (lf 189124053827670) (lf 189124053827670)) (node (lf 1153060608667254972) (lf 1062957271447273480) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 15944596496403) (lf 138552693776508) (lf 15944596496403) (lf 15944596496403)) (node (lf 135801968418967) (lf 9150512897748741242926) (lf 135801968418967) (lf 135801968418967)) (node (lf 876645) (lf 1004406082405629994) (lf 876645) (lf 876645)) (node (lf 3277077) (lf 8560027921910960783380) (lf 3277077) (lf 3277077))) (node (node (lf 1286173) (lf 7895963151853741735960) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151776) (lf 136353669906544) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16712016103) (lf 1004423675799896124) (lf 16712016103) (lf 16712016103)) (node (lf 3490125) (lf 8560172045895129923620) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1204363) (lf 878297594512916496) (lf 8707755023276515573828) (lf 1204363)) (node (lf 1400995) (lf 963856087936237596) (lf 1400995) (lf 1400995)) (node (lf 15101190289) (lf 882810539720867852) (lf 15101190289) (lf 15101190289)) (node (lf 16577880247) (lf 846753699786227720) (lf 16577880247) (lf 16577880247))) (node (node (lf 702640716170477700) (lf 16643981347) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1053937981793255562) (lf 14228652096) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 9224371956933029675210) (lf 122606552809508) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023615) (lf 738667308461096972) (lf 2023615) (lf 2023615))) (node (node (lf 10537312389) (lf 5756068777307456864272) (lf 10537312389) (lf 10537312389)) (node (lf 66524279021593) (lf 9298140900131284402234) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990887) (lf 105014769909802) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 990873288056438804) (lf 3260709) (lf 3260709))) (node (node (lf 103914386186381) (lf 6715398552731947221016) (lf 103914386186381) (lf 103914386186381)) (node (lf 11953940561512599404548) (lf 1135043453861691504) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906726059) (lf 990899676537126980) (lf 15906726059) (lf 15906726059)) (node (lf 3277145) (lf 801732000922091558) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11074117765) (lf 878301993096364056) (lf 8707773038774536716358) (lf 11074117765)) (node (lf 100617059377319) (lf 117659019165736) (lf 100617059377319) (lf 100617059377319)) (node (lf 8929206032956583854226) (lf 1044957718492545036) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389615707) (lf 882795691481792520) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745222795) (lf 878307492667850806) (lf 11745222795) (lf 11745222795)) (node (lf 7583834159) (lf 136353267253326) (lf 7583834159) (lf 7583834159)) (node (lf 12839492374438441861196) (lf 1044940127917113380) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 17249050849) (lf 909804095509299212) (lf 17249050849) (lf 17249050849))) (node (node (lf 12282159239) (lf 9664299024) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150619963546) (lf 981897974504865868) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315693605) (lf 105015306780722) (lf 7315693605) (lf 7315693605)) (node (lf 3506487) (lf 8560181044298291658772) (lf 3506487) (lf 3506487))) (node (node (lf 270363) (lf 8265006119719660945432) (lf 270363) (lf 270363)) (node (lf 15637995717) (lf 6375800840) (lf 15637995717) (lf 15637995717)) (node (lf 138554371817700) (lf 1004418178912763974) (lf 138554371817700) (lf 138554371817700)) (node (lf 3490145) (lf 7305793456577180106802) (lf 3490145) (lf 3490145)))) (node (node (node (lf 891803995751956615) (lf 878301993364799516) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 3825541159) (lf 1008922876038610984) (lf 3825541159) (lf 3825541159)) (node (lf 7986667591) (lf 81370236256276) (lf 7986667591) (lf 7986667591)) (node (lf 68727329366077) (lf 115454224302088) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3422724115) (lf 123158389325900) (lf 3422724115) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 138553498501216) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1135028616763703452) (lf 891817740720455718) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3178761) (lf 7453376395475658784780) (lf 3178761) (lf 3178761))) (node (node (lf 10738671764) (lf 963886878154211344) (lf 10738671764) (lf 10738671764)) (node (lf 1135012671898730652) (lf 138546787516492) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16577798375) (lf 129755190755384) (lf 16577798375) (lf 16577798375)) (node (lf 3178821) (lf 7305712384087305895972) (lf 3178821) (lf 3178821))) (node (node (lf 1826967) (lf 116558434009112) (lf 1826967) (lf 1826967)) (node (lf 981897982089117834) (lf 120959097602056) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584194665) (lf 1004423676739420234) (lf 7584194665) (lf 7584194665)) (node (lf 3342701) (lf 107759924707384) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 286727) (lf 3506557) (lf 8560181066288524214332) (lf 286727)) (node (lf 12953329817) (lf 102265050841116) (lf 12953329817) (lf 12953329817)) (node (lf 43435743043599) (lf 1004393985764278284) (lf 43435743043599) (lf 43435743043599)) (node (lf 1675405039932162148) (lf 1062972122370768988) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 13624369291) (lf 13087801408) (lf 13624369291) (lf 13624369291)) (node (lf 15570641062) (lf 12214730806) (lf 15570641062) (lf 15570641062)) (node (lf 189124053827608) (lf 1044957719029415956) (lf 189124053827608) (lf 189124053827608)) (node (lf 115457138689183988937637950) (lf 1044950569250865160) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1243006692703223812) (lf 1117010363385823267) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1107989974220161174) (lf 963865985285799982) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 942183) (lf 891817740988891178) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 8560036929110215540756) (lf 3391773) (lf 3391773))) (node (node (lf 33537319477269) (lf 100065759117336) (lf 33537319477269) (lf 33537319477269)) (node (lf 581699) (lf 9150566962934502342742) (lf 581699) (lf 581699)) (node (lf 15638241449) (lf 1062972120223285308) (lf 15638241449) (lf 15638241449)) (node (lf 3457359) (lf 7748524313849688014884) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1089541) (lf 927848735286345744) (lf 8560199085085080240196) (lf 1089541)) (node (lf 1315106069458231330) (lf 1008922875233304604) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 12470512453668972421186) (lf 891789698409218060) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2039929) (lf 1044912086343319560) (lf 2039929) (lf 2039929))) (node (node (lf 85771370446980) (lf 16913031292) (lf 85771370446980) (lf 85771370446980)) (node (lf 3154468903) (lf 12885819456) (lf 3154468903) (lf 3154468903)) (node (lf 9224371956382669815962) (lf 1004410480049553444) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105473) (lf 7453223273088327909388) (lf 2105473) (lf 2105473))) (node (node (lf 1237015) (lf 7084234350616960499728) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 9150512907644345892928) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925315) (lf 860290894866645042) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 7231970434992514236436) (lf 3309863) (lf 3309863))) (node (node (lf 121506840682645) (lf 7895990173451506008088) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630279) (lf 76972189384712) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 1044957722250641476) (lf 16846250155) (lf 16846250155)) (node (lf 3391835) (lf 91267250192422) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221798021) (lf 107212584878104) (lf 8560235117180634153034) (lf 13221798021)) (node (lf 127005875314855) (lf 136350717116456) (lf 127005875314855) (lf 127005875314855)) (node (lf 117112149942421) (lf 105012756643852) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980599019) (lf 91263223513096) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892968591) (lf 107214598438966) (lf 13892968591) (lf 13892968591)) (node (lf 7583637521) (lf 1736816) (lf 7583637521) (lf 7583637521)) (node (lf 123709890977949) (lf 1062939679261450276) (lf 123709890977949) (lf 123709890977949)) (node (lf 17248821441) (lf 7231970430594467725324) (lf 17248821441) (lf 17248821441))) (node (node (lf 1253401) (lf 119856431841296) (lf 1253401) (lf 1253401)) (node (lf 68723570860061) (lf 138552693194828) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906709733) (lf 107758515421240) (lf 15906709733) (lf 15906709733)) (node (lf 3359035) (lf 909808496374530068) (lf 3359035) (lf 3359035))) (node (node (lf 86441664369572614215221262) (lf 963853888912982040) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663051) (lf 107764957872136) (lf 1663051) (lf 1663051)) (node (lf 16913375460) (lf 1044943978019749958) (lf 16913375460) (lf 16913375460)) (node (lf 3195235) (lf 909824989048946738) (lf 3195235) (lf 3195235)))) (node (node (node (lf 9740061023700435124228) (lf 963877533110681628) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57728185999399) (lf 9150593959243499175976) (lf 57728185999399) (lf 57728185999399)) (node (lf 135804116164807) (lf 882810540257738772) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672121417788) (lf 7785086984) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5570453523) (lf 138551552344140) (lf 5570453523) (lf 5570453523)) (node (lf 12684927125) (lf 7084369475098456277038) (lf 12684927125) (lf 12684927125)) (node (lf 778331) (lf 1004418176765280294) (lf 778331) (lf 778331)) (node (lf 3293449) (lf 8117477196528920117260) (lf 3293449) (lf 3293449))) (node (node (lf 6107144219) (lf 1008885488885170192) (lf 6107144219) (lf 6107144219)) (node (lf 516151) (lf 963883577471844430) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 7785406520) (lf 16577781959) (lf 16577781959)) (node (lf 3293509) (lf 882795691481956388) (lf 3293509) (lf 3293509))) (node (node (lf 1318945) (lf 963853890657894424) (lf 1318945) (lf 1318945)) (node (lf 51132458688581) (lf 127556167467016) (lf 51132458688581) (lf 51132458688581)) (node (lf 7986913395) (lf 1062972121162809418) (lf 7986913395) (lf 7986913395)) (node (lf 3457393) (lf 990902974870536248) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 8560235109484052758588) (lf 1106053)) (node (lf 15101075617) (lf 117658213859356) (lf 15101075617) (lf 15101075617)) (node (lf 13893198023) (lf 860285394758287372) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 1062977070374420584) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944059559947) (lf 14362894422) (lf 15944059559947) (lf 15944059559947)) (node (lf 10994736874783047434250) (lf 12482871354) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 104575551798932480008470554) (lf 122605479559188) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105567) (lf 127551134302216) (lf 2105567) (lf 2105567))) (node (node (lf 117108257235091) (lf 119859854573658) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953558553) (lf 1116988373153480750) (lf 35737953558553) (lf 35737953558553)) (node (lf 942115) (lf 909820589593149482) (lf 942115) (lf 942115)) (node (lf 3408159) (lf 801722101290909716) (lf 3408159) (lf 3408159))) (node (node (lf 51131384569877) (lf 113259898847256) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630403) (lf 1117010363386036310) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 891820484734795844) (lf 7315742795) (lf 7315742795)) (node (lf 3195219) (lf 8560199067492894195748) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4630585349) (lf 1008913528579162128) (lf 8707809066472044118084) (lf 4630585349)) (node (lf 11342749829) (lf 9150593952646429409308) (lf 11342749829) (lf 11342749829)) (node (lf 120410953392339) (lf 909804096918732812) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121131065) (lf 846758097832804360) (lf 8121131065) (lf 8121131065))) (node (node (lf 5301739535) (lf 927848737299611694) (lf 5301739535) (lf 5301739535)) (node (lf 855780147877691534) (lf 14630469708) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332555816989) (lf 909832139095752740) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067521) (lf 738667312487628812) (lf 8658067521) (lf 8658067521))) (node (node (lf 5838675991) (lf 9150269686876188377104) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550600218) (lf 963875880890449984) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8929278100447367282850) (lf 909832140035276850) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506479) (lf 8117414150532183326740) (lf 3506479) (lf 3506479))) (node (node (lf 121508719730837) (lf 7084369463003828371480) (lf 121508719730837) (lf 121508719730837)) (node (lf 12027736546106338197510) (lf 105014366601224) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930667) (lf 107764958265412) (lf 68727060930667) (lf 68727060930667)) (node (lf 3539291) (lf 8560172049193664806954) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2617368583) (lf 963877532842246168) (lf 8707908148962381332554) (lf 2617368583)) (node (lf 8486285992611741450374) (lf 8264961092519480180776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120960574963860) (lf 1004392886789505044) (lf 120960574963860) (lf 120960574963860)) (node (lf 16846315707) (lf 97860293378056) (lf 16846315707) (lf 16846315707))) (node (node (lf 1140957193) (lf 1008913531397734458) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 123159664394326) (lf 1466419) (lf 1466419)) (node (lf 139103322218709) (lf 860280998456541222) (lf 139103322218709) (lf 139103322218709)) (node (lf 3195139) (lf 846753703544717324) (lf 3195139) (lf 3195139))) (node (node (lf 1677893641) (lf 138548129792016) (lf 1677893641) (lf 1677893641)) (node (lf 12953559227) (lf 1117010363385823308) (lf 12953559227) (lf 12953559227)) (node (lf 15906676901) (lf 122608834625592) (lf 15906676901) (lf 15906676901)) (node (lf 3277117) (lf 990873289667346452) (lf 3277117) (lf 3277117))) (node (node (lf 1564833) (lf 1134990677303197720) (lf 1564833) (lf 1564833)) (node (lf 58829979623499) (lf 108858027065352) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584210991) (lf 1062972120894373958) (lf 7584210991) (lf 7584210991)) (node (lf 3178857) (lf 1044938474622779448) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1138699) (lf 1116999920441557020) (lf 1138699) (lf 1138699)) (node (lf 7046766629) (lf 105564793733166) (lf 7046766629) (lf 7046766629)) (node (lf 999917328870719638) (lf 891794096455729172) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304224653501) (lf 945859281344233480) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12013707411) (lf 113262784806990) (lf 12013707411) (lf 12013707411)) (node (lf 103366039732372) (lf 9297996778346138517550) (lf 103366039732372) (lf 103366039732372)) (node (lf 1827035) (lf 1044957720237375526) (lf 1827035) (lf 1827035)) (node (lf 3244301) (lf 8560235083095773691916) (lf 3244301) (lf 3244301))) (node (node (lf 12550643867) (lf 7084252369413516525592) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 981902380738756694) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 891816085010505788) (lf 1908841) (lf 1908841)) (node (lf 3227975) (lf 1062939679261130788) (lf 3227975) (lf 3227975))) (node (node (lf 6509830173) (lf 9150566928849641881624) (lf 6509830173) (lf 6509830173)) (node (lf 51132458688525) (lf 129749620613128) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255332403) (lf 1044950575089516626) (lf 8255332403) (lf 8255332403)) (node (lf 3195253) (lf 1044950569250865208) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1597573) (lf 878285499884830736) (lf 1044938475428446268) (lf 1597573)) (node (lf 352291) (lf 138548935098396) (lf 352291) (lf 352291)) (node (lf 13893165199) (lf 122604942196748) (lf 13893165199) (lf 13893165199)) (node (lf 16712130791) (lf 129755190820972) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887797105876965343236) (lf 917539) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 129204361715851) (lf 12483166266) (lf 129204361715851) (lf 129204361715851)) (node (lf 121510733439131) (lf 860285396368900132) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056415) (lf 7453151215494289850380) (lf 2056415) (lf 2056415))) (node (node (lf 117108525703317) (lf 1117015865977405536) (lf 117108525703317) (lf 117108525703317)) (node (lf 66524279136281) (lf 963870381587398710) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990885) (lf 1004423674591936554) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 882786895388934164) (lf 3522847) (lf 3522847))) (node (node (lf 85837127663781805736280076) (lf 123155503644696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459221259950268482) (lf 1135026961187209306) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 7181262891) (lf 945863679390810175) (lf 7181262891) (lf 7181262891)) (node (lf 3342675) (lf 8560280132286187012132) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2483200005) (lf 878287699444989976) (lf 8707908145663846449220) (lf 2483200005)) (node (lf 1368103) (lf 105564391079976) (lf 1368103) (lf 1368103)) (node (lf 133605092909203) (lf 1004418175020449804) (lf 133605092909203) (lf 133605092909203)) (node (lf 17181909238) (lf 81371645247496) (lf 17181909238) (lf 17181909238))) (node (node (lf 9731956875) (lf 1008913530592428078) (lf 9731956875) (lf 9731956875)) (node (lf 4362461225) (lf 16912449612) (lf 4362461225) (lf 4362461225)) (node (lf 68725987057741) (lf 945846088077295652) (lf 68725987057741) (lf 68725987057741)) (node (lf 8657969249) (lf 7231925394598193938444) (lf 8657969249) (lf 8657969249))) (node (node (lf 12282175639) (lf 95667175669776) (lf 12282175639) (lf 12282175639)) (node (lf 138001260109995) (lf 9150593972437638709312) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258181) (lf 1004423675128807474) (lf 7047258181) (lf 7047258181)) (node (lf 3277107) (lf 7453367392674450538516) (lf 3277107) (lf 3277107))) (node (node (lf 8117414157133615939732) (lf 9150422813661565763608) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15503909063) (lf 105014769303560) (lf 15503909063) (lf 15503909063)) (node (lf 13429788193594314408036) (lf 909835982755938374) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3375457) (lf 945853783786061874) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13355835527) (lf 1116999920173121560) (lf 1044950570056351826) (lf 13355835527)) (node (lf 2751782949) (lf 9150449844055423057960) (lf 2751782949) (lf 2751782949)) (node (lf 1761367) (lf 1004396185324437524) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 103358120001544) (lf 2072701) (lf 2072701))) (node (node (lf 87970662170764) (lf 113262784528460) (lf 87970662170764) (lf 87970662170764)) (node (lf 12282388627) (lf 123159932829786) (lf 12282388627) (lf 12282388627)) (node (lf 1135030266232520916) (lf 122606687027238) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3293443) (lf 8117450174931155845132) (lf 3293443) (lf 3293443))) (node (node (lf 87971199107220) (lf 7896071233846752313360) (lf 87971199107220) (lf 87971199107220)) (node (lf 12953559197) (lf 1117012562409111628) (lf 12953559197) (lf 12953559197)) (node (lf 7047274567) (lf 122610311200824) (lf 7047274567) (lf 7047274567)) (node (lf 3440961) (lf 747687701855387684) (lf 3440961) (lf 3440961))) (node (node (lf 1564827) (lf 8265069170114444247064) (lf 1564827) (lf 1564827)) (node (lf 99740291233316286277107722) (lf 122609103093768) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911023) (lf 945866985240674378) (lf 16040911023) (lf 16040911023)) (node (lf 3309929) (lf 909834881834975288) (lf 3309929) (lf 3309929)))) (node (node (node (lf 5033517067) (lf 116561320149032) (lf 5033517067) (lf 5033517067)) (node (lf 3825541129) (lf 123156980039726) (lf 3825541129) (lf 3825541129)) (node (lf 8120967255) (lf 1004413777510744084) (lf 8120967255) (lf 8120967255)) (node (lf 1153060609606910140) (lf 103361878130696) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12013756563) (lf 119860996104282) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 8265006131814288850990) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12987084341976450695200) (lf 122606687518758) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3522833) (lf 8707908114877520871436) (lf 3522833) (lf 3522833))) (node (node (lf 12550627467) (lf 9150287705672744402968) (lf 12550627467) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 1117012568583372890) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282160193960349040680) (lf 1004413780195098684) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162443) (lf 846766897684250660) (lf 3162443) (lf 3162443))) (node (node (lf 4362346513) (lf 9298167903037351002136) (lf 4362346513) (lf 4362346513)) (node (lf 59928551661581) (lf 14966226952) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846315731) (lf 1062972121699680338) (lf 16846315731) (lf 16846315731)) (node (lf 3342709) (lf 120954064437304) (lf 3342709) (lf 3342709)))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 7748515319844572790844) (lf 155653)) (node (lf 12953329821) (lf 8264898035527627112476) (lf 12953329821) (lf 12953329821)) (node (lf 12249124504285601103884) (lf 738667311078342668) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13724936103172250681444) (lf 1044956072647655516) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11476787339) (lf 13087719478) (lf 11476787339) (lf 11476787339)) (node (lf 11342758052) (lf 12214435894) (lf 11342758052) (lf 11342758052)) (node (lf 189122443132952) (lf 1004423673115541524) (lf 189122443132952) (lf 189122443132952)) (node (lf 1056891) (lf 1044943972181000200) (lf 1056891) (lf 1056891))) (node (node (lf 15944596496389) (lf 981902379597906006) (lf 15944596496389) (lf 15944596496389)) (node (lf 135801968320663) (lf 1008922876441264174) (lf 135801968320663) (lf 135801968320663)) (node (lf 942181) (lf 882810541734133802) (lf 942181) (lf 942181)) (node (lf 3293461) (lf 738671710534139924) (lf 3293461) (lf 3293461))) (node (node (lf 33537051025429) (lf 8264898033328603856920) (lf 33537051025429) (lf 33537051025429)) (node (lf 140750441922720) (lf 1135043459767304312) (lf 140750441922720) (lf 140750441922720)) (node (lf 15638257833) (lf 1044940129527726140) (lf 15638257833) (lf 15638257833)) (node (lf 3359055) (lf 8707745998485074772004) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1597579) (lf 878301992559493136) (lf 891820486144081988) (lf 1597579)) (node (lf 1466531) (lf 1008892084881031196) (lf 1466531) (lf 1466531)) (node (lf 1843345) (lf 882782499154460684) (lf 1843345) (lf 1843345)) (node (lf 16577781975) (lf 882782497342062600) (lf 16577781975) (lf 16577781975))) (node (node (lf 702640716170477700) (lf 16644333688) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1053944578863022218) (lf 117660629778496) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8191345281055680184474) (lf 860290893927120932) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958111) (lf 6936714439023520940044) (lf 1958111) (lf 1958111))) (node (node (lf 14295474325) (lf 83572547584016) (lf 14295474325) (lf 14295474325)) (node (lf 11511308769138242289688) (lf 9298167921729048674362) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1892547) (lf 93466273767466) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 1044916484390191124) (lf 3309861) (lf 3309861))) (node (node (lf 121506572230797) (lf 7084333434206809341976) (lf 121506572230797) (lf 121506572230797)) (node (lf 15369674949) (lf 14965792776) (lf 15369674949) (lf 15369674949)) (node (lf 16040943819) (lf 1004423676336767044) (lf 16040943819) (lf 16040943819)) (node (lf 3293529) (lf 990883183661088806) (lf 3293529) (lf 3293529)))) (node (node (node (lf 13221601413) (lf 878304192119652376) (lf 8560235114981610897478) (lf 13221601413)) (node (lf 96218610196615) (lf 119858042454056) (lf 96218610196615) (lf 96218610196615)) (node (lf 8929206034056095482002) (lf 1062954524816015372) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615675) (lf 1044925280483049480) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892706443) (lf 116561320263734) (lf 13892706443) (lf 13892706443)) (node (lf 7583686673) (lf 14363033686) (lf 7583686673) (lf 7583686673)) (node (lf 12839492374438441746460) (lf 1044925280483532836) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 17249050817) (lf 990868890009927692) (lf 17249050817) (lf 17249050817))) (node (node (lf 14429642887) (lf 113259361976336) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 117661971955788) (lf 1548349) (lf 1548349)) (node (lf 7852564549) (lf 122607492825138) (lf 7852564549) (lf 7852564549)) (node (lf 3522871) (lf 891794097865015316) (lf 3522871) (lf 3522871))) (node (node (lf 270351) (lf 864774698855563288) (lf 270351) (lf 270351)) (node (lf 1908935) (lf 14965735432) (lf 1908935) (lf 1908935)) (node (lf 15906717924) (lf 990900782491205702) (lf 15906717924) (lf 15906717924)) (node (lf 3514795) (lf 7748515314347014651954) (lf 3514795) (lf 3514795)))) (node (node (node (lf 22541666230281) (lf 107212853313564) (lf 22541666230281) (lf 22541666230281)) (node (lf 2751782921) (lf 1117009267095699496) (lf 2751782921) (lf 2751782921)) (node (lf 5839052823) (lf 122605479067668) (lf 5839052823) (lf 5839052823)) (node (lf 68727329235005) (lf 120952453529608) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5570207763) (lf 13087146060) (lf 5570207763) (lf 5570207763)) (node (lf 12685041829) (lf 16643981424) (lf 12685041829) (lf 12685041829)) (node (lf 1135030266232471708) (lf 909832139229970470) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3211529) (lf 8560181039900245147660) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 1117009265485086736) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1135043453861691468) (lf 1564735) (lf 1564735)) (node (lf 15638257831) (lf 129749620613176) (lf 15638257831) (lf 15638257831)) (node (lf 3195205) (lf 7748434241857140441124) (lf 3195205) (lf 3195205))) (node (node (lf 1564815) (lf 1117009266021957656) (lf 1564815) (lf 1564815)) (node (lf 1053955576127045770) (lf 120952655151112) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8657969261) (lf 1044946171204460618) (lf 8657969261) (lf 8657969261)) (node (lf 3285391) (lf 990900775847247928) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3539325) (lf 891816088097570876) (lf 155659)) (node (lf 15100813465) (lf 105563585773596) (lf 15100813465) (lf 15100813465)) (node (lf 12322920488879339946054) (lf 860280996711710732) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1675407238955417700) (lf 120954064461916) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 13624500363) (lf 1597516) (lf 13624500363) (lf 13624500363)) (node (lf 15570641060) (lf 136351656640566) (lf 15570641060) (lf 15570641060)) (node (lf 1794139) (lf 1062930883168428052) (lf 1794139) (lf 1794139)) (node (lf 2105595) (lf 1044956066809085960) (lf 2105595) (lf 2105595))) (node (node (lf 1243008891726479364) (lf 1117010368419266646) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1107989974220062870) (lf 9150548926545760272430) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 942187) (lf 891806191083634730) (lf 942187) (lf 942187)) (node (lf 3490077) (lf 747678909788897300) (lf 3490077) (lf 3490077))) (node (node (lf 33537319477261) (lf 102264782405656) (lf 33537319477261) (lf 33537319477261)) (node (lf 614467) (lf 9298140915524447191126) (lf 614467) (lf 614467)) (node (lf 16712016041) (lf 105015977869372) (lf 16712016041) (lf 16712016041)) (node (lf 3490127) (lf 8560181053094384680996) (lf 3490127) (lf 3490127)))) (node (node (node (lf 872488965) (lf 116561319952400) (lf 8707773037675025088580) (lf 872488965)) (node (lf 10773348921001831055364) (lf 1135023664799907868) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12470404365078690807826) (lf 1004411577950584844) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8658034805) (lf 1062926485121237000) (lf 8658034805) (lf 8658034805))) (node (node (lf 85771571798148) (lf 878301994572759086) (lf 85771571798148) (lf 85771571798148)) (node (lf 91277957943849737030778894) (lf 136352327729216) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1810525) (lf 891817740586237988) (lf 1810525) (lf 1810525)) (node (lf 8658067577) (lf 7748371178268217606156) (lf 8658067577) (lf 8658067577))) (node (node (lf 1677910035) (lf 684626313297985552) (lf 1677910035) (lf 1677910035)) (node (lf 67623924949019) (lf 1008922877649223744) (lf 67623924949019) (lf 67623924949019)) (node (lf 1925283) (lf 882810542271004722) (lf 1925283) (lf 1925283)) (node (lf 3162411) (lf 7305757411287486660628) (lf 3162411) (lf 3162411))) (node (node (lf 121506840682637) (lf 8264925054926368129048) (lf 121506840682637) (lf 121506840682637)) (node (lf 47834057990151) (lf 105013292728328) (lf 47834057990151) (lf 47834057990151)) (node (lf 15772246187) (lf 1062957277017636932) (lf 15772246187) (lf 15772246187)) (node (lf 3440987) (lf 8560172046994641551398) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1105927) (lf 927848735823216664) (lf 8707809069770579001418) (lf 1105927)) (node (lf 100617059360903) (lf 138549740404776) (lf 100617059360903) (lf 100617059360903)) (node (lf 121510330671253) (lf 76973599350796) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980599003) (lf 846767993437601800) (lf 16980599003) (lf 16980599003))) (node (node (lf 1187857) (lf 1116999922186387510) (lf 1187857) (lf 1187857)) (node (lf 7583834129) (lf 16644735096) (lf 7583834129) (lf 7583834129)) (node (lf 139103053766869) (lf 105014367256612) (lf 139103053766869) (lf 139103053766869)) (node (lf 1157563659344150720) (lf 7305757406889440149516) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1677910037) (lf 123154966773776) (lf 1677910037) (lf 1677910037)) (node (lf 68723839311901) (lf 981902372551442508) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241477) (lf 122608700391480) (lf 15638241477) (lf 15638241477)) (node (lf 3391803) (lf 8560235087493820203028) (lf 3391803) (lf 3391803))) (node (node (lf 1319067) (lf 981868287690899480) (lf 1319067) (lf 1319067)) (node (lf 50033081294923) (lf 107758515421192) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 1044943972181205062) (lf 1957999) (lf 1957999)) (node (lf 3228003) (lf 8707908135768241799218) (lf 3228003) (lf 3228003)))) (node (node (node (lf 9740061028098481635332) (lf 981891931620196380) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727112241161) (lf 9298167911833444024360) (lf 57727112241161) (lf 57727112241161)) (node (lf 118211661586583) (lf 882786897200971796) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067180253) (lf 882808885621522440) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 82814444134824463330082835) (lf 116562058567758) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12617924772) (lf 819750794793762862) (lf 12617924772) (lf 12617924772)) (node (lf 778327) (lf 990896932522786854) (lf 778327) (lf 778327)) (node (lf 3326217) (lf 8560199054298754662412) (lf 3326217) (lf 3326217))) (node (node (lf 6107389979) (lf 9150593946049359642640) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 9150548944137946316878) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 14966227000) (lf 16577781927) (lf 16577781927)) (node (lf 3342661) (lf 891802890870915108) (lf 3342661) (lf 3342661))) (node (node (lf 2214830105) (lf 9150548914451132366872) (lf 2214830105) (lf 2214830105)) (node (lf 59928551710789) (lf 127550328922120) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255348851) (lf 111058459811914) (lf 8255348851) (lf 8255348851)) (node (lf 3482023) (lf 1044946171204288568) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 945859283626115132) (lf 1138821)) (node (lf 8265006124671490523280) (lf 123155772080156) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 16040714443) (lf 801717705861644300) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 127556167565416) (lf 7986798647) (lf 7986798647))) (node (node (lf 42332338626571) (lf 14631329882) (lf 42332338626571) (lf 42332338626571)) (node (lf 10994736881380117200906) (lf 14228602938) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 104576584825608357357961242) (lf 860278799299035172) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105535) (lf 666609714423037964) (lf 2105535) (lf 2105535))) (node (node (lf 10537312403) (lf 1117012567442522202) (lf 10537312403) (lf 10537312403)) (node (lf 66524816023607) (lf 9150422830154240180278) (lf 66524816023607) (lf 66524816023607)) (node (lf 106994141370981130044981282) (lf 1004413778987139114) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440927) (lf 8560090972305744085012) (lf 3440927) (lf 3440927))) (node (node (lf 51131384569869) (lf 14228324376) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663171) (lf 9298276023513268551766) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 1004411581708681284) (lf 7315742763) (lf 7315742763)) (node (lf 3227987) (lf 8707773020082839044132) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1409392645) (lf 107212048302096) (lf 945863681672626244) (lf 1409392645)) (node (lf 15369314469) (lf 95668786282536) (lf 15369314469) (lf 15369314469)) (node (lf 133605092925651) (lf 1004413776973873164) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121032761) (lf 882786895388639240) (lf 8121032761) (lf 8121032761))) (node (node (lf 5301723147) (lf 116561320198190) (lf 5301723147) (lf 5301723147)) (node (lf 1071961176664260774) (lf 15033172044) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725718605901) (lf 909817291058266148) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658034801) (lf 8707628891700623392780) (lf 8658034801) (lf 8658034801))) (node (node (lf 5838921751) (lf 9297843639466133225488) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648939) (lf 9150548936441364922432) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876069) (lf 909824987639660594) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 8560136008302017871892) (lf 3244337) (lf 3244337))) (node (node (lf 121508719730829) (lf 819738700165857304) (lf 121508719730829) (lf 121508719730829)) (node (lf 12027736550504384708614) (lf 122606552645640) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129722662989) (lf 107759924928580) (lf 62129722662989) (lf 62129722662989)) (node (lf 3244381) (lf 882803388063350834) (lf 3244381) (lf 3244381)))) (node (node (node (lf 4764852231) (lf 981891931351760920) (lf 1044946172009840714) (lf 4764852231)) (node (lf 8486322021408760414342) (lf 9150404808059149271080) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117112082825364) (lf 860278798225293332) (lf 117112082825364) (lf 117112082825364)) (node (lf 16846250203) (lf 846774590507466760) (lf 16846250203) (lf 16846250203))) (node (node (lf 10035172900632860393480) (lf 1116999922454822970) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11289920813158002606098) (lf 14362214486) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123709890928797) (lf 860285396503117862) (lf 123709890928797) (lf 123709890928797)) (node (lf 3219847) (lf 7305793435686459179020) (lf 3219847) (lf 3219847))) (node (node (lf 3825410069) (lf 7895990169053459496976) (lf 3825410069) (lf 3825410069)) (node (lf 12685107357) (lf 1135024762163740748) (lf 12685107357) (lf 12685107357)) (node (lf 15369543845) (lf 115461539381304) (lf 15369543845) (lf 15369543845)) (node (lf 3350935) (lf 8707908119275567382548) (lf 3350935) (lf 3350935))) (node (node (lf 1826977) (lf 954876380901392408) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385855918146) (lf 122608834625544) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449927727) (lf 108864469893190) (lf 7449927727) (lf 7449927727)) (node (lf 3211625) (lf 1062952873400696888) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2885787659) (lf 1135014318951071772) (lf 2885787659) (lf 2885787659)) (node (lf 31338833158153) (lf 11677564974) (lf 31338833158153) (lf 31338833158153)) (node (lf 1108007568553951382) (lf 1004411578487455764) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224522429) (lf 990895278289027080) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14161191059) (lf 1117005970372755534) (lf 14161191059) (lf 14161191059)) (node (lf 12617810068) (lf 7600923345159537033262) (lf 12617810068) (lf 12617810068)) (node (lf 1827031) (lf 1062954526560845862) (lf 1827031) (lf 1827031)) (node (lf 3260685) (lf 8707809035685718540300) (lf 3260685) (lf 3260685))) (node (node (lf 14698127515) (lf 702645109854011416) (lf 14698127515) (lf 14698127515)) (node (lf 1564847) (lf 1008923978503028822) (lf 1564847) (lf 1564847)) (node (lf 66528037642281) (lf 891817742196850748) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260743) (lf 90167738564644) (lf 3260743) (lf 3260743))) (node (node (lf 2214797329) (lf 9298140881439586730008) (lf 2214797329) (lf 2214797329)) (node (lf 59928551710733) (lf 129757338238984) (lf 59928551710733) (lf 59928551710733)) (node (lf 7718199347) (lf 1044950569250971730) (lf 7718199347) (lf 7718199347)) (node (lf 3228021) (lf 1062964968028782648) (lf 3228021) (lf 3228021))))) (node (node (node (node (lf 1138823) (lf 878287698908119056) (lf 1062952873937961020) (lf 1138823)) (node (lf 417827) (lf 9297996768450533867548) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 860290892316508172) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130775) (lf 129750157590623) (lf 16712130775) (lf 16712130775))) (node (node (lf 9887797112474035109892) (lf 1335408) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 129205167022219) (lf 136351925076026) (lf 129205167022219) (lf 129205167022219)) (node (lf 138003542139083) (lf 1004400584444756004) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056383) (lf 8559955859918876213260) (lf 2056383) (lf 2056383))) (node (node (lf 10268876933) (lf 1135030264486920288) (lf 10268876933) (lf 10268876933)) (node (lf 35737953443865) (lf 9150449853951027707962) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876163) (lf 1044928579018416170) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 891794094777892884) (lf 3178789) (lf 3178789))) (node (node (lf 85837127663781805736230924) (lf 10201464856) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1459208065340948484) (lf 9298276025712291807322) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16040960235) (lf 945863686705791044) (lf 16040960235) (lf 16040960235)) (node (lf 3539287) (lf 8707908128071660404772) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4630683653) (lf 10939990040) (lf 1044942873474957380) (lf 4630683653)) (node (lf 30239724216359) (lf 11274911784) (lf 30239724216359) (lf 30239724216359)) (node (lf 8929206034056162730178) (lf 1004423672578670604) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712122600) (lf 747687700647411720) (lf 16712122600) (lf 16712122600))) (node (node (lf 9731956871) (lf 107214061568046) (lf 9731956871) (lf 9731956871)) (node (lf 3154452497) (lf 119860592590926) (lf 3154452497) (lf 3154452497)) (node (lf 53332555702301) (lf 1004418176631062564) (lf 53332555702301) (lf 53332555702301)) (node (lf 8657969217) (lf 801717707270930444) (lf 8657969217) (lf 8657969217))) (node (node (lf 14429659287) (lf 100065222246416) (lf 14429659287) (lf 14429659287)) (node (lf 7010609527555859234970) (lf 1116998268758130752) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047258149) (lf 1044940128856637490) (lf 7047258149) (lf 7047258149)) (node (lf 3309875) (lf 8560172037099036901396) (lf 3309875) (lf 3309875))) (node (node (lf 8117414157133615939724) (lf 864774696439644184) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14430036103) (lf 105015306240008) (lf 14430036103) (lf 14430036103)) (node (lf 13429734148749317144652) (lf 1004413780866187334) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3408225) (lf 1044932977064607794) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208417415) (lf 1135014318682636312) (lf 1044956067614490716) (lf 11208417415)) (node (lf 31338833174565) (lf 1008898681950797864) (lf 31338833174565) (lf 31338833174565)) (node (lf 5839151175) (lf 860285395295158292) (lf 5839151175) (lf 5839151175)) (node (lf 68727732084845) (lf 107756703383560) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1204243) (lf 14228676684) (lf 1204243) (lf 1204243)) (node (lf 16308953267) (lf 14630649946) (lf 16308953267) (lf 16308953267)) (node (lf 1008927827197329564) (lf 860290894061338662) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3318163) (lf 8560172032700990390284) (lf 3318163) (lf 3318163))) (node (node (lf 87971199107220) (lf 8265006115321614434320) (lf 87971199107220) (lf 87971199107220)) (node (lf 16980123837) (lf 1135026961187029068) (lf 16980123837) (lf 16980123837)) (node (lf 7047274535) (lf 127550328660024) (lf 7047274535) (lf 7047274535)) (node (lf 3506497) (lf 8560036937906308562980) (lf 3506497) (lf 3506497))) (node (node (lf 1826971) (lf 9150512885654113337368) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 115461539381256) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040714415) (lf 945866978798223434) (lf 16040714415) (lf 16040714415)) (node (lf 3342697) (lf 990899676335603768) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9597722763) (lf 963877533915988008) (lf 9597722763) (lf 9597722763)) (node (lf 7046897705) (lf 11677859886) (lf 7046897705) (lf 7046897705)) (node (lf 6510272537) (lf 945860935041040404) (lf 6510272537) (lf 6510272537)) (node (lf 1153060609606779068) (lf 909834881834975240) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14161240211) (lf 123159530987616) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730988573316399126) (lf 9150449847353957941294) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 17248821469) (lf 860285396771553322) (lf 17248821469) (lf 17248821469)) (node (lf 3391763) (lf 1062926485658894348) (lf 3391763) (lf 3391763))) (node (node (lf 14698111115) (lf 92369177608216) (lf 14698111115) (lf 14698111115)) (node (lf 106115624304800) (lf 1135026967092887642) (lf 106115624304800) (lf 106115624304800)) (node (lf 13282196222757368004648) (lf 945860937725395004) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3244363) (lf 7305793448880598712356) (lf 3244363) (lf 3244363))) (node (node (lf 6509830161) (lf 1116976278525575192) (lf 6509830161) (lf 6509830161)) (node (lf 59929625468941) (lf 860268902083624972) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846315699) (lf 115456506216511) (lf 16846315699) (lf 16846315699)) (node (lf 3252619) (lf 1062977062656868408) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 8560172059089269456956) (lf 90119)) (node (lf 15100813469) (lf 95667980976156) (lf 15100813469) (lf 15100813469)) (node (lf 1695823) (lf 1004392886252634124) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681444) (lf 1044956066809110620) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624270987) (lf 13087752250) (lf 13624270987) (lf 13624270987)) (node (lf 127554691580068) (lf 117659958689846) (lf 127554691580068) (lf 127554691580068)) (node (lf 1549304248956272664) (lf 1044940126843371540) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 1007735) (lf 1044946171204288520) (lf 1007735) (lf 1007735))) (node (node (lf 10182728842672787832836) (lf 1008923977362178134) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 855784546461073558) (lf 1117009267498352686) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 827459) (lf 882798991828877354) (lf 827459) (lf 827459)) (node (lf 3326229) (lf 747678905762365460) (lf 3326229) (lf 3326229))) (node (node (lf 33537051025421) (lf 9150341748868272947224) (lf 33537051025421) (lf 33537051025421)) (node (lf 1597507) (lf 8265123247394833252438) (lf 1597507) (lf 1597507)) (node (lf 16712016101) (lf 1044957721713770556) (lf 16712016101) (lf 16712016101)) (node (lf 3408207) (lf 882795694703280164) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1597587) (lf 878307490117713936) (lf 7748542345840383574084) (lf 1597587)) (node (lf 1351717) (lf 1116978477548535836) (lf 1351717) (lf 1351717)) (node (lf 15034073232) (lf 1004410478438940684) (lf 15034073232) (lf 15034073232)) (node (lf 16577650871) (lf 909804095508938760) (lf 16577650871) (lf 16577650871))) (node (node (lf 79174300680324) (lf 16643981379) (lf 79174300680324) (lf 79174300680324)) (node (lf 8633913991695749628042) (lf 119859653066816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9224371956933029675162) (lf 882810541331480612) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958079) (lf 7231862344203410636812) (lf 1958079) (lf 1958079))) (node (node (lf 14295408773) (lf 6420151563962208682000) (lf 14295408773) (lf 14295408773)) (node (lf 1531963) (lf 963875879145537600) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 105015306289202) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 1062930883168108564) (lf 3326245) (lf 3326245))) (node (node (lf 121508719730843) (lf 783709903146827800) (lf 121508719730843) (lf 121508719730843)) (node (lf 14295801989) (lf 122606552866852) (lf 14295801989) (lf 14295801989)) (node (lf 16040943787) (lf 1044942872669356095) (lf 16040943787) (lf 16040943787)) (node (lf 3342681) (lf 1044926379994841126) (lf 3342681) (lf 3342681)))) (node (node (node (lf 11074183301) (lf 878307490654584856) (lf 8560280150977884684358) (lf 11074183301)) (node (lf 127005338443943) (lf 123156577386536) (lf 127005338443943) (lf 127005338443943)) (node (lf 121510330785989) (lf 1062926485121916940) (lf 121510330785989) (lf 121510330785989)) (node (lf 8255135803) (lf 1062939679260966920) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745222791) (lf 963877534855512118) (lf 11745222791) (lf 11745222791)) (node (lf 4362412049) (lf 14631469146) (lf 4362412049) (lf 4362412049)) (node (lf 123709890978005) (lf 1044957720103157796) (lf 123709890978005) (lf 123709890978005)) (node (lf 17249018081) (lf 1044912086343680012) (lf 17249018081) (lf 17249018081))) (node (node (lf 14429905047) (lf 14228258832) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026781) (lf 119860995244108) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564517) (lf 105015977410616) (lf 7852564517) (lf 7852564517)) (node (lf 3211577) (lf 8560199058696801173524) (lf 3211577) (lf 3211577))) (node (node (lf 221207) (lf 9150449835259330035736) (lf 221207) (lf 221207)) (node (lf 1908933) (lf 105015977410568) (lf 1908933) (lf 1908933)) (node (lf 16913375466) (lf 990900776048754758) (lf 16913375466) (lf 16913375466)) (node (lf 3539297) (lf 882803391284674610) (lf 3539297) (lf 3539297)))) (node (node (node (lf 79790579942186610048679940) (lf 927848736091652124) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046766631) (lf 8265105207707556298792) (lf 7046766631) (lf 7046766631)) (node (lf 7986667543) (lf 860290892853379092) (lf 7986667543) (lf 7986667543)) (node (lf 68726792364093) (lf 127550328602632) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5570224147) (lf 136352529055820) (lf 5570224147) (lf 5570224147)) (node (lf 12685041813) (lf 16912449648) (lf 12685041813) (lf 12685041813)) (node (lf 1826911) (lf 1004413778718703654) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 8707754992490189996044) (lf 3227913) (lf 3227913))) (node (node (lf 1946378251) (lf 963849492611383312) (lf 1946378251) (lf 1946378251)) (node (lf 532543) (lf 1008922878588747854) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 129757338239032) (lf 16040911047) (lf 16040911047)) (node (lf 3227973) (lf 801730901410463780) (lf 3227973) (lf 3227973))) (node (node (lf 1826959) (lf 8043744270026546003992) (lf 1826959) (lf 1826959)) (node (lf 1053962173196812426) (lf 122610311200776) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132323242088) (lf 1044957722653294666) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3375473) (lf 1044943972181000248) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 286739) (lf 3359103) (lf 7748542341442337062972) (lf 286739)) (node (lf 12953329809) (lf 10469605404) (lf 12953329809) (lf 12953329809)) (node (lf 12322920488879339945998) (lf 765688908842614796) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1675407239156768868) (lf 122610311397468) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 7453250302387237781643) (lf 13826023502) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1400875) (lf 138550679928886) (lf 1400875) (lf 1400875)) (node (lf 51133398278219) (lf 1062972117538930708) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105591) (lf 1062970465587003400) (lf 2105591) (lf 2105591))) (node (node (lf 1243008891927830532) (lf 1135024766928781398) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 9076653868811560468630) (lf 1008901981559586862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876579) (lf 1004411579963850794) (lf 876579) (lf 876579)) (node (lf 3522845) (lf 765693304271880212) (lf 3522845) (lf 3522845))) (node (node (lf 33537050976269) (lf 105563317338136) (lf 33537050976269) (lf 33537050976269)) (node (lf 680003) (lf 1008923971792142422) (lf 680003) (lf 680003)) (node (lf 1117020816129425576) (lf 122608163913788) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3539279) (lf 891802893958037540) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1409359877) (lf 963877532305375248) (lf 909834884653596740) (lf 1409359877)) (node (lf 10773348921001831055364) (lf 8043744272225569259548) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12470512451469747699730) (lf 909804095509356556) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121131113) (lf 738671705165299720) (lf 8121131113) (lf 8121131113))) (node (node (lf 1140973575) (lf 878307492130979886) (lf 1140973575) (lf 1140973575)) (node (lf 131403384971431) (lf 138551351017536) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332555817037) (lf 891802892548751396) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658067569) (lf 8560027917512914272268) (lf 8658067569) (lf 8658067569))) (node (node (lf 1677910023) (lf 7895891089861657165840) (lf 1677910023) (lf 1677910023)) (node (lf 94902964506261946789871642) (lf 1117009268706312256) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990851) (lf 891817741525762098) (lf 1990851) (lf 1990851)) (node (lf 3309867) (lf 7453331363877431509012) (lf 3309867) (lf 3309867))) (node (node (lf 103914386137229) (lf 783709905562746904) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027736550504854511682) (lf 81370235961352) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9224444023324234301610) (lf 1062957271447494724) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473755) (lf 1044928579018096682) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2617319431) (lf 116561320017944) (lf 8560280153176907939914) (lf 2617319431)) (node (lf 6715398561535624495238) (lf 7084369471799921393704) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120960574963908) (lf 122604942688268) (lf 120960574963908) (lf 120960574963908)) (node (lf 16980598971) (lf 1044926379994693640) (lf 16980598971) (lf 16980598971))) (node (node (lf 1140973581) (lf 116561320296506) (lf 1140973581) (lf 1140973581)) (node (lf 1369129474180055056) (lf 16913170556) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 121510733455517) (lf 90167738884132) (lf 121510733455517) (lf 121510733455517)) (node (lf 3162371) (lf 7748479264659274694668) (lf 3162371) (lf 3162371))) (node (node (lf 2214797333) (lf 9664593936) (lf 2214797333) (lf 2214797333)) (node (lf 1423205656064114716) (lf 1008923970718318668) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 15638241445) (lf 108864469516344) (lf 15638241445) (lf 15638241445)) (node (lf 3506491) (lf 945837293393559572) (lf 3506491) (lf 3506491))) (node (node (lf 1319063) (lf 1008889885857775640) (lf 1319063) (lf 1319063)) (node (lf 58829174317131) (lf 122608700391432) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584211047) (lf 1044957722384859206) (lf 7584211047) (lf 7584211047)) (node (lf 3260771) (lf 882808885621522488) (lf 3260771) (lf 3260771)))) (node (node (node (lf 9740061028098951421958) (lf 1008913529384468508) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 3825541157) (lf 100067235512366) (lf 3825541157) (lf 3825541157)) (node (lf 135804116164759) (lf 1004410478975811604) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067180221) (lf 891816085010481160) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10134659219) (lf 963883583041880142) (lf 10134659219) (lf 10134659219)) (node (lf 12617924756) (lf 8264961095818015064110) (lf 12617924756) (lf 12617924756)) (node (lf 778319) (lf 1004423674323501094) (lf 778319) (lf 778319)) (node (lf 3178765) (lf 8707773006888699510796) (lf 3178765) (lf 3178765))) (node (node (lf 10537361555) (lf 1116971880479064080) (lf 10537361555) (lf 10537361555)) (node (lf 1581247) (lf 9150566958536455831630) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 882810542942093372) (lf 15503777959) (lf 15503777959)) (node (lf 3162439) (lf 909817289648832548) (lf 3162439) (lf 3162439))) (node (node (lf 2214830097) (lf 9298122867041077215256) (lf 2214830097) (lf 2214830097)) (node (lf 42336231399437) (lf 127558314950664) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679251) (lf 122609103437898) (lf 7852679251) (lf 7852679251)) (node (lf 3506545) (lf 1062960569982206008) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 8560280145480326545468) (lf 1204357)) (node (lf 303139) (lf 10469900316) (lf 303139) (lf 303139)) (node (lf 13893197967) (lf 1004400582834143244) (lf 13893197967) (lf 13893197967)) (node (lf 7986667575) (lf 127551134302303) (lf 7986667575) (lf 7986667575))) (node (node (lf 42333143932939) (lf 15033720928) (lf 42333143932939) (lf 42333143932939)) (node (lf 102816082649227) (lf 119859250413626) (lf 102816082649227) (lf 102816082649227)) (node (lf 104576584825608357357895706) (lf 1004393987374891044) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056439) (lf 6936642381429482881036) (lf 2056439) (lf 2056439))) (node (node (lf 14295408787) (lf 1135026965952036954) (lf 14295408787) (lf 14295408787)) (node (lf 31339772715033) (lf 9150449851752004452406) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892581) (lf 945860936517435434) (lf 1892581) (lf 1892581)) (node (lf 3473695) (lf 801722105317441556) (lf 3473695) (lf 3473695))) (node (node (lf 85837127537679366701088780) (lf 117657945423896) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1728707) (lf 9150593986731289870426) (lf 1728707) (lf 1728707)) (node (lf 7449960523) (lf 909834883244310596) (lf 7449960523) (lf 7449960523)) (node (lf 3277139) (lf 8560235096289913225252) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2483134469) (lf 1116999919636250640) (lf 8560280149878373056580) (lf 2483134469)) (node (lf 15369281669) (lf 100066832859176) (lf 15369281669) (lf 15369281669)) (node (lf 118211795902611) (lf 945860934504169484) (lf 118211795902611) (lf 118211795902611)) (node (lf 140754200477928) (lf 1044916484389896200) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 5301723143) (lf 963877534318641198) (lf 5301723143) (lf 5301723143)) (node (lf 1071961176664260750) (lf 917580) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398229021) (lf 1004413778584485924) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658034785) (lf 801717703244398604) (lf 8658034785) (lf 8658034785))) (node (node (lf 10268893331) (lf 85771570872336) (lf 10268893331) (lf 10268893331)) (node (lf 103916399583387) (lf 9150566950839874437184) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315726437) (lf 945860937054306354) (lf 7315726437) (lf 7315726437)) (node (lf 3326257) (lf 8707709960891962720276) (lf 3326257) (lf 3326257))) (node (node (lf 6936696433977169445004) (lf 9150404799263056248856) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14430101703) (lf 105014500835336) (lf 14430101703) (lf 14430101703)) (node (lf 68727060930637) (lf 122608700784708) (lf 68727060930637) (lf 68727060930637)) (node (lf 3277149) (lf 891810587452309554) (lf 3277149) (lf 3277149)))) (node (node (node (lf 4765048839) (lf 1008913529116033048) (lf 1062960570519355466) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 8264979106917989695528) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 990909030104334484) (lf 1004393986301149204) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846250171) (lf 891810587452260360) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956877) (lf 107215269527616) (lf 9731956877) (lf 9731956877)) (node (lf 11289920815357025861650) (lf 136353804124246) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 139103322218653) (lf 1004400584578973734) (lf 139103322218653) (lf 139103322218653)) (node (lf 3260675) (lf 7453367388276404027404) (lf 3260675) (lf 3260675))) (node (node (lf 3825410057) (lf 8264925050528321617936) (lf 3825410057) (lf 3825410057)) (node (lf 16980091067) (lf 1008926169741606988) (lf 16980091067) (lf 16980091067)) (node (lf 1062977070777794724) (lf 122609640030264) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3375425) (lf 1044916485195890708) (lf 3375425) (lf 3375425))) (node (node (lf 1269911) (lf 7896134288639582126104) (lf 1269911) (lf 1269911)) (node (lf 99739700883462732043010058) (lf 111063492804616) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449731119) (lf 108859436556358) (lf 7449731119) (lf 7449731119)) (node (lf 3228009) (lf 103361878130744) (lf 3228009) (lf 3228009)))) (node (node (node (lf 5033271307) (lf 11275624488) (lf 5033271307) (lf 5033271307)) (node (lf 57728185999397) (lf 113261375242286) (lf 57728185999397) (lf 57728185999397)) (node (lf 1108007568553853078) (lf 909832138022010900) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104127525053) (lf 1044938474622779400) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12013723795) (lf 1135020368882270286) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796967) (lf 954868685796278318) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827023) (lf 1062972118746890278) (lf 1827023) (lf 1827023)) (node (lf 3293453) (lf 8560280119092047478796) (lf 3293453) (lf 3293453))) (node (node (lf 12550627475) (lf 8043483061248158040088) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 1117010369560117334) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860044900) (lf 1004411581171810364) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293511) (lf 8560136017098110894116) (lf 3293511) (lf 3293511))) (node (node (lf 4362346521) (lf 1008889886931681304) (lf 4362346521) (lf 4362346521)) (node (lf 59929625468997) (lf 12818743304) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577880275) (lf 1044957723190165586) (lf 16577880275) (lf 16577880275)) (node (lf 3277173) (lf 1044956066809086008) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1204359) (lf 10939924496) (lf 7453376426261984362564) (lf 1204359)) (node (lf 1351843) (lf 8265006121918684200988) (lf 1351843) (lf 1351843)) (node (lf 1843407) (lf 846753702135431180) (lf 1843407) (lf 1843407)) (node (lf 16712130743) (lf 129757338304620) (lf 16712130743) (lf 16712130743))) (node (node (lf 86321394720907) (lf 917571) (lf 86321394720907) (lf 86321394720907)) (node (lf 837765199679471754) (lf 12885524544) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121510733373595) (lf 105014366765092) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023663) (lf 8707529812508821061644) (lf 2023663) (lf 2023663))) (node (node (lf 117108257235077) (lf 136352529055856) (lf 117108257235077) (lf 117108257235077)) (node (lf 66524816023593) (lf 1135009369000869946) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876131) (lf 1044957720505810986) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 909808493555810324) (lf 3195173) (lf 3195173))) (node (node (lf 86322065875085) (lf 136349643374616) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940561512599404548) (lf 1117015860944175200) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16846266603) (lf 945863680263340100) (lf 16846266603) (lf 16846266603)) (node (lf 3178841) (lf 1044925281288912932) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630814725) (lf 13087473688) (lf 1062957271984472132) (lf 4630814725)) (node (lf 56628540137479) (lf 113260972589096) (lf 56628540137479) (lf 56628540137479)) (node (lf 8043744303020015894674) (lf 1044940126306500620) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140754200477928) (lf 90163711868936) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 11745239183) (lf 1116999921649516590) (lf 11745239183) (lf 11745239183)) (node (lf 7583686697) (lf 123159127523406) (lf 7583686697) (lf 7583686697)) (node (lf 68725987057693) (lf 990896932388569124) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657838145) (lf 846753699786588172) (lf 8657838145) (lf 8657838145))) (node (node (lf 12282159251) (lf 102264245534736) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029098) (lf 116562057609292) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852630117) (lf 1044957721042681906) (lf 7852630117) (lf 7852630117)) (node (lf 3359031) (lf 8707745989688981749780) (lf 3359031) (lf 3359031))) (node (node (lf 8117414155484147122316) (lf 954868684319883288) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8486466157489704943750) (lf 122607492284424) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788191944845590604) (lf 945864786217418822) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3440993) (lf 97864319959090) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13355901063) (lf 10940022812) (lf 1062977063193772136) (lf 13355901063)) (node (lf 22542605918217) (lf 8265069178910537269288) (lf 22542605918217) (lf 22542605918217)) (node (lf 7986667603) (lf 1004400583371014164) (lf 7986667603) (lf 7986667603)) (node (lf 68727732084797) (lf 108856349229064) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1543675923) (lf 117660831105100) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 15033303136) (lf 12550824083) (lf 12550824083)) (node (lf 9298167940976811344028) (lf 882810541465698342) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3326211) (lf 8707745985290935238668) (lf 3326211) (lf 3326211))) (node (node (lf 10268885140) (lf 9150449830861283524624) (lf 10268885140) (lf 10268885140)) (node (lf 139101174472861) (lf 123152819290188) (lf 139101174472861) (lf 139101174472861)) (node (lf 6912794663) (lf 127556167467064) (lf 6912794663) (lf 6912794663)) (node (lf 3522881) (lf 801730897383931940) (lf 3522881) (lf 3522881))) (node (node (lf 1237135) (lf 963886878691082264) (lf 1237135) (lf 1237135)) (node (lf 129207314768011) (lf 115455096930312) (lf 129207314768011) (lf 129207314768011)) (node (lf 1076488969238724782) (lf 1004418179181199434) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3178861) (lf 1044942872669356088) (lf 3178861) (lf 3178861)))) (node (node (node (lf 10403029131) (lf 11677319203) (lf 10403029131) (lf 10403029131)) (node (lf 7046766601) (lf 136351119769646) (lf 7046766601) (lf 7046766601)) (node (lf 8120885273) (lf 945837291984273428) (lf 8120885273) (lf 8120885273)) (node (lf 9445872513899808129212) (lf 990899676335603720) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14161436819) (lf 14228676720) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 1008901980485681198) (lf 100617327796375) (lf 100617327796375)) (node (lf 1153045214564941984) (lf 105014769418282) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178773) (lf 738671706507608084) (lf 3178773) (lf 3178773))) (node (node (lf 14698373275) (lf 6715371531134182948888) (lf 14698373275) (lf 14698373275)) (node (lf 140750441922748) (lf 123159530307680) (lf 140750441922748) (lf 140750441922748)) (node (lf 13282196226605860044840) (lf 1004418178241675324) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3342667) (lf 7453367401470543560740) (lf 3342667) (lf 3342667))) (node (node (lf 6510092321) (lf 1134990677303492632) (lf 6510092321) (lf 6510092321)) (node (lf 12249052438445024641036) (lf 666609717040283660) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16309182643) (lf 115461539659858) (lf 16309182643) (lf 16309182643)) (node (lf 3449251) (lf 127551134302264) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p27436 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x88c15044a389e6128a1d4c39107510fa61ca83e887c70e541f143e1872a0f82184c37306110c361b9830c861f0dcc187433f86e20cfa19ec37106790956110825484a3088412842578442095a152c223054911161cb8444887f0e5c21f424f8442093a23cc4f508f111de27a847688eb13d423a430786e60c1a185c37306150b8e11282e2854f088c15343bf87260efa1f2c39507c90f9e1ca83e688870e5c221447189ea11c2239c4f508e50dfe1b7837e86fb0dbc1be44ff89e213fa255c4f30955129e27984a6894b13cc25244a989e612a28a6c3932299459e2a990e0887b0e5c21e511d844644721afc20506bd423e27a908ea1370dcc84d5165a0d209542b283c88e271c4c0e55163807a0e828b0c10d0fff442c1d047418ffe1d028afc05903d14576305915b874245663b587f8a2af038c8995155840a0e0a8a9c7050ff145462a883a8a29f01841e442b18d520ac40f4514d80c215bc1df514b844a193c32482e2a293031c061802887430e241d0514780361474056514589a613fa220c3970881450e10f856521ce004c12a514182d2066289fc1f30f8e0664387c7610e1d293e327833e93670dcc09d8306930326cc5278981062a25fa527c3210636293a4d9c32306320c7c4d9513d8aca163a778c3ed07f63bc2884c555221144ee34786970cf144ce1c4803d0216442c1d044418bfe110252aca55226544e61cb839108a92c5e58b8a18877713d431283bb08ed110607f8440a26f23641a388d4962f2ab41a38a9c94b713c410686c309fd0d061b883408e631d543984a5594b60c741898a5494b7296c18b8b16a26b012c1d45133936e261c18889c6a26303d4221512f85c600a414b817b068510f627984f5087915a62b685690d510b5610e82d4a25b0b1457e512b872e03d422051298c9e0d02893c397088144962a980aca247156c028857d00da44863ed86eb8f721baa88fc2210aca09421c0c36f04160d741c0434386e20d0a88ec5ad011a0a9215cc37505713b7e1b7820506f93b6e29d857c96c7176c2ec853289131174244439d87120e7214ac21b00ea0a5220cc3c908320efa1c2c6cb07092d7e5af8b631db60fb477c4b6396be2d8c1f58ede9dd7087c185825696c70fc45afceef1dd60fdc76b4b5996b22d8c2588b5ea23704f423a503987e60fbc81c51198072444288bc1cd222b075c0ad5113843601ec14a51118a820e8a3b5c7b90ed5443e0e681d702c11c163dc8704a21b0c8c305510b8eda1c1e3aa8706a213012c056510787ee0fe471650698ade41a2882c54b0aca08e2881c6cb04260e0a1afc35f22031b141c150ff8d660dea87ec4e90d7613ea87dc20f070543e629f8031214543de29f86630b7d42962a18595043601d485282930e5a1c7287ac2390d821aa2879c39309ee13d41df50f182ae054c78d50ef82a6042a876c07b05251ce640087389f0f2ad42db8ae282c7058c2a38543207d058e7c2853f1f0d057e0af81cf02c543ae07f844485f30dac17c50e98dca1d92873c54f01590e7e019839ea1cb0e4c02d80cb077d438e2a790e1808602b286fc08307c5437627a85cb005205bc0f4419789d213ec0cb90db8f7a1c2e404870aa1b3082c325c13d02c108e632586490a6502b610f8238815302a400a80ac84a7088412950d781060f92834c22120d143561b786c90709434e1b78384a1a305ac24b50cf81060f9a866c6510872129a865c54b219316842e250c78eba1f0e3e287c2a18b01048418028a18704ec1058160a18313c426a84fea17f160c31b41c1817e083c06d41bf837e07340e050bd81c60432117c53d045d42ee2af8057076942e61048160a16f08b485ac06b21671c7c372c8030dc9190610b871d045d18f6320868f0c7942c60da80aaa15f033405350ad84f208b2855c6770b8d42a6139822ca14f198430650a5842e00dc11850a3842e08c2051c0a3033e06a40f450a18b7e427e3b387e18ffa1f8284ec6630c19426e313814706151dee3bd88010ec542663bd88010e39425e2a2803d07454256297851b0751424e072810ca123151c118508f8c4e051c23a508d8e461c0e3f28702a117072c3d588090e2542260e881cf05721a7c18650878c66122a36ec3950b5a02341f246d58a721b9437586d50dba1fcc3ed860b0a1615f278bc2e51e2d421632b833ea10703c407781e8856f0dd415b468389ee177420e46818d021a343415081827605623bbc7b90eed1dbe400877a8da31b443b7507f8ede20043e9472d90021cb23cbc7770afa1b743ed4749827a07a2370c6e10e911b6636c8796a0fb156c1d9507b8afa1f5636a87d4a0f315f428586048e771b6439d47718daa1dc283bc62f0af941d62a785550aa640ea159c375056541be8378ea70a9a3aba394c8010e5141ce2a78555205541c62ae857ca0df153c2aa8edc8b9705040a280288b8f172c28c85c6a0db050c09f8028826f04e409b802887070dbc1c1506b8c9a05d4253506980c209527f5c1cf03ae06f27edcfdb1fba0fbc7f54fdb87e60fe47ed506793a22d8423e8b529fdf419c7f783fb1fb5419e1fa83ef1fc1235e29c86310c0922f60e881d9037908b610b822c915f18d40ab89d0904f22f446b8827058a22ba45ed067117a0b0441a506785860b3441150658d2a1a4c831c05900ba07a24acc2c3059a2562830c1ff06f5) (q (ReplayFast.packedGroup 6 0x20415285290156005c020804305c60bc285fc98d12e226840b481f32366191485f521b863604c430982faa43348647fe863320bd486631786352001485e23f8b74866705a41a58645066548560a38478a427190c8c85051826204cc543502996be295481483fb20a103f6240906681f303f407c81e8a42316dc574520f934216dc4ce520d886611c2905c125036d482621086dca40f466409d82e702b948162db8ab8a4070d748e452018026007405551ff86e205cc0f451fd82e60d0a8fdc08123f5474e8e983a2a3f7168c15143338e960cca08fc0c7049a0ae2089c113023e00a28fcc43308e947de36584fea3eb15548b551df83e646ca5b0c6430cd528ce8ef8198944f289c51984c116c1289e25f84bb144d47ce3c587c0a3e3051c23b51ef8596292a8c8c6b1232147b68a482b8a3d70e5c1ca84a4a3d305cc0dd51e782c2057c08f8136a3cb1c443c751e3a1a64786347869123b1477e386874e901b05a4322880d033547761b4874b0dbe0cc409582d30615476e3ea871aa3b3090c15c81df0619475e1ed840ea2df032c8b751d581361be43b6472f8db61cba8e9c57d23a31f543b251cf808a45428e6c75502d6190c0e584610929472e3d587bca2ff066c386875ca1bb468c1d0473b8d8645fa097c0a121b904b6097812d05aa1cec36b51af82d246ba0b8c16f02e200a28d7c34b235d47261079100a38f1eac3c351c5813a16fc37c87e2a387188435451c1879a46fe2eb840e8bf317e435451bd8afa1f5438f51bb8d220ae28dcc657068546de32684c90cfd46d60b48347033546ce25f86b109f546c60b491af8c8a0cca8d6c5a305411d2627a8748a3571e343e751a98d9644128d3c0110ef20ed28a2c6bb228a45a28d2c2b30572176415251a38e4e1db28d0c1df02b1467e32383cd092d4676836830ca14f196425547df895612a421984e48bab19140b48369097e1ac40f984e90f761ef43a5870b0fee0ccc1988199033619ac33490a700ea16542f880e3013216f43ef872d0e721c6414982d50c2a17543e5519b8412036a8ccc13b0615173e39c871905aa18542e787caa32f0104052480b8b6e1abc260816b0c860f34335880b092d46563858712901b19ac387c70f1019464e0b68647066546468a284faa31f1594129518d82ea12a28c5c1c923131744207480b8eaa202a8bec1f322f9461e34f8476a30b0ccc14782b6a30707cc27d5181817e0ada8bfc4d722e545f68b490db033545ee86384faa2e31afc8b85179810602aa8bbc19b21b613ea8bac64d095145ce10384fea2e30c743b046fb8df61eca8b7c5dd056d45b636c8768a2cb077c0b051458cd61fdc3de512f86de0e1288cc6df0f75444610290d2a20b082c86950ff83961f3a877c54522b943b61db8476a1a3190c40750bf866642f63a887c6a14f19a429f866aa123089489742b186ea0ac2051c041014541e629c9078a11308848b2419783e6065a83ec02f21dd418629f90a6a073151c84e4f1789e2451252ac3f5207126061fd91189033260452a48178442441240ac36721fd204e1c49110873f0e241cf48118b3643b2407c4eb21a120260e99088900f0e2c83e480380764242400c547214508be10b822e8ffb00f485e47ed8c3642fa3e2c6c10cf91ee629e90a88f630bac78b4229842e08a2149c21b05250f761c683dc89f713a427d43af87160eba1dac38b07690bee1b582fa8483086412043d9871a0f6217ec36b05f90ab61b682ac8457085c11542d7843a0b5a3b0c36720c10dee1b3837a87370e241cd43a387120e8a217c38f085d0ec61c583b087670e2c1d9442b871e10aa216c38f0859124e2758492892f13ac24b440f89de103a388c7610e211d7e3b0875e8ea31d843a847458ec21d1237dc7610df5072e3e281ca8e1b1f1438647838f8a1e0a3c6c7c50f191d563e287b080231d5400847378eaa1cda393c7550e4d1be63aa86f88ddb1d5437646db8f721b6a3d2c7b90f491bde3dc86f68f331ee43cc47eb8fda1faa3c5c7ed0f1503b640480ec8fef202440347ab90121eaa3c0c8090f011d36404874c8f9720443e546df90221b7a3d4c8110f511e1640887848e9720443a5473f90221cfa3f2c7e50fed1ede3f287b68f471f943d147538fca1d4a3dac7fd0f691df63fe877c8e6b1ff439a46f38ffa1bca3d0c8030f411d1e40187468e33200438c46cf90021b3a3c8c8010f211a2e40b868a8fa3204c34547cf90321a2a3e6c8150d151f2e407868a8a2b1f3c28a47c98f9a145238dc7cb0a291c663e485148e2f1f4428a41cb8e32072a38ac71703951c4638d81ca8dfb1c540e546df8e22072a076c6fd01d9004636f80108db71b6c00846d78dae0042369c6d300211b3e36780108463085c29f8230a2d7012422683a8865f0da4197433186d20cc2199c36906651256275849488d313b4234440d89de1032208c4ef08210f5e1c683d687b70e341ed43d5871a0f52218c38f086145461c89150a2870a0c8a14a4f86e2293a1c2c213070944d61c89134a23713d488d512986e244a2898c397226145a60fe90fca227166c88950df872a437a875c5ff21d5433e1ca90cea12f0e2484b50c1840e430286bc39521ad42ee1c590baa12b011484a50cd89e64332842c371210941ae268906a856b0dd415a441d89ee107214fc223053d0a8e11182a28543) (ReplayFast.packedGroup 6 0x304e028837106e60b8c10b8c130da21b3c1da80e501c630c622d91271a6d304e38e923697af31dc6dc8d1117ae32cc699838b043601d402880e319be48da606cc3f17fa30a46098c311752300c606838b043a038c028807b045e337e36d872499bb0dcc1ba8cd98ade018412b4cd599aa18d43198e1499ab357c3178d6899a700ec0a8908c992b0dcc1ba8c0987c20f8c290801d04ad2ede2d090ce962b2edc66f8cf924ca2c5464a83c719e214f4317860b0ff61c9c9308c0898ab00740524c09962a1ee464a4bb799d233b49388c55162a325434e837103b60dd401f928f07ee0fe41f58cf5181233942d080410106433c15384a719a649b466a8cd90e461d4c5db80a5030606bc66e8329069e199467c4bb7962a32546748ced251e0fac67283f918120fdc67a85a1007e336439286eb21ae104c67180cd176e0144138806aa51f2c5464a928d807e1524945c3a325131db439390a2a25701040d8917899d349c462a8b15192a33a4678912b19be4a1e2a49280a50b055c036512b8a9a45aa674d12b19d215cc9388c55162a32540f086950d4611d49418cdf089a33e431b83c10c5e338c22e8b76a50714f4940512b962a325429e927118aa44ac8b58cdf250300fc86e90a2a4ff156c1d7512ba4e231542248b15192a14f428d912b24fe337c01f90a30e4a1dac58a8c95007e14f41d0527f83c21a8c1e08476a4f7126486752738e0a49e2938cb15192a00ec939927b0e4a1c14938527d836a0d8a93dcbb7162a32541389236a4f3055408552778c5e182a93ac37306ea0dbc575831b134949962f8926519a949ce07280e319d249b466a52718216054c5db526f88fe10ba936c37106e6499e07f85ff05c549961b883730bd217bc17180ff19d149860188bb699b32c5464a90a30a8e33e258ac37106de49849318cd3162a499c62a82e905d6335466e832915212c5658a8bb719b20de466e82e505d6335462a8cf9005e499258ad26124c6334c66c83710d2a0dcc351836f19e249b462a82e905d633e431c8cd519ba18c458b8329162a046458e8313133d49b60808cf119b2078434a81d30d4633e431c8631176e0564935c151133d49a61b7898ea4cf040466c81e103a60dbc5db815902a2263a931c37106ea494a930d26305d633e466c81e103a6491c9338cf10c6249840ac899ea4cf498c923926718120bac62a803519f20b9466a8cd924cb499492d526785d633640f081d306e60dbc5568a83063605644c7526599f215141e38cdea4c733746048cd903ca074c1b78bb701b60de40698940a4c30dcc1b7925f955a0c4c54651ad86e20dd48d6525d8cc62b9a92dc5f101c6496416a873d0e721c143f8810b0642182a92cc3150626495292bd153021544362f880e324ae0b5439e87390e0a1fc4886810aa4af0c5c18c92558216454c305525381020a7a846c10b211a08ba928c55b00a20ed2927c03b02164234116524d8ab63b6a925c5f5249303ac21752478d2a1a8c31d5245a146182c921c7e50e4549062f8860aa47f1a543518636a47b0da432287caa4771cfc3ab51a3807e0e6c8d1822c8bfb088c11082b48bf317f42fc52398c8a19aa91bc03b045148d62d185c0a46702e48df5231827a056a0e1c7c30eaa13ec0e18496a45f082c1be522d806209d42a3922980da4886859822ca40b05fc32c84a6a3671b0431d51738d8e18ea85fc0bb017a00a2832c4d5172b1b1c8b94a6d82d219141984a5f8d6212c427d4a5d8d22419415c4a578c2e04d417d4a53841e4352502c34b15350cbe10780bf065e0adc34890d2870b12fc0cd432f870a0cbc901912f1f0d0e16897832f070a2b7a3a6c4c110190e16197820f21aa02fc0e0808124420abc8d9828f24060dbc50290d3070a0df4349834506b60d4c57082a50a42146429585a321c244f45ca9229023e487c52b874d14d9281685f92050d5e29723a6c64506d21abc5028a5314be46c4309874c94bb0cbc10790d5017e07040409221236602441b7838506fa0d6c1a98ae1054a1464870913d245a281452b81ed101a130452e522d86462c7a902c32f24060dbc1c28ae2a17f0cbc1b7838513351d363a684ef24090cbe0e080812366083c05f922121a60df41a982a50a4214ac86a835b068a1a4c197828f240642fc914805d2171487e90f8b1ea45715241d0522986de43148408254a40b17443e84b9586a644741ad820f017e07040409221055e46cc20e80ab20d20104840480d86962032197cb85240a120419786b103f2083c0e08091143212fc5ca922786a60df25cad22717294816240832f240a2b92913ca9d0696286290fc27d04de3e725caca9d101a286258fcb1f04fe09c47b84b1f9cce09cc71f432f963e0cbc5c2c35b1dbd2c7e10786ab21a50cbe10780bf0382020491082af051e088c048920306de487c86a811f21a60df4347869306a60a9429590c5244a0114197909b090211f45ca432f868a07e416982ff03d2059419784fb090212b422c8b84865f1eec3de874b0e160cbc58f8a1d097a066a912d06d00520b6c185522185721a441c183532349487e8d980bf041e487c1c18691057207040409220a447172c23b52218156004c0229088a43f46cc0e08081017e0d4c8d282a50a42095400980aaa18b020411190c4a43b02040554f879f0e2b7a8d9c20f06fa07041ad835323c6))) (q (q (ReplayFast.packedGroup 6 0x78423b8b1b06de2c9c34a81d30d72486c240873f169e1d5c78b90c106f62d541a68a2285231a54351863f19aa2d4a04acb1519ba07841b8869506e61a8c1ba836f12c60f1c23b87ed012a093c128804d003a007c29085230ab218fc15382e3103233fc6938d4f1abe2f042348d550a2217d41484469889631846b480e31266454c83e429187160ed43bc87750db20a44630844b24923552148c21b06e20dd401780e302a600444dc82911355025658a8963012a0f1c3f682590d0e11a43a78bad17d626dc5fb49bb89022e1a4dbc55b0a7218bc2be87d30fb21e443f28933177a49b45ee845d01ca17bc21749338a722ea23a7c38b12c60f1c34382590d3a1a540e981db00a248fc3a78c8717fa32442ad85390c5e15f43e986d1100e0ed4203845d18fa49b42238c5d09fe320c10e85f112da1c64254859121ad1d3e0288259005e054c03686e90e061e8c3a7815319aa12246f9907d24da038c69e474f84b200bc028815300da1ba438180970e9e49b46a180e302151e7636c87748e8b14f438ad1bd045d11a612c8b1519ba30a42348bd08c2f27cc25789f888d32c5466e8c7102a600bc6e586a303c211dc34a837306de18dc6ea85390c5e27b44db89c70c2e04d438a842924da11a4697879d0e8a496c52b471598e2054c1b78dd50c5e271c1b889bb06ea26c429c802f1b7e114c2f787150c0a1fe43f986eb0faa01c416285808e2b0dc41b7865b069249f46ba468792c61fb466e869d0d2a074c0ed86a322d6112c31b84a709fe1c543438dcb1baa37146df85390c5e17bc499862f19ba1fe43d28d4f02ae421c25789f292db14e42be87d90fca24ce30284bb096a2e5a343c1d30d2a13fc0ed869d094e1a8c31b8cdd03c211dc4998e051be6117466a86869267014434a86a30c6e096466e81e108ee156c4998dff08ba0ed436887d319aa25b24bdc031045d25b61ba836f0afe25a658682c3166924ce2ad85390c5e15f43e986d1100e0ed4203845d192a376c1e689f3125311f45cb471583a61a5427f81db0d3a129c351863703c211dc38a47ed83c2074c090815a8f2f3854661854704591d3e028806d0dc61b442ad8097076a11746ff4365803a029a04acb15012a258c1e3844b22d604841b24733a16601b21b2c6950d4618dc0e984ff03b61a742538cdd03c211dc1b2871597a22fac5fb8be317ba18bc22e8687972212bc5c545119a9e11746aa4365812207940e980db01a60d92283c0510ab6117429c862f0f2e0ed21b2c6950d4618dc0e984ff19ba078423b8cd512d224cc23e896c812b2c544b183c7162a337404a8c8718e22eb40168331055a055c6304331990e0a0463042ad9922025e29c862f224502563518b1519ba078423b809517a2025c0aa8bc0831318bc5fb409797d6074c0f0815b006a024434a86a3012e06445f1844717ee18dc5ee862f08ba27b204bcbeb03a607840ad869503b61a8c04b8bdd088e06e45fb863712f5025e07281070e021e845fb862f091102560e981e102b600d458a809702a6025412c851100a201b437186e90e5a1b4438185070fda038406f810f01220d940c4818f0132304c49482ad100e330c69e82e51b090ab627780b90bae337c38a87330e861d3c3c582ad05fa46fc3438331222524a60f281d306e6036c4944cdf89de02e40e54c1383ca074c1ba80db124d1fb601a810a8a0f00d42834511812233740f2869503a61a8c6e5863f1a9e036c31a80d31265141e071806d0dd21c0c085409599ba0dc41b98375049e0944026801d003e148429182a705c6054c01a80951b96342c697821b00ea038c08586ff0e0a1b3c3fc85070a2249dc6ea409582a600d41c587ed043a038c08586ff0e021b3c372809500d11fb61c58559006a34f467e821b00ea1fb469b845d01ca469a3f6c0910d2a074c0ed8447037234e43f68d43032225ee317897a812f33741b983751826094412b8259009a025c0a9803500da31de372871f045d025e01a8dcb02a6025c03685012441304e2ac8c131b96025c13a8d5e812f054c028838b006a01b437186d1076a11746f9926d012e34f2609c523006a09e46098c770e4a08ba63bc051006a1bac61fc15300d9304e13c837106e6054c5eb8d2f05c603748464bd781c642325d4c5f124ed025e10b80e3012e08bc11685471c29025e38e87250d9e1c1404b810c92c733740f0837103a60dcc3518375226a0ea40098015002e00ac0248045049e095c12c85210a4615642c282a717ae0f941f384070842123423b815b224e258c5fe8c3718522ea40a9845d13bd258e35181e108ee449c1b8837305c630fc1c58963190e2eb46288c5918ba31f429e8051042e01d40758cdf0459258e1c5912712c601d46098c771765258e1c591271776345c609845d012a258a63bc38b00ea08a4609871d17ba1b4422e83ae987f372c6388cad1a5e36fc29e80e30bea08b42188c0d8f321c925ebc37106e60b8c0f086a3181a2f5c1c6807718ee30fc6098dcb1a1632b4697853d0436166c11684770e3a449c38c85f51b7d30fe1c6837106e60b8c0f086a317662eec5f58bbd042e166c29e8477045a449c38e8c3f17b931de1c6837106e60b8c0f086a3190e314462c8c5d0a7a085c2cd8477045a449c38e8c7d187f17d438c4c1380a20dc41b982e31826326464d821b01c61b3c0a986e300d9) (ReplayFast.packedGroup 6 0x2edc25381b1014a033413182ce8ed71cb41538c990ed6025238bc529054e32649368cb90bde02542ca8717001a2e5c62882e7194a198c30687f10e5a1dae15582928e2f14a41538c990b2a49b465c85ef0ed631441738ca50cc6183438b87f50f321f842188bc721ed1dae294926d197217bc3b587f90c1a196c5eb476b8bde1daa5ebc37106de198c3308ca524fa32fa38bc389012a086438b855f0aba32b41e28cc28ed71e643b58431212e2f1e24683ed219e32ca22bc45705d22f7493682e5178e2f5c6a48c611aaa351c01e915b17ed2f5e5e382e508ae0ba45ee926d17ae308c6b7926317c634125ebcbd717fa319c9318be318b12f5e34a85b10d3a19ec5eb8c3701ca00f46188c1c986f0dbc9318c371a02198c1bc8aae986f03942f7803d012a0dd41b782ab186e49645394c3786e60dd45374c3197ee49cc3fc4bd7986e35f49318be31a2d2f1e1728c4b1b1a35a49318be31a452eee0a8913288af1c545eb8c3108ae31146b182e51b12498c5f18d2088af2f7422b49a38c7218c458b4457a35a49b417482e508ae316468b8cff007a03944d1810b02a22eea4d1c5ef0e0a1fe4306865b0b8d115e04a837106ea0dbc4d18d47055629e45398a7108ae0d241a38a8109b2281a4d1cbe318ce35f401e85ef01ca319c04a81e103a60dcc1ba82ab02b22f1c0a8926924b2268a618cdad235a34141728d6f17c635225eec715012a0dd41b78c310a8a14fc6538dad05ca46b46b78d4917ba3412618c7151b6615045ebc09506ea0dbc6668e1b05ca46b46c68d6917ba348a38ac7150a92151c6d947158e2a2f5a614c5950b79304e0118017014d303600b802301492fc61d1909f0b792f5e5f8926d012a3674635803b1b662f5c2f780e50e3a1c9439187910e0a1f94217810b08fe182a5fbc5ef21392fc64b1852905ce1c546118bf11a910b3e1558379059d2fc61538d051ade2f8e04a837506de2f76155837914e52f5e12d822c8e2b1c5401f90dd10012bde04a837506de0de4155927502422bda38ac03f012a1c546b442a786e20dd4153471584ba1c525e8c6310c1508be86e822e9797008c1714bad80d62ca6890857a962b18d42be4b0d8ab615ea4d2c2c5059a2692457c0e502151fb61898a6e812b2c541b98375012a22bc88f8283161a2ca45d68bcb007e1fb25e5c37306ea447c1418ccd0a920dcc1ba911f04b208b439286eb06e60dd42b28257009a447c12c8bcb00da2fda5e5c15717ed2eb6586837306ea447c12c828319ba36446538bcb006208a439286eb1753055c3cb4b9781c6039464d926d19712e4687483a096532c341b983750aca095c88f825905062ca46538547179600c411687250dd6007402680131722055c85780669723151c5e58031045a1c94375804d1846034c0ab806696530dcc1ba856504ae00740268013223e09641418545165200cc1d08b270eda033439380a7045a034c6014b298a8a2c6c5d94b2780660e84874806a963700fc38a4b0d9a920dcc1ba911f0506327c01f82590a921c52580c31b06422a0a4fcc5910b891bf63a086fc93a328d41608a3a937b14842e049b98faa3b6a4dbc55b20ed22be58a8095115d26d628b85210b89258e1b8837312c303cc17148af99ba0f22403c5a121ad1fb60198bb28f2f0144036474f8076054413a92288e2b437411642a781020a9a1f2c075013506262f1857a812b2c5466e837106e60dd404a85170a6a146428d85550a9a1544128825704b2013400e801f054e0b8c38a83a50312375470a8d43199a386c691838b0ab608740188595045a1c743688719076a17d422d91271bfd06261b8837305c60dd415381891a5e326c69e8cfd1a820e2c2ad821700621654116871d0da21c641da85ef186106261b8837305c60784351821d0be211dc893874f031218bc1b88375054e156c148857d19320f943e9474f8be2372c6618df300621174075822d181a10ba1f2c55b07161b4438c88070b36165420383e51bd11c565fb8bf117a22fac5d98bbb177a16541c5855b0c5e085c288c5f108d3476c2be43318b2a1c62148c55b0afa1f74393897a8313372c6568d2f1baa00c42f8862f0c16490c11740fd8d0e2d3c07e89ca812b0f1c04a8b150e9e062466e86a303c211dc34a86370661062614883c703122faa198c37506de419c5948b01084a0b044b042ad89022d3a148c095162a0a441e3874f0d2a074c35182ad22d611a2156c3c70e9e1a540e986a3055a44d4198844708d318dc27f86868663337434a86a30a220cc431f88af1b950cc622e8df3247e22ba156c3c70e9e337423482ad24da0cc40a9879708ba1c546f9827919711e5e0a986950d46372c31b8dd50c5e274238ad26d00a211740368df318ee32e2198cc7d08ba31c2156c46906620ab2234c031005e3142198c3c70e9e33741b9837506de0964198824f02a6004c4de89b507520c442888d5f08d2349a156ccdd078e1fb43cb8c8718a2156c29e82ad08fe1c523cbc05102a601b4372871f0f2e025c1178ccc8fdb372c6388cad1a5e00bc0a9827917ad1a1e22d906708f611fc4e74291812a2c5466e81e103a60dcc351837506de11dc5938b1b0522447c2b2825702c2004c4e583a903ee0c4c2c6868716a51d3e0f081d302b601243f683a8852302543518b1519ba078423b82908d0f0dcc3518b1519ba)) (q (ReplayFast.packedGroup 6 0x386403b84f316ae36ac2a28c770eda1be404e81951b0e28b46fb848f089e2b1a64fc0350072322c5ab8daa98e304846284b5787ca379c1f986f316d637dc247869309e21a84279863716ae13cc23d8b5a96d7112c6284a51806a06440874a2d98a2112c1758dab198e00e42a2928a87cb0f946fb86f789ea13cc27b83e307c2008c377c529088916f6528876c87cb13cc27b83e521be310a1f2c97718e2322c08c897718e2322c61b8e1307ca16f470486ef02421bdc1758d868def199c0ca8a2c8ddf31c46458c370b7a0f9434d86930cff0bac33f45bd98e2322c61b838f09e213cc2de81b30dde137432d844d16d636aa377c4f109e613822dece1307d2347c2ca8d870dde1bdc2de844d1b5638644c087e3a13e43da377c69b0d2619ea1f2c3e91a3e01d44bb8c71191630dc709859509e213cc6638543006e0f9409086ef0fc61374641c65b1c26060c64f91c48fc71bbc09086f789e213cc26d46ef9b0e384c048869b0d2607540ee8e090cfe06f43338195143516f61fe83fb1c1211346d543e598e2322c61b8e1309e213cc1f283fd07f638246d581b30b5b113426e43e5806e30dc709854307d2347c03a859507ca1bbc37c86f70e5a1f8c39282930b7a0afc11643e989e613dc04685ad07d10f9601b8c371c261bcc1f28c83194e36aa641c38f00ea165401b854313021d8c3b6872d0e4e0a4c15e822c98e304044ebc9d712ed277632d84e08813102c20490fe93b713c427989db079a31c24edc4f109ee276a4bbc9770de627747098ca5190632446d584471bee329e22e83c11b9d32964ee89770d361a4c27884f309ba136c1b0867a993f13c427984db09ba384c34d8693192236ac64a8de707ea326e6218c99836a19ea64ac4f309ee0f8c1f080150a320ea2648c92f07da379a4f9c0b5016e1b3a4eecc371bce1bcc34984f10d4213dc641863713e60f344edc9db08f627724f9c4f109e627c437986930d4218dc4f94c838de61a4c27886a10c6e1a1a63ec4f509e6312a63bc3f9074531c64f889f388f627ca635d1530c19273e34d86930cf125de704869318d61a6c33e8361139e13cc6388977097a2732638c4b3095e25d24e7c4f109e625e44f884b7139d31ae70484f118d631c44fd84b5139d31c625884af13a531ae70484f109e627c44fa84bb1399316634d869306c219f25c4c63313d92dae27984f721be0f841f18c3718861644290801d1c2643cc6e7838b0a8224bc850898096d313d427984f1170e13dc5b48b4f21be31625aac4f509e62d342588b5496a31a6c349916b0366154433d4b4583c607540b04a29a216041a4f3c4850f421d924ebc1e303aa056a4e5c1b1015124be27984f721be30dc62183fb1c251bce27884f7084e24bc06686f317de13d40f181d509ee056c4e58dab079200cc8a68cf3009e01a4376876d0742151470c49cb89ea13cc2788b87169a2dcc08d844d145e12f470446f3925e078c27884f503aa13cc27b86f316d22d3c1e68de721be0f8461b8c430a32384c1fe83fb13963822379c92f03c607540ad892f13ae1aec27a84f309ee1bcc86f8de714520f344f384b3168a046c51149e789ee13cc86f8de714520f34048810109ea38240d889e7144528a6048810109ea13dc5a084af1c1206c451489e782d6065a379c1e703aa036a373c6f30dcd275e0f184f109ea075427984f7171e2dac5a88b89079a12bc6f38e0921be0f8461b8c430a32384c1fd89cb9b5645ac0ad492f9396310c4978bee939713dc27a89d709e6279c86f89cb18b30f346f3492f8122079c27a81d501b6034c4974c1785560902603cc59188614ec627862f1862457401f8c17180d30c627a84f30bd217bc61d8c1b81ea111260bc53b05d2306c60b827d0be230c43058c678fca1f6262ccc430a76300401e83a10eca1f54627862f186209f460d4c5189ea13cc07a843e98970e5c8754c45985a45346054c3789e613dc2d083e0986314ec27a84f7249a30b48a690711815196632c817f0685308e2c9854117e117ce2f9864505ad3076110821f050d300e1ab91288f3347442bd418984fe0622167c7050f320b3a02bc05704812ff608684310f221bfa5eec42f00120ed25ebc62f09052f1e32684a29767168c2e24b978cee1722592c6050b6e15da591c5ad07cd25ee13c897a87b301dc2c983d88767156c02883b295ef1c1c83e457d8ab615f21ecc3f507b12946383810a943b0fec1d1497f8d2e1a3c33d49638c4e48523fac02301551dae24c91308e2f1c5c68247378dbe1d5a2fac0eb0bea10c238bc2ab01291c565918b2509662872153c1db054e327a22bc413010612641f14079a2b61832029c21900f2014c00842a799360a9c22b81571765115e628809505ee025411d8373050a098c4bf812114a10a9e0808c9b012a0bdc11d81e103a60dcc5d98159050a098c0a8897e83b71c5422b8ccd0e2a49b422b8bdd1806329c0ed896318a20dc41b982e301ba32e42f782a70c1600f438b876907411c5e01e87030db20b3e937810a854f00f48ad41dba4da32e42f78529054e326438b8cc903b60b3c30687f10f2210c424690cf196601ec2cd876a859f14a428d865b0b91076e38b8cc924da00345cb8c5105ce327c6528529054e326465c85ef03b62bdc30541db8ff61cdc3f88041054e326404a869d03b61dac2cd8cb30106) (ReplayFast.packedGroup 6 0x32042f785770b8d15e63058c670af115de29c8a2d0cb6136430391cf0fe626e4637439b8d361a4c27881d503ba13cc27080ab0cee0204634838306862c5a198c219008616e411380030d2613c40ea81dd0d4213cc5a981b1066230dc64f82eb05d213840558b570c72300c1c1865b003a02044ee8b1716fa35fc6818d7b0bde183c1c7821b0b361fc438c85590ab643cc6bb43318b7208640d8869b0d2613c42798b6d09c108662dc84db00061a4c3508c010cce312429b8219185a313c61886370c5e178c2bb42198cce31240018c4f09ee13d48a68c0b066214dc5a98c3b071e30c410c87f10736137e3178604873713c4279865b0cc6137c0d98c208663157429b8b5318760e3c2268c27189e18bc61882190ec61f4c3f88b25073508662ae82190a6e1c64198859318220fa461a45778ab62d4c61d838f09ea11742bb890b0fa61b443c889bb0e31199e6038c9f184d0cc610d8537066116e634d86930e2a16e433f85b90e2a1f2446b8e1f1c1e199c5bd48d791ae19843328b9891af382c33182eb1b051f2638a869300061a8431c87c90bc6387c6b3863115d11f2646b84f109e62e6c3e48ba091af382c7078d5b0bc618c45d147c9895e2d622dcc71509b6000c34d869309ea13cc27b8c01145a323c6428537192619e433090df18f60e342c983f111d223ac5ae848f190243ac62f85f10f921f842dc471589b6315c2798c01176e31ec0218c8500061a4c3508c930e2a0b9462f8c650c7208742f888d706c2171a46bc6310a720e3451684f10156289c04088d718b62d443f8471589b6315c6498c010086321434d81d503ba06ec63480ab0102316c1a189a30e2a317a62bc2eb0d361a4c33e85c69347324c001869b0d2607540ee86a105ca06ec634834318ca0e0c4d147158d361a4c27881d503ba13cc1a28665065206ec33e871498a316cc2bb4c438cc2181226dc09103ce13c40ea84f709b5306e5238a4308fa25f25f7c0370f712f762aa913497330bac6c54b7d99a22dee1758d8e84831574027826d04812db6175867a96d313d427b8051009e374c8a68cf696af14ec29c8db696a711246284b518b361c62563c55d0ab6294664b914d19611bd622386f508ba3202234ca2d192617bc31784688b73178c2dc4a2d89ea13dc2ae855b18ae453463a49dd8c5e18d46b649d789ea13dc2ae855b19ce45346de49bda3ca103a4ddc50d0a122f724bbc4f509ee15742ad892f99c245346ca4929a29a0f223d6c4f509ee33ec8a68dd88ea313d42798c1a8deb13d427984f717162db41e68b528de701248a845f389ea13dc2ae855b0b7b33bc8a68dc889b7036c213442d89e613dc86f43af8da21e44217842d0a160f341d742ad8a1a0f6a04ec481242d000e27884f509e63864156809d1b5624bc2a28c911bce384c1f583ef1c12310c00184dd09b6060c0d8865b191600f42de8df7072e43ac21e8d3f0bd228b22dec5ef18d6424a001c00317de16f404e8dab17de00cc156892f1bce0fbc62183eb1c1238642a2800309e213cc22481b11bee13842f7865b07421da43f2860508fe12045b4409d855a13cc27b86f51886437c6f3809d1c260fc470486f314a1027627b82ad09e61bd462190df1bce473c5f7809d0be6382237ac0030dea379c1fa83f31c26382464f8c8b02a62fba37acc95186e384c1fe8e090de717cc5f746d78db21b5a04ec003013a054c2478c8b16d637da2f9c003089a16f60a98c8a87cb060c4ee42ad87ca000c27884f505590f96001814b0d2613c427a86a10c6e419a156c47f0559014e2f887070a8a0e243fe80e30c1a182c0f6816b0be60b5c16a84b9092a0d2c09887ad0f661d043a887112436014c8d8409d80061a4c27884f50d4213cc31b800d12522e2a006c4f109ea13cc23f89ba80070f946f3809d0b261bcc6d583ed0dea38242de8df7091e000c70c85ef0862003400283db0ef6204a001c3ed0b261e5436c877d0ed20f6c00188128b7b02741f28de70de636ac1f684f509e60e5c8758d3f12ee322c01e80e30b7a204a4bbcc7112ed1bd64bb81e303aa056c37a809d0b621a6c34984f109e6136c26e8c9b09e613c426e84db013a1bcc6d5854107ca379c2c985b100ee00e464146f389e213cc37989bd09b613745a889d694a31a6c34984f109e6136c64c84dc937b1bcc4de8df71c3202742d883e51bce1a6c34984f31c1219e4247866116f91bce4de8df71c3202742d883e51bce1bcc34d869309e21a84279863713ae11347048679091e19845ce847b173126f64bb81e303aa2dac0ad409d92ee078c0ea815b0dea027221fc5171379027627a84f3013a37dc628843f087a322c00b80dd0a3638641d48dab0a8a44ca516c4f109e6473c26d84dd1b56196c0c185450c1a454c3fe409d813a310c70984f109e638642f78a2d1c12473c26d84dd1b56196c0c181b10a8a322c01e8c6b021d28b61f28de70de6123c528409d9c26386404e8e0913ae28b464f8dab07ca379c5638cc70a8e00dc5ab8b7a993f15448b54b7b87de0e8a5abc0370a8e4a22563cc511bee17bc1f28de712ee13c4279804722a236ac1f780390a8a0e8c3b487e50c1a196c08c84de94a313c42798b790d261a8431b847b16f528b64eb86f5824225da04ec3e51bce01dc1f98c9f145a322c0c8809d0dea1c0c5284a2d993e0f946f383f3095a)))) (q (q (ReplayFast.packedGroup 6 0x33961bc8a9e99c70dfc671823519a5338e2db8235198d3386165893699bf0fec66348538a32145c3538c9701b6214c05f85de99ab33544a14cdb859624944a6847d1291335e57489a109022b8a32ec0330cb933561668a9e99a729342e782c921f62aba666c5b7198d330e6618941059224e2664c92509022532663ca9f059228f2661c2cb059a28ea32ec06b21d20e7a30aca4d0b6e28f22e7ca4d0596254a195c0e30be2165410d85e5007a0e242db86610cba425c3b1876d0e72173c38c8707144e0b5c3dd87090c2a1ff4085832b09f61f3c098819b0396033c4a64cbf8b6e2a7a641c27d0d22320c1bf8cbf1f3a3dcc1bc8cc30b123dcc7d086331559330e13e8c83197e3dcc1bc869106fe28ec13d8e46997f153c348837f1ffa0de434f86910c7248645564cb9817e0aca659c48115c932b63e087eb0bcd320e80c854f1ef109f613e8c82994f253c652c2c114f909f62f1869106fe2aac2b986990d3e19ec31c8ae715ca09f41bc8a050cc60d347ba8a17046a47f45248c6f04ce3eaa13ec5e304fa292411a8f7b0c623da213ec27d04fe396a641c69106fe15cc34f8c831ef23dcc1bc863f0c6a2ab2641c2350ae61a7c34886390d3219ec1bf8ca5194e320c6569219149532b6133827d1f51320e2b9869f0d2218e465286990cf631bc1a18c8304fa09fc7344ca7940a329c2ba82c91559329e51d8a4d069228e2652d01d1faa18c413e8a4a9937326c7bf83f51d4d326e1fd83ed1d55326604080a6992f07340ec80da992b40fc82b83ef1df932461a191fd02f602aa46bc033009e090446b806a991f080c0db4c8b882a435a641ca4d190628e40e68173070631da641c349069628ec8aa8a028f331e641d14c6f8a32145c6374c818406036a63bca4d14060d3451d4c71858e2aaa502cae7153628141a49155155531be1578253003a0a8a635c2af0541281650b8a0515cd31a629d91d28a6318842984bd18a722f42621c53f1885308e1f68c22831314dc0c44b738962484a1c2c1f3070915862b08b7294a312cc5284c67807231da62fc36d19bd29760638a5c98b702e48e0416d82da467a5b8c14316e1315e09d830c94db0d2c5364c45841a192a618c6c31e2d26061c489809023086c4084803842e200a3b0c6bf0ec10cc6080833087031b141c04c2189e641aa608cb1f04de09f47224c0b9cd609f47494c0780ea16541494c018a8a0e825dcc49907cd14c6298852f0b9600a41de84769747189c8f84ba1897e45125cec61305f12e6e142854f05152e66040807d056d2df627d91f308212dee011801701b206b40524b738b3a152c299405b80b607a25b8c24906192db613d8b1e96bb15a412a813922bd214e27b80c103d1214642888530a65248e0f881fb03ee248a5acc0b30ba210425abc21323ed2d4604082a4969b1a4434c8678962f1b0431b4ac78d924412531c4af22d129860b281d9230929460b58a3183e6066a517c1f1236928b6166894c944f17c416a4a2389ea13cc25e84b31699276e27884f509e6288c51784af1461274e25889d293af11745b949bb8f2210ba4dcc45d249524be530847b14c51eb600083a08deb1ddc39245f38be614e43d645f393720e443d686f50ae624bc4d182190be625b40178153137526e6474896d0ae624bc4d182190be6054c89949a389ea13dc528492f92da00c429e90ad0f5a25b413c853d02ba1c7c3ea907691d313d427b892e8be7039407188e9137217fc2f9497784f214f466980090e9d23a627a84f301ba039422289b88deb13d427985ef0be226e487585f28d0f039493c45f389ea13dc4ed45ada48608b2117c03b021505762ae855b0d0e26e4485857302ba086437a82770736136c47485010a1613c4279822f12ee10b44eb87ad13461fc43fd87910e4e08b40028431091e17cc0d885ac845f00fc11746878ae6057410c86f5073615742ad890b0c6a14042858b6b0f5a25dc01f915c82bb15742ad890b0c6a1a842b986930c7e078c27a81d509e613dc080815502ba216c34380e501c626e487589db9a62453466b468783c60754080815d0ab6157448581550d4215cc349863f0c6a13c427a89ed09e6140428584f70d0e276c4eb90df11d21eb401a89bba4ae49da4dcc4f509ee33ac8a68dc2934714042858bd092db13d427b8bd5229a2ee2485c4f509ee354c8a68cda91d313d427b8c4491af1ca437147c984c209e45dc47158a52146c2e446f589ea13dc563467f81020a8a333c6ed0ef1181e02792288b7311745c54577980e309a234c27300050e6e001821918a614f41cd8c6f007e15dc1d0439b89b630042348c8f19260e6c2798bb718f608646298003145a078c34984f109ea075435091cf0c6e2ec40ad83c10c5e09e48338c7512da1bd464245778eda1c9c854446989b6300427984f708d2086462982170b72324c1cd8003145a14f41c6871b0faa15da2dcc5930b2a31ec1f48c5a8aef28b40c48bb088d3437c63d439b89ea13cc2f785f11902312c62f421980060cc410c85b90d261a8431c8c9318ca18c429c804309e213d427984f721be31ec1c6839b191e164c2bb81b509ba02ac0408c5b043611a463783ed168a419a234c4472212320412c84688aef323c649869b0d2613cc27b8c690cf6198c5b88b9d079a2d921cdcc9318ca18c4021916704b20e6c0da82ef18fa) (q (ReplayFast.packedGroup 6 0x44bc8698adf040a285c1a2894f113e0d4c1ae8a9b15ce17548ef4d8b9b1610420f5cd8f057e0aa4638869105963644661837f225e434c4a681eb068a0d4c1ae893f0b9e05a432284bf23be46443dd87bd0e961c2c8d790a50709364663886912221363e638869106fe44bc8698205068a0afc1548c7106a60d745248cc31272291c51c85cf097e477c0b486450f7645f48a2874b214a46ba6c6c80b1489362e1d584769b13291c4be8ce18902292a0cec4bf23be436c0ce45898b0e1622661cce114050afe15f8a49129e0af453e4c7199862924638894e9b0f453487282b29b0b2e7c4fe8b9388fa2e4a19ac33505e135fe02e825484cf35fc73382671c9535fe13f82651f4d35be13d82631c7934e604180a69a433e1475883ef1f2909f613e8b8299f701841294c83a1d201c25bfc0c31a7128d635c81f71905278e34c869119f509f64f1848116fd08de1e68eee819f09f411b80cf1a861a445248a351556434c681820b129e26740328e3f182234842c38ae4946b292428b8691058e253c44d8ae51a4238fc1328f5b1ade26741048853146a35f609d90b89af7184c09890fe9aef0cbc6bac4210bbd31560098c549a7b47fc0508d3c9adf12046b3c42515bd358e4cd8d6188f6265a6aec94d0596291a5d0c48108fe2b4a56bc99f15c211f456b4b5d94820b2c4a34a358d4e1a64352869116ba2e8412a42bf946a0afc165893a99bf0fb41cf4ba180260cda3bbc72b0eee42ea51ac939058a28d219bc07f034602aa067c23704fa0d14348833706a60d741ad912f21a6340c0f5820b1a86033a4f9c989090229ea067c5cf05aa27cc5d085b71aba1a7c06785871a61033e66f83231472280c52389390c8a05a427491df097e45f43dd80cf23b9357671f80a91d46034c4a14ba19ee6391c13d8ba093e727cc6ae85e31c8a09ec51c8a03148e24e40b484bf01a645f26aed21f174328e45018a47127219145d04337846e0cdc6a1c58b051934fe4c782c3131134de6058aac99cf0b0c53a4c83a43648ec1bd4c6b8c663e7a611c3151315302e1618a7e93e73dcc2f18f70866f09f428e8cc31a5e226c19b8d5f0412214c10486a70d321a94348869f2172057c8879207023a358a44dc6910e7b1a7c31d46db86260c5c51d4603865e253216bc2d71e050cde67c8cc3066e0b242408389884a291a19bccc309021094554432b9a6e331a16bc1531c8908fe19b82a4846f153c11b823f0d221a7c31c912f21a6339c572423f846e302c641827d1556153c2aa83450d221a7c11a82eb05ca292431c82bb15ca29f435c8d210bba3ffc7ef8f251f7a2b04565823f06f61d840f88adf2182285a11fc03d1846226c44f85cd0eba1e3438680e30be200f4207840d00aa02d44f986db0dfe1d8c3f8873d021a26048308a2f05ad08de6058c8304fa08dc34890d30416073c0f58d03225e153c34f86390aaa0d1411a82eb05ca0d4c1ae8d310616173c11f8cdf05ab2494165897c847f16dc2d985190a6a17347ff8fdf1e4a3ef41958603071200f484b821d01c631ac15287631f4e01cc39c87190d9e08fc16a4cdf86360c8c51b432b9aba3ffc6b08fdf1e4a3ef41958fae846f320c605827d1a7e153c34f86910c72155411a823705d60b9467c8d4319be353c6af91991a820c6418a8a3a99bf3f7c66f8ec69a8734bc34f86910c7233e428e8d431abe08248cc86a70d321a943488159222e358e5ae8d3c9abf25f46aac2c9131d350e6a78d431ccd353e19083231475350e0a98f249a832a0c1648a369a7f08d46614d3d83be04dc69cc081056534de2db8aae9a67263c16689249a6347bc4a84d2f9a5e0b0c1648a349a5f28ec15f8a729817320c2f182350a9e1a7c348863915ca292413f862f1815347e23f8ad499cf2b7c10584811339320e2a7827d0d221a7c64186391ffa347c5728ce71a430c7c1918aab220a267268fc54f0d3e1a4431c905f20ea14d411a8ffd0d22347c68182eb05ca3d547e6803d221a496c51d4d1f8d221a7c66190d3039e082c7fe82eb05ca3d547e6830b007a443451b8a4b063625f268bc947059a2a8a641cc830a9e1a7c348863924322b92429c8531a23077c06d4d0ba18e1d82682d12100d533ee26986789907153c348869f0c72320c681854f046a33ea681c20f21a533ee90c8cf9955a0b245254c838a9e08d46414cf78bba109a67acaad19e70b344a84c838d3e1a4431c8c831496330c89790d3148e082c240897c99e32544677c2c514fd33b667682c505862502676ca73059a24ea674c1b50151338e5578cbf859a254a641c2cb0aea25422c4c6910d3e18da13ec69104fa320c1bf869919c632fc555858906f219ec92e8f748b131a441bf8aab1eee3da46748a490b122b94190899d1596048417a4ce99ed21a441bf8aab0d3e0c7c672c63b15c932fe348837f0a321a646748cbf0a9a19ec6728aaf05860de45408f6b0bba2aec1fd83ed1d46435c7b74ceb828e090c1864ce58b6e198c6728f74997f33a4348837f0d323dc41bc8cbf0cf62aba65fcf7106f21a441bf8cbe99d31a441bf86990d3e3ddc7b4867b19d2334c557858905862ba4540831506422a3c4d08c578486315a674c58b0d220dfc6664ce38d220dfc34c869f0a9e19ec31c8ce315562b9c5728ce906f2198c7ff4ce98a9e3f4c18f8ce7846a2922671c69119c5) (ReplayFast.packedGroup 6 0x203c37d80d48b9f0b2c2e78cc3128a250c405894a947f292451f8a3d149a36345014c118d221a7c31d8c111a613646410881f0a65363e43b887916c5304616a84811821357621a847085ab0b544ce4d319aba2b7a608cd3115c92db65b68c1096bb2d745654d4f8d22441269ec3cd13790ac623b82b108e1331e0b691c718b52dfe321816b0cd21c3e387819893a30d0454c49398d221a7c31b8a4a858f12044c842bd89a2463215dc2bd058e250415d893a858f24e415ec9d1058e0af4539411395c20c6c54440cf8226033c3488b7e98df44fc27d4a6988fa29a2333c05124a2199c0354b7f86fe1dde1ae85c680af1ddc02b4a45839a129a517c42518e1214e26984588a2f1cec2e342b18282110a143c48119e9067612182868227145c6388425019e152c348869f0c6e044c6a785dd15822b7c28b8a49056231c405f80cf0b62147c28e85190d4e1a64352869115ca0c7c2e38ab7034608244298091191628bc50b819d0142027c33e8137034a07a2517c6bf03fe1a9c34c8691097a13ec3de87c70e161e043af8a2f08061d8454d83cd068a2b7433e84cd02fe1d246018441095528e67c182711d010ac655581138a2e31c42128a390a2e353c16486bd056231c4067854b0d221a7c52381ff198e044c31b8d8e8227177465c86dd147e02fc28f851d0a321a94104885316fe2d4469e80910b62146c3538699140602ac25e8013002e13ec08987bd0f02100c1e68c6f1489363e51c851719f20b2452384811abd362e0988b9c8da701ac37286d298df05fc2558749224d28e6067854b0d221a7c31b851718e2109428b8cf91a9e31c405f80cf0aa2152c554847b09020f245528d5f15460ef46c542b1819e152c348869f0c6e145c638842518de353c2ee80cf0a3e147428c86990d4a1a4434f8d8f05921af467c8a3f148e171c66384811abe08244298091191628e450180a1013e067409b867d034a0ac251cc1ff0b6212f427d87bd0e161e04517840314720f34522865902fe19dc2544d8f8a2e31c42128d4f017e033c2a8854b19f22aa4240914f1abe2a8c6c5c2090226214a6bbc6bf1b15145e067854b0aa60a32089c5510a96147c28e85170d4e044c20c4d4f9a9e34be676894f194b3294555432b865634bc55582bb14f935d64c78989058626726a7c5190a2e35d2682cd051619350e841814882cf0ce40f440cf8a3e033c1138d4302cd35062408acc9a170e942ab41138e9248c403f811299a71b74666cfef1d923b041f68ec299932b642db8ab097433a4474383f51c552c7e5548a31858629ea502ca7306422622409c3ed102527ce0bf81770885227e018897b00a242d23f5c14706191f064f982c519911b6e01f822c8bab0b344a141eb844e0a3202bc55f00ad071654182cd1279059e0f581c502cd16ce5d08ad68713414c77d83ef2075059e0b381eb07122aac5248ab70b661b6c4ce45b3884a2b7c2d98a170406214a2d9c6bf03fe12f427d87c70ebe45c41a2834d18ee2b9a2c4c1f1069a20521c4c16703d60e241648d2f017e036c21282091552263c2c485d4871307ac0b383890b661b6c348869f12fa353c31d8cf88b67331c2d98d5f0db7082442945b390a628ec0ff86bd039e080c50184bd09f61eec3e3874b0ebe1d841a28a030d2216cc63b889e8b671a7c36d8d41061631dc16982d9149a29b451c432b9a5e29220e2c5190a2e35da0b3c69102ce340c0f541a3996626720b3c0cf1a1609c413782270a32059c55582bb14fa177455b90d71cd22c7c730854d07da39720b3c167019e342c138826f0a320b2469785dd1542068c66390d7169a132455383cd1cc1068e0678d0b04de09c4164832b1cd1059e0678d0b04de07ac0b38aab15be07fc35f8d8f15560aec53e825b04de2b9c50283450ec21d743e18d91017e147428b86a70d4a080c04f80a1034606d40f48cd3156e35fc25d8fa482cf096c139826f01220b246978aa90d7633341a281671462067605f851d0a2e1a9c3528203013e02840d1835903d2334c6ce4167868a34bc2ee8aa10d76024428e85350b9a2abc0e28a0d03e6477c0ce87bb0f7a1f0401d87850e161fac8518a51070a179c38e81c902ce16dc2d9876f23ad333616486bb04b609cc137851d0b9a31dc55781c5199a28326c7cc77068a0dec3ae87c31b1e13ea518ca0d03e6331c25e84fb0f7a1c2c518816906ae2a426c8d1df142d281635f81ff15ce14745028a17069a12fc6c5d17b06f5281615d8a7d017e1afc0ff8ae70d4a1a44101809f0142334c55b8a8b097613ec3df87c70e821d7c52b876115aa28142e591fe999b477c3e087eb1999071669785dd15421aec05f85cd0d3e080c04f80a119a6331c6a085b70976179c3f487ef0e821f0c3c68a5709f62a940e285cb1b15342e0f580cf14921a44681842514761af40488a4703fe36446d58a031b1e342c3de870b145e28e41ab8c769b5734bc05f851d0a2e1a9c3528203013e02846698c7703460d640f48d9d9afe46926c8ca47044e293451d81ff0d7a02442e68cc70b6e12ec27d87bd0f821e043f584050bce0e642b985569b1f1a6434884ad0cf1342e27d91df095a2d345264ccd999a179a669c6a70d4a41b48ff81e9234a05bc126802898ef1a64348867a913f280c51d8cd318ee342c8ef45d5890233e20f5c0cf03d631c410b869106fe))) (q (q (ReplayFast.packedGroup 6 0x124639b8aa0828f01943b0832b0922051a3c1c3b708e1051e03287611a6e01942408b1f084a051a3b0c6911a06051a39ec59d0b851cde1618a768d170884112830889471eac3e8443b94da0d2c0b48a3288730b0c5034411806242d44bd41fb94f20b0c55141658b3a17120a3c6910e7a051c032912f19d9051e0328cf10d2233b488287c081ab0b145384065819e01940b28147087212446b38ae5113a22845b1869f1966267406a847b15a9051e2ee8165158213bc067889d11422d8c03286910d3e253c0598439028e26748828c5715562a2c1b381fb01aa2b5409a849115ca0c5423d8adf041a13fc78b90c1098e2b9c50b8add069a20540b58736828f1a4434f8147065a2b920a3c43b15be253c2ee8ac1016622744508b631a3e177456084ef0d22173434f8147086a11d45458471039e0dac30983ab09fe30c42638ae715ba10443568643235510ee2488cb288730594565441985c20d02200c321225e2aaa187c01b004a02aa0e2c313151d05960b281c50d3e45ca0e2c165084a0712109c3550681071620081c51a66057c0908d16838b100467a86b5019e176c2ec894b02ca0194348869f08fe345c86085c519aa0a1c0e288a913c604c4671830f1282252449b81f704260d34169837b24762e72187c5b7059a07d45528a0d0426026426082e1101a2a420a3c243028e423c2ff830e880344bc0b242878486264a109c6990d3e10d4300416580ca1244109806502ca2aa451680bf0d7a0d9c2ee8abf09de033c2ed85d9112e1a642e6869f15c20a1c4cd919b18ae10ec6458a8915a6184c18a81350b8a2b24200857308322b8c7c385e70fd21f9c3a087cb05f2190c1698adb0872180220cc0910d321a4433d8b4d068a06d425684cd142a2b6c0f8816b22fe0dea200c5d90b8a1a7c62b8a890bb6225c1458ab515a602442ee8abf1132176c34c86910476091452b84190e861cfc1cc87830eae10047c3867b169a0d140da837b03e22852200c401080a0f342568adb0872128a143c287029616ca143c21315c21a7c06785db0bb2019444b8165155228b41438a890c2604c419081f7017e1af41b385dd157e13bc34c85cd1592357421a83ab08ea075c0e780db191612ac55a8adb079a10343c4878f0f161d043af868b05f20dec32382d30ec1202602081288ec30d144e8428784862022109c06509220a1c0b28065019e084c41e8a430ec2267c5668a4d8242057a3b0c1ff017e1aec2ec86990d3e11ec4cb919b18ae2a1c309831519161714558876109f612f425d84af14262b6415e8ad08ec30d9c35d84e90b9a1eec3e387cb0ebe1d841a286990d2219ec56c8cc90cbe4002521caad08f62a924c9c2dd061120f667a847b154a0b344a44213850e1aec0b285d90bb61774067869f148602fc109883d0d32173434f843b1326263c0ff89451aba10d41d5847503ae073c06d8c8b132212ac4cc84af079a13ec8f9840c948717642ed80cf0d3e34cc4a580d51a2d10ee104843b233520f641e8533027a0e5c1c98478929736441668889111614ca143c287092201922e7c397072611c2143c14b0b66059403285d90bb6033c34c869f050e084c6a085cf0a66357421a894b051a0f0430082e908a922a6580925e9013051c187908f0c0708941cb85ff0a65059634880650d3e0cb40b285dd00ca18fc34891051012266c55f8a8915c2414430186b50c260dac2778691220a266c2e680b303ea0dfc1ad835d06a628545718a990c8a05a487f480982ca1a448828ad702ca1a448828d6102ca1a4488285b28c7f478c121880882cb01940b284918d221a7c196c58d0c7d05960b2869f0d22441406788a9133e2b846a0843508ea073c86941658c56019434f8ceb0d2244142ee8a430922266c55f8a890226180c309813106d613bc35a86990b9a02cc0fa8b590f121e3c3c587410e221a2c5ce8165065a0b4c54c83530681124652180cf00ca22a434f8ceb0bba0cbc27486b50d2244142e6869f128a10d423a812b03ae12044c9898b124a0dac30981fd01662d645be878f0f1612b4388868b219a12444cc4a43819e22a434f83ab148635745644a4786ba0dfa521c3ab019e22a434f8d5d0d2244144a2cd41132922a634891050bb2176c44b8945114920f641e883f0a65229645288a90a65225e44b88990a65251649c8b63090220f249cc481107d1d260d280aa8a630b74185406580ca31c4212806518e224e41048213017e033c348869f0a62228456f8b6301b610ec56a847b19c914c60328c711272082410980bf019e1a4434f80db0e920b244458aa916c610ec552863b0a611d26348869f148e18ec0328c71017e24e410480db019e363c21d8a430a6311ec67c443b8d4e1a7c88d8749246210ec03f80410a6124e60328c71084a01946388213019e1a4434f8945127222844ce8adf16c612045728637129628fe23e8ad4927325140328c710426033c348869f1abe24e4164888b15522d8c2408aad0c6e11f44a58aa492731a7c5238d8f19c218ac49c8c1b12970f146ae49459596290403282c91545019619780648df70efc1e445cf872e0e4c44c847105ab11f444942138446088465c40659a9e019206ac435223501962ee869105aa30441099103068a2d7461890c116ae12b42638a3f0b9e253c5608ab715ce285c56e81f500ca02cc3218099079a) (ReplayFast.packedGroup 6 0x34ec63e8df0852314f413c829082fb1874238417982fa05e269bc13d0402056a698c20f06f9345e105838282f305e40144d1188662ce490684730d2e18940eb85cb0a660f7c255417f82fe429a32aca471bb9194632886550a6533962a28ce48c43158c31085329a0b330c5e94cd5998633545eb4ce199c2338a65dc97b197533ee39387a6995b00e4656877b074533e61748c7899eb13bc275807b0b360f72678c425015133ae00f8128991b37e45238c8c97af13b42748bd6995b13bc2758cac99931da43d18cc88ed711243b544c389d613a42614ce5874245b4671c4eb09da17bc21544c38cc2130a670c7910f3d33563d1877487ab13bc275859307a933260a98484998713bc276927e99671e8c2424cad80ee0f5a652c6d124a1322e02883b0990718d42c04c578d8a0dfa611c59307b530463bc872712f52e7e331853f0b752e4e0ff8d76971f0dcc30f86a89647184434f82fb04760ae2046c08d16452e061b0868096fb418c12b4b798c4a11da5afcb5f05692dde2a392448bef17ec2fb86a896e7188435485fb08f12dc606182b696bf030c1524b5d8aca0952496c1ed03de24b230dc1150246452230cc61b0c3214ca5acc6c922212cf62c18587047101c630e847680df01c4000806e8fdf0d548fe456b8ad61aa22f3c94715460b3456544b58b3e170a087c68d0d2e18da084c10f000a0422207c0510bc614dc13f8d0483930f342e886af0b6e12d432185e70fde1d543c684970392103a53ec53f17ed291e0d88a7c92f316c44bc44358c4210d2311c6c5148d14c63118530850f188c1434b3b8636362a59cc6211ab92cce1068f16966300cc60042bd8c9a0af23f5c6270fd52cb62b78cfa95af13ac8e649bd89de26f2167c0e5059d04b6098812c94d719dc17a45b395ae16cc6b149c193822e02533c995159211f456245a58b4a0f8246cca9f11b2283a4c2ca6b14ce11fc4c24969a26213444b44b13a486183a253c1d7094d1ed626187b50ecd2c4625b84bd16f12c3e2a2803d22b6183a534c0bf01b5261e2238bdc930729a44c3847b130529a62408a68949f0b645274b0b8d7632b427d4b09947625f41908a4a9603270c85c4815902a2aaa54acaa314220d1c54a4afb8aa2059257cc2ab11ad08a6138822895b30c7c18c8a8284d7039489940f385ea03cc176426195b209847228e3d04d638fa130c26104ee0974727426184c2399a56ccad9050209a413a8f5c95b32b647ad826d1ee12b6613c825f1f4d09861308e4a95a700cc8774aa58bde43ba46bc26d11ad2a3e2f8860c950f00248994a7d808211244b447f5802e1fd253cc5ef0c1917fe1cf8033190503fe2ff80fe92f315040b14557846a155a4a5c979129529de9008c9694ab22a44c74a4389662d1a4dfc21f046600a24b9c8a91846267a163c2c715711fa659787e9137d252e4b9894a91b30d1c5494815902a285a200c40111b128ce2a585c493ef2324478886f11c6234c4888613096e128a4f5c2350b8926ae2a491a2880326ac190840081e703cc09449c582a63c624e0cb7708fa279240ac3471535027604e881513c126c61c98391079125e64b981f703e225e2387c64502d219ae387866a935f477c85e91ae91b3236442d49a597ba0f224b7c785246510562d2841507c125ae266867892bf07f44af42c188f60b024b3cb5f205229541fe83f92059257e04c84bd22ed002e00583b492bb16dc91c495b89a619f24acc3b7174503fe07f844292ab132433c49279256249c240893085830b044ac8954926324c44ad42c192ba0b141608b32926324c416689ae92bb2be41668b0a92b725744b5495992b60b0c4b3493196720b04587492b925624c459e82c1162524c64ac912c9257257c4b749279262269449582c3124d26be1628afa9263271449882c1135d25764ab82c312b9257e4ac895e81eb03d422749ad89de34f24d5c401062a210a46cc8d90626233235ec6bd06f525a607a8128928b36144a289ab13ed2516240847f171d25064b48945128226b44d5c47b13d525164b48945172626c24b4c969128226b423d89c1058626aa4a0c48108fe25024b4c945136211f44b44a2d87de3cfa50fc5b716e5278e2db91908313156c0c449df80a2274601890b68e9f150c3a74229806242d4114497383fe07cc0fc8972938f2dc491249c3839e34424d8c9fd138e0b0c4d849ad93ee270c16189ac9327173c911494b938607b450f494192822c22423c5410cb91a9e35386990d4a1a444234945973e2cec1618b1092832e3c1618b30918701fc03e81e88e9301fc3a44899811207a2423c56904ad20f60cf80aa902b11ec4ef480d872e0e4422747e989022cb23e8d23d0f75031e00e80c723491e261ae91028ec312f40cb4401908e0c6c46140cf904a0c6c40d40659136033c5268064828f088410f8284819f051c56540658ec2051c57287890d22019486087e880cb1e240a387d10fd210040a38065019e1a4453e8aab194a285c0fb894f04222adc0b289e315ce0d3440a875d0f1a13fc263842315ba316c56044a389de05b432384a28fd301943e88789084a1f9e5518a790582251a3e8d12f0f111e3e0e7847482870c2c184814304a51e260a38ae5028e1e2456f4435886a11d23c4c4810ec3051c4ce4737928a2b220a3c76100ca1cdc0a38a4d1a7d1cde032876103f5)) (q (ReplayFast.packedGroup 6 0xfbc6a740059be606cc289825d068a04046ff852b0a4a048428e852f10a221ac33582e707220e5c0028f611d763f141c7c037071d00162a28df10bde182c87787f1000a26ea431c391072e3efc7da8eb71f7600e4552466b83da12b41c883950902241c26384d311be2414487816b0c861ab43358b7f0b6218cc666425d9be606cc6ff84ad02420b9c080839107260e541cb89631b860974439883b10c60c6c7da8eb71f720fbc432425d9b860e4c1cb89631c1209749438f5e84bb0084292840106ee0d4c1ae813504ae38143198f671f46097458d4e099b860e4c1cb896307223ed47e384010c660d4c1ae8e0590b6248446a81ed0875144e1738513072637c422e8f631f6e3f2401f8633154937c61cb8df09bff009c00d812905ce37fc6df88f91c0a144e1c88393072e144c7e24e0587260e5c704845d1ec6381472b4e099eca3964702c275163537fe1c983971f6e3eec22e8dbf11f137de23f89009be744e44484df19eca356c7dd46db8a921b6a184c61f061137a609084549bcf0e0c2004451824211426f1c3471115376e364837e99bf150466f4dcf826a22c26dcc545164d2eee2e985d1114322c46e288da912b1a5c346863a8d0b203c3428d3e892b117c24a488f824a44e2233c7cf08be119c8458494899313246e74135826a0cbc445488780ca460209ac88b026a2e1443041359116376c09a4885890211f447a8dc311dd20862c689b088f30e4c1cb84ed09de21346dc88ee826b20840f78dc50a5e1474295852507260e5c44788ab09de02cc450863f110a0dac897889723be1eec3e3888717761b7c41f812b026a4414449868f08f1221e1ca839702d605a444a817f110d22864108879059622826edc623111537666ec891b0d76247a6ecc6b50d6e24626eac391072e04942284dcf872a0e5c5e34dcb8132346a6d9c28f135d132e2658db29b930d2c91c4dc58bba0e4c1ca80cb0839370e30e85ce9b7f0e4c1cb8db9827a11ca6d9c17523d517361c983950b9a174420e88ec9b5b0e441ca896711b936461c98395016202cc6c84dab890211f46d589010c3a23e26d2c393072e04c40998da49b5711f42e788f88d07032c3414da5918a258c47c4d9191da1a0c45a41bb8c3e0c2c0e790d482df05bc08a81ba94c30d243228a609a430cd417a4c9b99363482250c6a9094236426cec6710cda1aa26c8c5f708851f7e3ef84e09b1f12fc0f991908b3f167c75580391efd167e01b803f1dad16762ce859f0d5136360328d4282cf0bfc0b3436385b20d8a6c5c68d0c01361630f91b29b0716742d191809aef120450c42c7858e2ad22ecc29b0bb246026afc1d10d220ada0d1c1a315bd33ce556898599e62b924c1c98313090a8e151829f0b560d02678c49908a91e3e2a29156845f2e6405541859ee218bc7ba414d8e7633c2086c68f0f1d03860c280e10219037e0a680df045d356e1378b1b8a922c6a6a7c26f135535262d089ea9a8702fc15c4d3f83e612cc27d4d3d8b462d42659c13b1afd1ffe3ff810898a3126407f45a981a601ba134c04f04d24a12234c02d08d112762d4849d07cd2c96046916f07c51c6e6598774810f021c20b83e28a2711747e1410784aa447c02c82b681db03b4389400f88ba156c1c5862f0bde041c0078009076a1dd436887710fca1f4c38d8c510c090e3e2f78b76820f17bc2ad853f08ba18bc21787930f221f543f88b24806b054c072838f006a014422e8d3d0a26142c1da87790e0e1bb40088107012601a269ec15301ca00d4028845d085e1e6c38386ed020e02640344d3b8932110a696c24305712cee106813b02c11bf609886fd1675346e0b4834b0335345e3648d16913f09e444f4cc18556090265cc4f52385329e1a9837e990b17e41714c3d88b22ee422a4bfd8bde039492a4be7840606ea5e5c50517f92eee1b581310e2129be25783cd12bb13ec8e584968833194c20c48998d5e25722edc0bf19720adc0f485db1afd212e14f80851131212642588490051295677d86311df9289e6a181e892e703fc176441188222952293c5210a32163a28fc5270a3e163a3f1c52b0a3a17023b3cba3165a1faa16dc2db060d1c5e34c8340885b034c04d42a18e2e3524150842d012a07941b9837514de0bdc1898d2d1312076c048919a8e2f3524150842d03ca0dcc38b82c324c62a2c8cd85bd86262672216c37506de33b465342a1812a0dc41b9837506de29cc541871705ee0a8414f8d2d0a522f2a208c37712e50fa602390e6812f025c6d28411198216f43f18de307d210b468d8c3d186e382c1fd8541130216545138767190a1f8417585bf1c1e198c6c14a278822330469e8e0f0a8a34fc84b87630eda1da439c87070fca042c086860b031e360c1728d3b1ab60c6c51347e38fc6321469e80971b4a383c2a28d5b17762f9a3f1c411198216f404b8da50d361a4c1758e0f0cfa360c2a285c71c160fb42c987e3074516f604b8da500662f9a04bc4111982155402583c1078e2f9c6e48003043200bc0a980ad04b2025c707446981a6103a208cd4f08d2000c27884f7084e2f9c06685bd0821353e6af8d4e9ac70f1c0014d5f97ce16f42a4803f09e213dc21380cd04e242da6aed1d5073d353e1e38da48b7b13d427b804f00a216f26a0c45d24a116b62a385ad14f134f607280e31a7934fe2f885ef1a7b) (ReplayFast.packedGroup 6 0x21bc23e8869092e20ea17ec2fd031903b61c98395072e03b20c6c393072a0e5c43484cb0e7623ec46e841f120623fc3f1818d11d90bf61c98395072e135426984c710ca21b443a841f10e21f8c433818d8b6e0f34076d04d08ba410a002c3d7000a063420588dd01da0f5c002840b08fe0bf20c6c18d01da0f5c23f8187031e0f6c04c843109a6131c21d8425103510ee1c883950fc6326c9438425083e20ac4188121079a3cea218c42510590f6e46e82fd804e0084012801b092e21220c6c0ed07ae11ec23f8005095a23f442b87ab07b6102c0c3816b031a02644198209084229a447882fd1175102e230871307de19aa1edc47b11c50f5e17c8892875b0f5c48482c5059a04d445b40ed85f2001407683ad11f2134c26388df121e24141ed840911de202c48444099b8a108c35f88b687b70d343df43d7884a20ba1d6c0ed075a23740c38425013220b21d6c3ad01da001426987bf069a23ac0c38425013220e21d6c00508c21c4c33583ef11190e7622e8f3081db0be400280ed11f20e3e0cc84610e2619ac1f788dc8333060c1ca8397120223f46d5884f1a2e222c1a388cf02fe1372076c2f9095a0e541cb849501da241c48281f302fe1334468890f0e7e10ea076c495000a1eac076818787220e5c0c3845d1d5a4a1c76c418787220e4c76a92871d5103b61c88393072a0e5c0cc80ed030e4a1c156d02708ba407a0c3c393072a0e5c7c4845d1f2103b6076845d07220e4c0c38f7d071e40920c3c077072600e41f7839d0ec61dbc1ed85030a1a43bc9408f8e81db0e441c9839701da3e2c943902081db01dc0c7818703e613b41cb846308ca03b435883ad00720fbc943839d1f321d8c877876f05590eb603b8391072e3e046cd9035006e197c4008b770e3a14343b7840907b903b61c8839701da3e0481a80370a8e2c4c40040ed80ee13b41c3839700720fbc1ce87630ed21dbc3f283db07ae140c286850f075a102c30286cf1bfa03b20ccc1f3095a0e4c1cb846100ee19ac01c83ef073a1d8c3b4876f0f221f941ed8c230a0614342cb8599033246443029014833307cc27684ad08ba117c2188d7301ca03a40cc87090f96403435886048cd70e441c983970cd51eae1c88393072a0e5c488817f099a234c471891d0696118438983ef0cd7401422e9002892b19ac24a88f11b8a22ec2108833058a246224ac66b091a0be400284950f5623bc6e288b7058624223d5c00505f21234335849508fa1eac1c8839708aa1e1c6e2812110811eae23e8391072e0aa422a87ab0f0d1f0e090881a8f570ddc21088268f0f0484426473f820244e2389c393072e3b3422e8ece892b060c09a888b0e2611f424a885b0416440427044959a2e21044268421092a0b1442c4713826a22dc47784210d7f20bc1628908892b20dc68b881a839713ac0e587130f9e1eac24a466b85f212b416a85138a5e14742958525112d11861c98395072e402422e900e85ab05ac1c8839703e60b546f48460892f0e441cb8de8881b125c249868908ba1032230c52f004e008428e80250a56149400d885110920f3417e8841026a1afc27d895d0f761a243c287a9081a117424942fd879a0db462d85d701721e1c4de87ab08c2124a17cc005095a0e4c1ca839712c6173c2398dc31b7e184434786970d3e04ac0eb81cf03be12ac20e8de706320be43a1873f0eae19ac42d891511ea1f0c43981ed02d6317c45f81350b12248428988e712360f3417e47c39b860e4c1cb847303be0e542e7869f083a23d40eb8697095624546df885b0c2204ac18c82f90e861e343e187cd1236239c62d88bf026a10944c247cd83f236ac26c8a5f124119ae0028393072e36fc23981cf03ae19ac3e68481109e2094905883a904b12b40c180568f9b00143358393072e11cc0e781d7095a23f490580568cd7173c3088393072e258c6e18dbf0d1e11cc0e78de702560c6417c874106d6077c1ca869f083a075c34b84ab0a2619ac4128393072e11cc0ef83950b9e1a7c20e81d70d2e12ac30888fb11da240c27586430d5a1f342e888fe904b1354436886710ea13ac32186ad0f9a174443846fd91ba1354432466b8b9e1a3c1c9839708e6073c30889631b8636fc6f3812b06320be439f87570e86075c1ca86970956077c34f866b07260e5420e80270042009400d884911c2236c0f6816b0d0a317c458451389a6144a335c5cf0d1e0e4c1cb8473039e18444b18dc31b7e379c095831905f21cfc3ab87430f1a1d540ef869f03ae1a5c2568393072a10741cb84ab0d0a19ac37e85890f7f440c44546fd91ee316c48b4685826a1624455466b918222cc45c83cd21a10c661c983971b7e370c4b18843119a120446484251196209416682c5026a22b217ec7c30eaa1a1202bc0570a5e147429585250902225a02bc393072e11cc0ef83950b9e1a7c20e81d70d2e12ac09586111b7e370c4b1845b004e0084012801b10aa210c42d884d1076215c42481f302d61adc1e684fb14de1efc3dd86890e821e145ce82fd18b6103418c80568a270e4c1cb847303ae0e542e786970956077c6df8dc312c62314480884f11f60dac6d584eb11fa1cec2128869105a07b40b58d910df909760bf88ce800b0d14297851d0a560e4429283951be604040d98dff0a260b9c090825d10a221ac3358863000a3d9c7e58ebd1f8e))))) (q (q (q (ReplayFast.packedGroup 6 0x378a05bc65b004e00441c985cf072a0e5c239869703ae12ac067401189aa134c2638011016e03b46df910310d6243c482888b069a0bf441782cd121103b605b8011098e134c26a852f0a3a14ac29283952206222c09a80ed1b861b1c31d885110d6237c48284090c3e0d3447788c7079a0c4c7e840ed89a600441cb8391016e440c09a888b09aa14742958393072a03b209ac51d0a560e441c98395072e243c47589631b8610040c340ed81da258c2008135030f1704666413582562192076c52f0a3a14ac292885110d60be448640b7800a0e441cb82eb08a9004624b8010804f23f401380b701da23742058187099223ec218841f013223b41e68134830f060c1ca83971206138c1a5825c81db009c010c51d0a5623745cb8020816f009c28e852b10d21cec07688dc804f009c6df83ac804f009c6e183ac804f0e4c1ca839711f2213c48085cf08e60c646d286970d3e075c0ef836b084a12ac20e882d11f623fc47688dd03ea36442e683cd039226f40b580b6800b0014013851281db17240104005800a11ec0768021004e12b428e852b072e170433b818707ae13640e5418781da0014010851d0a56170433b840b08fa11ec013845b095a0e441cb8199099a11540ff87c30132061a0ffc4210f0e0b540908854839730840ff417f911e10320b6c345069a345c44540ed804e117c00240cf911e1382013c00503961f8c01080cf039600143f1802111d6109441488e517761abc07688e10c86009c27684ad11ba135443281ef02d62b5c23340ed898e2372013c0b301622282010c39107260e5c010802702da0fd40bf8ed880430e4c1cb802101da0fbc77a845d1dcd072e26484d3083e23740e582130861072e0e588ec84271cec04c88608397001409a83cd11f505fe22e8ed482db0e441c98395072e0ab2013c3fb07da04d2010c39107260e5c819845d204500462568425083e0044099802109aa134c26387e3004e23ac43288e5105224b447088db0d5e190c0b58bbb0166072c067c36706da373a013c027019e23ca013c027106220d441c83cd0b6e03b2013c027079a03b409a809910e216dc43a413587260e541cb8ee308ba3ba2013c1351225008609984ed095a0e541cb88dd11fe063441688ed03de026405985d1004223ec0bf84c9119e240c1b48169232a372a010c16b079a30bc4de4011884a107c40d884d109e008400d8027004a212442c839509aa134c263883b10ba1f8c42a80990b6e08da002c8931b8636fc002812b0dfa009c010802500360044424412b8726173c1ca839708e6075c34b84ab030604ac0b684e083871744585416d9b7e009c01080250036212418c81ed0726173c34f8395072e11cc0ef841d03ae1a5c255836b1b86239c47088db11d613ac0b586ad0c8610944728829177602cc6bd412b8256134c46e412b9b7e009c0108025003621246e18010816b36ac47e401191c6120447340058726224c2e7869f072a0e5c23981df083a075c34b84ab06320dac0958dbf1b86258c00284ad070e0e4405a8dd902da070c0c181ed09c2084c48d891511ea34fc1e687bb0b3e1ea4008421383060e541cb84ab05a6120447889190ba2300c4fb40b5912602d405b85cf0d1e0e4c1cb84730d3e0e540ef841d03ae1a5c255831906d618446e18465084a0724860886d10ce21c443a881d09d60f3435785d10c8602cc3e7878d231107263f183930b9e1a7c1ca839708e6077c20e81d70d2e12ac47d88ed11fe240c1e681c90b6e18bc82b40b78e76134c43440b59126173c1c9839708e61a7c1ca81df083a075c34b84ab06320dac095800505a602dc0f680b509a623ec47688ff02d60f342e689bd084a02cc41640b59126001416980b70b9e0e4c1cb847303ae0e5434b84ab02560c646df8dc312c612b410980b5122610944188135858a0b3409a88b884270e4c2e7869f072a0e5c23981df083a23cc21280cf90560b141668135116502d60f6836b084a02d205bc3930b9e1a7c1ca839708e6077c20e81d70d2e12ac18c836b0c2236fc6e184ad10b6215442688590d6a1744251884506820d14405885d09a6213a05ac391072a0f342cf816b09d60e1c00887af0f661e2c3af8711246602cc4118837019e1a12008c16b043a203c249868901d6492c4de879b016a02dc00841c3843a0e1c1c8839510ae216c42a884d08f21adc0f9816b079a34fc2cf87bb0f521b7c24980b5016e03ac36b924a82db0e4c2e7869f072a0e5c23981df083a075c34b84ab06320dac09586111b7e370c256816d10ae20ec427885b10aa213423c86b709b20f3442e864303861d0c3e785d7108204d418a8b2282db0b4c0b6848107b621ba0b6c3930b9e1a7c1ca839708e6077c20e81d70d2e12ac6e184ad123621cc48a88f50f9a1eec3d4816d04262352232c90109aa21ca231c909059221f217ec8df121e2424405842311dd0be61a681f10d7212b42408321120e1624263875d0eb2237c482870d0eaa1fdc0b5819b21a20fd45b0400585f2001417e886b08c3223c47c445f91ba125c0138021004a006c471847d109110ee08d9138881b23f423e884e85fb224400282fd111e0f5a1edc88f11f907fe48088fd11f611f44278d17111607fc47f90fd0f761e143d483db087623b48c5840c8877371421087e687b70f344768dc5084222d4162882c87af) (q (ReplayFast.packedGroup 6 0xf82198c00309e213dc19886051b3237ac1fc853b186a109c0668bdb04fe188468a91fb0552235c2bd4621800609fc29d8af90af717cc0288b26866318842bd85a31a2a2f6c27b84f1084e033400181e309ea07543508619196e0cc40ad85c7162e16ca2bdc0031bd60f045ed8dbd0bc609fc2bd46218006188432885e31bd518865ed80030c8e32dc13c86210ca315442e246478006155413f85c50c4315ec1e08dbc8af7000c6f5853700a2000c0ae857b0fa61f6c36886eb1a82143c3108dde8c87013c02885f28c3300c43dc889f0e3a18642f9462196d60e6a1b2c01306c9186e27884f509e6123c22e8b8d09762e1a30cc7291981184629c853d19a118161fb83f11b31136e29084f309ee1bdc86f83e30c0a007487984db07fa30b46278c3b0a7e0f1c007800289b7136c62446058c0a36c41fe8c268c0b0fdc1fc8c488baf13c451584f109e62c445a445cf9446276a2e6c27704ea2e820cec19d04860a1c1198235027e114400245cb8b1a18f22d2c4bb1725167e4d48481160d01e62a4803f00f1166622586f28b2f1da43b287e50faa41e22c0c81f046e0b1444e409d813a270202dc05f00b515fe2c3858307b515ae35d91828acf12ec87e4561a0220fc480b435982e60d645f34533819200a2297c0a1191d006e1aa801a8a5715448644001800200240854525807e09d439986da8a3b01fc41e4513898e13fc0e791f88a031604280857e8a1f00bc61f45038ace15aa002c00523d9138e00286508997001468844c9800a18820bcc00502f104be002812e82e300140b844a5800a2cf2251c0050c31125e002861a892b00148ce4479800a26fa233c005138d1196002856088c7001485f4461800a489222fc005218911460028b62887700148f34431800a4242206c005102d102e00290f48473001411c4409800a41b209bc005026d100600285ca8053001401443db800a14ca1ebc6dd164a16945b843ad87de32b21cbc64d12d50e5601b880085b715146334139827242e209fc13f05b50e4e1ab8a4e8723001415482372291014e2758052871f0dac6bd438786961c3a1c1c1f318dd04b610e812c86cf11244b4432d862628d218dd16f1b0d0c6630e8b16861f12dc66343098d8646da17ec8890586227217cc22504420c2216ac20b22010ab6112821f05d909762228452846f2204114c0650bf9084e0028697167a2c5a100c341067a07fe2d5867e83eb06c40419196839700f40728a290741072625584a50c9a13920ddc58d05150666364837f05ca06ea0c6c7470e3d061e34c867c82ff1b1c196416d80a208a209acfdb1d8904ce34b867c82573b7c69880a481db3254778902f07ea3b82067d07f0af902d63618b3280af1fc453c4025817e34b2010c35523d1006e16c82ee80230d2c8a0400587220e5c00280111b7e006c227813480370e4c1cb801108e6073c00285cf0d1e13fc6df839110ae113c05a40118042004400280250036125c02b8a5b084a02943f18dac80af004424b88fd00ae00440028391072e11ec06784511201033e0108011019e125c43440cf80220014067834502da345c445834702561b0407688cf0c9e19f2095c011092e240a067c005072e0e4422780cf096604ac0f9890311fe287c46e412b80ae00440028393072e03b4410887b23660e0430f888b118a0c447f8845d1fc903b6002880c819f0044002849711f6443c8f54057802200141c8839708a223e2010c01108762242008c00507220e5c227802111f2001402b8011101a10345ab86c7084a107c44584ff12460d9c0e681d123d6213c099886911fe23ec41688ed0b9a364446e816b13590046008800516ae222c067847f084a247c1668836819f00145ab888b084a2164166881a80af001402b8dd51bee213a02bc005172a05fa010c005101a033a002c0050256008452688fc804304ac010849711fd0086095802110422b1c44582c910f10086010805702562934076412b8042015c095847d107d04ae00285128023215c23f891a800b0014012801b02561354008412b8042015c0028025003610940528183031900866e18021030604ac26a873b08ca072446e412b9b8636fc297851d0a56149444b89391149015e2308021861e0012008c42501490016297851d0a56149400880570042001423d8481092e2142002c02100ae0044002890d08fa125c42d40b7840244540db4005816e0012010c5cf0d2e0e541cb839308e6075c2558dc30022061c24089150d3e077c20e88851b7e00844b1868f039e379c02b80050722482c439812b079a115417483831fa20d0489b41878726173c34f8395072e11cc0ef841d1b8636fc01081cf0d2e075c2558057002213e442d8855109a1adc905883b025607cc412816b05a629bc1a086471089015e008805701da23e46df81359b56213a076c47b1201015e0088dc300ae033e27c840d11f1015e0108d17111618ac00884f902be04644d8858d00ae0e3c43440579b86118a010c011000a0bac89c8dab109e36fc01088f8804f030420e4011804e004402b8907000a0e441cb84550242215c23f891b016f18f42c6914680af009c0088005095a0e441c98395072e173c2398dc31b7e0c6434786970d3e075c0e781df1236215c18d84ab083a244447888e3016e0f3448e84d910de015c1698c0308aa234c1758fd10706) (ReplayFast.packedGroup 6 0x2740048b530019014e00181e303aa058434984f109ea1a845fd863b02ba0272004c00317f62f842f78052800701e4073827501c6025c2dc81571636000c6db844d192625dc6b1400380f2039c13a8b1b01c6025c2a3922d03ce00243218051249e000c47483c3089a31d2073c10b01ce314c5da807903c607540b080e3012e1a4c27884f50d4218ec668809d07a618cc2268ad31955039e0858bb50202039c0ee8c7d04be33420eec10b176a01e40ab80e70616000c655802f020232f427b80e504d616b437f85050aee26ea073c10b176a00bc03c815703c607540b081dd197a1a1c37f87010da21e4437287a104d2039c668430b995614ec1358cbd18fa33443c78c9c85a71c7c3ea8b0c80a7042c5da8bcf007e15ea006c10b176a05745e7803f24561da43f287630e721db45d28bb108aa10a427385f10f1e15ec029800c82bb042c5da854701c6025c226844717622f8401d85ef01ca0b4c217845d17aa25b41e1800302ba18bc198874485a7038c04b84f109e61e6c3c887070fe2424c1f28a7884bf32746298cab02a61e3a10cc51b0b1d03a61388b1a80f307540f18079020205645e2810b19460f3c01882191a9a03a4374870303ba22bc6ab41dd81c6025c34984f109ea1a8422381dc81d300c4074890b0f2e09e46b142198a9209ac6ab8c7d1ada1e3c694407980f231920f3c03104be181a03cc1e30d2613c427a81d50d4205840ee80e3012e2d4c6ab810b194613c4279844d1ada35342f780790cb60494270410b8d4a079c34984f109ea07543508b45061a0c2c31d810b04320a0c86982b91281042e169830d1aae0c2c12c8bc5005e0f3c072810b0e021b943cb850f009e242a186c5b905a635b4071809716a631f42238c651a5235341e7878e86170b4c5e28b450d2613c427a86a10c76260c186830b0d421a4c1698d570c7616e45a28bc501c6025c27a845d073627b422683cf18c90c36350869305a618ec27a84f1168a260c2dc8bc513ba000c1868d53078e0e6e6ab8d6d1a9a11540198c0105d21d8c26d8d28861b0eac185c26512150b4e5a2830d05a61a84349863b09e213d413d898285a71a84349863b17f618cc18684f509e22d144c181e303aa434c40c8263061625b416982e509ce2f2422e837916690c365a286a503ce1a4c27884f50d420e6c1868283057218ec4a0430d8006277410c86a10d2618e45a2926b0006057411a825917f614e418685f30716173c5df821d0be22f442bc87f10bc61c644fc8bf48b9f000c5fd853902ba096416984e70bde2f4483d87f2861b1a84349863907362d140f1823b061a10422dcc1e30d2613c427a81d50d4218ec0b0809c8b5b09a437186e90da21c0c2588687078a31d220cc41907b515ee5e790ef17f5139e27a84f3177e312c5f0448987f626aa074c031009e097c03640e7974e17bc07184e7134615dc0288489085e0ec424280690c5a039c07480b303fa446427d4577997a11744d14575806209d42d644f7997a22bc62944db8f2226e2259c45d09621e7492544b188ba42ea247c547151d0f4e2f785f1197a31f464e43cf82a605545e2433184761f241368bb483bb18ec04e40e383ba0f4c0c183310242038c2788ab507a6060c07184f30b9e12cc1e743d383ba0f4c258812501c613c4279848f169112c61e984ad18b1123e5a584b1168d10f64e989cc87a70774071833107a604844ba43d381c613c4512847d13b50e6e34981d521a5077607184ad03aa07741cd81b9141e13cc07183d309662aca1e9c0e309e22ad21cdc0e309e22ad4256839b139e038c5aa86930d4211ec1e984b10c762d921e9c6930d4213cc31d8b5a879f11f44e6439b895a1a6c34985c70cfa0d8412084ad09ea13cc3fa844508a60cc607184f30bae290c51042418a52146c2e240e389e213dc26d80e3066209046cc8427078a03346de8bdb00a200cc1cd8c7b02a601a4376876d166237ba1cdc4db0662090407186051bd6152c1cd87510a5217121cdc33109b6038c1e28dbd09ea13cc6ef845d073612bc568439b8662136c278824101c60f146de8ddf08ba12b427a844f16e90cc61f5824101c60f146ca83f11b62152c27a84f30b8a14a4198843d1b42123c4eb433181c60fc41f582411b62152c2e28529095a11643a8844e84830f1c071c4db09e213dc19883f307d6186c0718577084e03345e7800304fe1a940f384f509ee0f241d5914d0be60ae402791fb1a120aac30c8241073632aa071c61b09b60cc41f980e3000617cc11d86a503ce13c427b8427078203345ea8c2d009e09b415c91fb1a1e18641558cb104820e6e10c857b0e55038e26d833101c60e34001815d0d261a8427984f717f618dc29c862f07362f8463e8bbf043a17c449987f10e320f3c1e98b6e873713d427985b881c7186c26d833100061a4c27886a109ee038c1cd82190b32184431b8427019a15d427a84f319a232f431785b9891e16e22bac05104e600c403586670dda11743ee89b71c05038e26d8331005e04040018051071a12b40f1869309e213d40ea86a109e6054c31b815b013a251430b84530c5e15d463e850f1a8a1b8c10e80e30da21b3c1e883b28c37136c19883eb07e2000c256869b0d2636c41e08bf51ba62da413f86791c3e186c29c862f1bf615f45b587db073615ee375850e89b713cc27b8c3709b6))) (q (q (ReplayFast.packedGroup 6 0x49c23040e79136088c2d180e68a9b153489e40ad8ffa02b2083c565020d208e3648b5903ba2d7488f832f18a920860008068903f00cc034481d806600f4718434197460d0240dc0f705c51fbe32c87ef09b920663b4862f0b39183e93384528c13183c2828608902f01446dc4713824e1c4a3b3c951090224922b6c4e7231d0d068348d7f00e10946847906908e211cc2b68d7e849f1d9c1278b2d04a205145bc4177867e0d0414b8176901f174c57a4571969a15c2406cb2b15fa2cdc6638b1c8bfb28540b48a9881cf152c2c180e6892705ac249449b83ae17f222ac45909361152405c179095520066c6832a81f700f48b040f781ee03ea3a8c56d0d2610fa35ad0ed013904d67ed81350ea20fac76146ad8d5a1ad41fa83fb1e751eae60d8cdb0f562b7a3ffcbb90a5234ea377c45508b230f424c86ee8937126c22247fd99e211623f3c06523020caa3f1c61f0d9218ea3efc5271465097e8c3825e8bf317e419547519fb63b02158c2b101390c768b7911d0d050c461888750862f2aac4ce831d14910c461888a83062e263a1b1c2f506c60bc23edc5b304da1cda291c943147a0b2c55b42198a4608623e7c1d9056d1f3631185c68f67114415c47ab947e267218dc56f0635194e03286928bfb073c0db445f807a117a002c5fd0009098e13187b28a37194c3d543e78932111c28c83e70046146c221410b8476042a3e5c0331ab90c2e1ba830a801f14e4007416786e6059a345c2811905118634584608f9304843a3431f863e2c223e1c5b316721cda3dfc45505de499c32c8c4a8d371a6c17844cf88aa11642678444892b1a2c24a45778956111c2bb40fb81f601e23d9c09504ca2f02131c2630129118e15684628f5f39741fd8e688f570b8419f45638a5216ac2b180968f3b100423a41a7834e1f7c22c47998f32389c1f68e2c8f330fec1f78e8885e7499c17946258c4a025a3c5c2bd15b51e1e4c7899b0f0e1e2a27accb30412139c27a825284df096c71f82651eb5096e12d827104de392a3cbc2f106ae0b8a045c08b07c51e3e04f80a100511d7e3af898e8f1b05140974311863a0c444c5478b9726268425d89908f0f26841a4898c8f0b045409180288ebf26841a6897089931a5c2644759974616ca3a3cacd0e8e2b223aac11d022200a2191cad9155a0c44546431f863e2ab418e899e863f0c7c191898e8ea328ec4be8313146d042e04a810a8e8f11ec562473993222ac423e8ab482e305c41cd41a788b211540d3849b09c1097e12f8b7907b509b60a0873880bf017c09e83be81c7038c07c8454809f09b402743e1877a00a214fc29f02920cc2056c3e107c6146400a80ac8ac7158c3144745965201ba11fc089047d1d0e0e8916483c70a14105836f2186443c0f1473f81120a9239cc43708e51c0609087008e6715142a489791f41167e2cf8b0483c715940f1451d80821472157c2af05091cae35181e108ed13262d784c88e27045c01445c3879e170a097c09f025d1c3e0f480aa829300740a44709a29e095a0f2c1d303ca036a380c92f14c9060637481e903011bf610181b88def042c0f146e981b2035c03c46db83a213dc840425586ea0ad415b805904a9181e05086068daf00f43ff46cfa412333212ac10b04a9189665c862507b51b1e175815e8d7f055c0aa8e388d73010c64c46b785d6116235aca2d1e911ab674c8e9f07da3a6a354c17909511a9631480968d43168c1ed41498046052234dd26708a91a4e3378673012d157613f855c82b307440ef84f702b1190e0ab86428d0b1a1431a863320351a1e1be837f03a246ea342cfd70c5e3f4a2b8c571047117261e783ab0b9119ee31483aa8caf325c64744198686195c20c466b8c361a5c58b42018102080414f465f855a07640e88497036d039e07385c28c8f3b7c697464382aa38ca31cc9c51cb518de11d809503aa0c041e783da8c4333641e441c98392137230dc6c10cf518662a985f88c2f0a6420c46118086487220cc2ad046a1062303c25502e2102403c4605835a069403c43e581b20f92280c6e90e0604221f2c04107ca147427344a3966218bc280876481cf128c07345ff883a109a2cbc62f0b2e2cc22fccd830b89157629d8798809f013c2ae8bac8bef18d476845f382ae17fa2edc1e9014d175e11c8678811f023c01445cf81ee05222dcc5b91e42111c79145b9889a112c7f845ad880211ca2cec7a3090515ee09082ee8af30de458c457789c612a20bdc17b02ef05dc01445018faa14022b4c1d12341143e1b9813b00f1140e32c80fe89ef044408e839089eb082405f807889e709c41398e9289e3104c8a644e780ba016403c4339867201e226dc7eb088112862a2916288bf1ff48858c008817022403c43e581b2057202dc05b02ae054c77f405b9c7e055471740038006016a1e9c0030a050f3e001859c8787000c25043ab800636720b3c00302cd0e6e0018a268663000c425430d80063212185c0030bb5097e0018b7283d3000c46141e7800617da0f1c00316f907760018b8e83ab000c2fc415d8006117a07cc00301f1028e00180a28217000c2b440e78006102a071c0032105025e00186a880f3000c0f44053894618ea006c63321dd00261a68b928007000c0048053179d0026001807903c607540b080e3012e1a4c27884f50d420e645fd863b0c66) (ReplayFast.packedGroup 6 0x85656d821515690ce62e389b50671146e28d83da896b15b425a459f832213122c7c10f095112d639e843f0969138e25b8ada895710cc27186a480c712ac031880a87d30fa451c45839d0639f41fa8e24886f008c21b879c8aff02a40d685da8aef01946968d2e8ac7158c4a8456f80ca34bc1ba80968adb26d412081650c521a4a2b1ccef15c90c5e1e783168abb19dc024433d879e0cf21c3c4c1070d153631a8c688a670f1c146432386463caa298c2290f650676114819c8a4f088c35044c98d3e132228fc4e30aed140e2d385628833185c20c4225844a18da280c0330ab912d638a84b50d9a1a920bbc2e102ed13d6494828a89af16141ed441d851a0ee61e2847687032abc65f8ae6815b0dfc6af837c811f2a044a982c515cd01262e38049070231c42e389b504821604526815f0de602b40af8119015229343798111023a1d0c88783b90aa627ac0b28bb30b42039c04740ad8d86296c59d866d01590ee63a182410b020a3423290cb01cd0d9654f85d5156d01262e386230091085625b8a14809331c42e38501009216041208465219626d42a58215084e113c2f34215878a160420f841d018a0324044c7130e6d012628089b50b8e160402486c3051a154c17489eb176608e422790850cfa135c28140498a02109c02480890aa62ecc27a404980921bcc3288afb022e168415240898a4e147c10a84270a0216041e48365076e0ee41448cd919ba45bc1cd80890e260272293c42712b216ca28fc501024a1cda15ac065056a34ba28bc94d15be0b345544501936a16042e382f50aa608e428086c312b6440c2f345038a062a543424503965e2e0c16689648a03171c31182f50aa62ecc21384f5a2de34ba09ec2b71a5d02b60568c45027a1194352449584861faa126c39108a20ada08fc11f049a1a7c24a44cf895e27d212dcb6d227a096a047c581011e0f22230cffb0c5e3fda056c20d083e02b40b04455a2d6057a036c15300d9113e361823912b5111631785390af9056e106815a86830f045d142a58b020f041a0842682f305e415240678062019a07ac44f01ea111220dc7070211074e0e984fe81eb03d422c42c192620b04495406d8a0201b2205c391056505c6091817081c7038c26743e984fe09cc72143e5a2de023434143d381a63aca13ec7e904fa0b0c2cf436588360f221b1c391056d0d061a0841c867b0cf404b4341818a14ca0c3c691030d0c3607b830c82671a3c099433f8356068403c433d8216177a047c4270772106c209808e867308e433e4335831e3bda07fc65901fe0cfc19e85fb13e50cae0098cea86473a5c1f78f2e863f140c933431787a60f6a185c3ef07f6414a165c0a9024606a42ed42bfa20e3a0c1fe8e24854b138c255426f929a026450a4085810a102a0e2c9a1038a2aba133ca9f06262a12130c3fb1cfd09563d78e20834f069c12a83f907f63fe212acec907ee3b12128c5cf0671093e33b845883b31e5c17a406383b2018a10cc4d30d01069e7f08fdd07fa3b020ccc2ed12c20bd20c6c0472249060630a8a488037006c8978a2e82870c940c6822c8237109428b80a8820f1b0c2e340ad80be0f22038c3c50839006e00d8071158e1d0c056919b18e102b600d8071158e041c88780ad1afa0824185832a815b006c0af80ad0152046c520410780e2006c563810718e104f60e9813783c20582038c01b02be02b403890b9027a1c02083c2230e86057c8cd90b90082020409b407180e231c2051c2230082020493181370145039e1e285fe815b039c31e80e7015a098c00d910f02862db488483c90ade041a0a1c0e7015a006c0af826105d226cc191826681cf039c2b280ad0036443c131810789ea31c2073c01b02be0fa412d40ad80362b1c038c01b00b343643e4815e8037006c31e8059003616cc39b8d89063e098c63882c716da099c10f9109049e09448a79089079202fc30c8437086611b44ac909b05b20f5c66680d9025e060202cc01b0c7a006c2d987371b122e143118b6d22120f241db80591a0634c434682eb015a069a02cc1a305961a6a00dc05900361f7c529854b0bf1016600d805900e244241f481071836299c131845901ce42ac2e38d850f7d01c60388c70820f18748d985c680e3016400d854b06de1f8c31186c901ce1cf42e181070c3a096c60d40598fbe006e10c801b2212438c87383e9002a005c02c8c1b14ce01c48a181990e721bbc3568ccd02aa355418b4071843201643d58a531001016600d90e304320f1403881cf13864354638401b8432095460d8a6704c6096c11088951136006c02c861f1b0a077436487ab138614c42bf832b023e02fc2ec8c8108c1016639c83c71136041c3d58a5308420c44669401b878e0f1444d88950442160c41180590c3e361400d80d701b2038c0a1811f17320adc30383e506c5050e0a1856d05ba147422a401b884e02a41b2812500360c748c74059878e226c844810700b20d941f2833484ab08642c38583078a01c41a081cf03be096c86a887714822ce43d9832a843316cc10c851f04aa438c2a7913d0b1e0eec0ef89c30f660afa12ac5271b121cdc2d9825b0a9a1594127825108660f145d190891afe004c00e84770d1e1a5c34f8255054a34840928449058e2c94055896684b709bc12d8d6e8d371d9c4a6433585ea0cd434d446186c6)) (q (ReplayFast.packedGroup 6 0x43c06683c50272051612c801a82732c6c71f8f6d102e3dd2087cf6b1cba05b47ec410b80c2025e64b8139004e042c04b810f055a11f44da844f0cf504e6013810b061a025c09982ad00c211f419c8bb30d8a04e414687e6827304e40c6910908b104e623e85c5136a0a2c4e18d8308ee0ef41e08eeb05d21162085c01b2406025c31e8673084a19bc030802708420794146828b0aa60bac30c833d0b8a1bf42d091750c320d1409b83570216189c2d9410b88220b1c30a85db042a11845c9880c80c3042c04b806105d6084a030c10b06c21fd4120806106e60764085836106e648044da837504ae025c145916680c3042c03083610fea009c12083a7066e14ac8ba865304ba114c23786e880c3025c085802700c2116400d82eb0511018604b83c90442042c12080970ce619bc030410f821e1f12085c09723920ab401384250842035c06c89b50482201c109855322ce08cc0bb8bb3067208e41458c910d561a5409c82ef021618a209cc0f710360b8c17f81e8821716fc04881010a3a04948ba84390ec205ac0b48a96812f16c401380970d1e1a3434a86c10d8a19cc36182412196152c5d9801b0842042c51989b5078a0f1c06b80d908b2360c28e84a90dd203d40a2833b1746095c21884390bb60a8a085c3c5078e270c64b8477095203d204bc54b1766042c1b780970b1a1f9a04bc7df0a9628cc29680270672025c11282848217480c00d858d049204dc20884250482152c519852d0842009c19c83450216025c865801b0b1a04e44da81650492093c12884e3026e252c6a185730b62082431481c31726203c58542518a96025c519852d027205946a18438849f12ac5e3424994660f3c00d858d084a189c33d422585d60f1c1274139804e0d8419c410b8a962ecc9018430812f09042a582210aca0f6c2d0840d047602542328097004e19f4212835d06c20d5c08581390c3e189c89e828304920bc409386a9078e03d209cc54b0aca149c11083db027205ee2c6801a8273450c2d0823b012a08842a584b505e2360c09385fb19b2007490085ad0b3204dc21884110269042e2b2854b05ce089430740278cda19dc33882ad004e08ec085809502f6152c1e28a3302ca006c141858d1b060bd417681270892089409c8257003a16b2030c06104760254085831b08fa084c18b86190c4e095a0bdc63d004e08ec04a866d0ce2042c269813700ca084c2d983ab0c32189c384825719b2111c02e8472804f05ec33b84d909a612b42d891c904a206ec5cd828b050a05948658619004e0a8e1458573026e252c31485c3026e068c24084c116150a7e1a3881484a319dc8e4880082f7006c1e2828a810b0ab414f808502f60944151470183da07c44c7430380f20d0c1818096809b001c02682930552094a042c14901091bee21984c724091bce2f7860a8ddf29345ee46d787f6211a369c27113a1151e2a3803104ea08b2169c53d04f20b4c4bd415982b20ae2353c1770f9a34ba303c1570b85023624c808c8a13054c36b45018bc614dc280850917e10aee40082ba886f19141a58d8e87c3264c21b83e085c700a412482e2894b0ab4252861a847f29d455b82c5128506e65a8823f037110c644385be81df03bc374433b855a1e347f542df83320bb416f833b086113062e885d3160506160c2863518d511f62a5855304250c3634a869d0cf90c0e181830c8633130425e8ae284270a3400d41778aa608a48b380430b8e084c69e85a30102193c1ab81771b1a029a0bbc245048e05dc1ed42138086154c4438c1302ca0d8a0eec1dd12e2057c50881dd024225c20eec2131432172c50b8a0303ba0b2450641dd942e1b4c50a81dd14360c643538a0e8633084c5298a18847b187c8ec42138da6181a0eec31914061b4c50a806510be120423e8a1914261b04109861d03ba025c5048375012a08f450343198da62854240847d1432284c2c6831882ff187c0bf46d3a25e285c50682cd084a24da356c5cb00351a9e25d86b1126e07f427d87bd0fee1a9c917897106fe1b246bb46a7868a22641a98a0a8d4b04dc350c4250b651a4e5768313134d16f62de82c30fd916f609b85bd1515044e089899a86430c845574513898e10cc28984ff0d2e291226dc03124510c7e26d831e8663270c06d80bf066119ee09b85b2845f0114117464b80d644842be46378d1e362a0dec137058d04ee10181bd022a048c09d4629955228c456f4201840205cc929461784820b8a30aca1912e2181e2408a148bff111c1d445fb8d4e1d4412b421594f62afc56d8215198e2a622fcca81155e0b0c57345d98bb200a2168c5e305a1177e2d9847708e6111c89d45db897a08522eac46d0791038e22c86050802038a21cc4391419018e0eb806289c712f427145cf80ca350c2df45c3826e35d22dfca9f19ce2ada1a3c2c3140e0d1c53845718716014436944638cf244ec2b8431b88421bea104c137034504ee0d98463067d04e612089b50cf504de1048137003604e42c684250412293432587468273006c10481610276192c0af874302722934580815d051616fc18d8cd88b7f006c4d2828c8b071e642c144398872285a0fdc1fb1595058e39981628a37421428d45a78a7e16fc84f909680cf08ac8598066893f207c0198b908117127c045430b86160fd4815456d8a66006a26fc53909bd) (ReplayFast.packedGroup 6 0x3c2c3c987f10ee20ec41e681e9041218ac92041e9967207a2104c00d0b2614fc10e89871e9a17bc1c683c11e862f744dc86d90a2a156422e80eb075e1fc40228209049a04dc21289450b6e29e2126cc870afd08262aa821f03ae147c5c586331e4907a6238908f0b5a11cc136868f0d2e01fc04081cf049a1bda01bc1e90aaa00dc1e08f8c806f07a42aa82d7006e3e5c223815f0c7a06144f241e987da0fd403680450bfe0f040f48f97006e3e320f4c3c1008a17fc01781e9208a41240a9853f17fa18cc7f341e9806e054c02285ff20b61bbc7f9863d01e318cc4cf406d9d5e41bc4c3916b078238ac7798e9d1dca00de072845d075e1bfc83e400d8b62003477683fd07f60c2c82780371f2641cc8b58e8700da3d1a01bc00d1dda16c418585431dda00dc85187250dd63fb477680371d0e17345d483c1208101b64c383c1209600d4820400d81e202a4036902b07ee413c0068f470a82060c0f441cb82a6072a0f4c5091d0d03c6743806d20560fdc827800d01e23d1a033c00100cd03c6066815305a500360ba8a47209641542f78e87006600347f640ef81e203bc6064175836207a2036c1751e8e08247c9806d0896412c226904f20aa3a1c33085751fd9082603681751e8e113482790550cc2112c825839900f241cc1e084251d0e410422e820902ae3fb2104c1370b6208244fd89e9227611c2104c137043e01142d884bd062e2e040ee417580da01141cc85b102020bfc0c182f9209e0c347c9821f20e60f04743815320aa19845c0815f06360cdc4fd847b041228040ba858e866f10945ab89ff126a0b344e4431b862e121420d87a6862f082426589ee861b0bfc0c1905510061c94382810902a63a1a17cc447036a415482582f920210bfe03683c11d0e410417f844720aa412c2f780e508ba10bc57b879a85ff07748278e8702a601b402284bd096e064c80880a9066e0b8c526842522ea27c20d7c051061a02a2036c04517ba0ea47c983c10a6a3a1c820905500a20c3417f81af015200c40c1827100d906be82a904f0cc216c47a380a9035e1a0456742ffa082014418682ff13963d1a17fd04100a20c340a982ff01510c3606686d285ff060c08487030e4643e217cc0e514fa1fe4382907d1d0d0b3e39187e50e4a00ec2f782cf0de50b8e09b920e85230be41484269806609a2165c1d30595028e09b80a282bb074c0ae42a38d860a8a0b8c11902e1096e12c825a825f080c097425f8e56097a126c22904990b4e2a08a87093d0b0675189ab1d810a8e32689548523187c233425d8b16135a127ca33051904ae2c3863c821b38ec0868f5902563d5c2f1824e825738ec095827b1e5104ae71d82a31e8204347ac854102563a841fd80d304b904ae0868f591c760b4c782854f05463d04148854102560e8c3b686ed21c238ec1698f0505220b02095ce3b05a63c1414882a31e8204347ac854107421db4376812b05830a0c160412b854604347ac8f4107da3d2c1fb8f5305c612342a0829107421d8c3c884991e9e17d43fe80831c760b4c78280430f623ce40958f2906f22962171c2a31e8204347ac854105220fb47a583a10eda1bb471d90df08263d145d48f2885a70a8c0748f4081f349ec24c8529010e110c5bd80f885833c341348f2885230a8c7a080331c750436148810d00350a4679482911c750a9e23e8bb2854b47243f342a3878e026c71d42919eae057c31e863504eb055c4cf424f9eae3ca40af863d0c6a055c4fe409b9eae09fc04d8ea1008a093c7ac85370bc609d406683c11e8a2c3416987d30fae3c1436887e10d7235047888f4f1852261c7a983f11a723d2a13acf5701363a841278f590bc614dc13f83c11e8a156c3a281571e51093e8e7829104ea093a148c045019a34e460980a900ca171c39d82a484eb227c78281770b8e01843118ced129d026e7ab827f005a034c14882751e9601dc04d86f10dca0f0403580511e890a467ab82751e960fcc7a9824f01a600b413f889f0cce3c1422e89871e9d09d67ab82750a563d6213ac469049d098e1fd81e084bb197400387ca84a30144369424f87823d12124c27900a200c426d822d05221c7423f8ca4844b055c13a84da821b38ec79482590a960f1c1e28f411e8a00cc0288ba90dc61ca408682831e1a157c60b8bb31e2104367a081570a4a3c12063c37d021a0dfa03cc0a905d6191c0e9819f0352046400d8235022a049417482eb0b02010424b8079018e08940ae80290506090c1b1824d02921a7c34c860117ba1752112c1150352067c0e98041092e031c0ae840a818f139c06387170009082621e84bb099d0786019850083a707844e581d283c310940f041d383a607820f4c137015107860f481e10d460dd41b7820908ea491c10ac941026e0b02104c37506de291c09b8d2e83d302440f48209054e098c58d82a084130dd41b78d2f0412498c04881e903b6025434e83710d2a0dd4175867d042a35a46a38cff1a4e1994155832915e50856931809506e60dbc11282f7042a0aac6918d010cca15e2112cd2b17c633f210ac13706e60dd41b78af115d62bbc25d86928413498c68c82eb1ab22f8c6c041d38d2a074a0f4c01b012a08ec0ecc3c7051506de285850505022c520c6c73b0f1504ee32b8c97138604ea0b6cb510e7e06da09cc0451a71043e1e383c5019a)))) (q (q (q (ReplayFast.packedGroup 6 0xae1fb928c804f0fec331802a800f038479a8007078e3caa003ce3301a2013c0748f01000e3cdc79a82631d2e07841f680271e5d001e0748f01009e034479b800707da0fec7978e97004f020c02180a6800f034479b8541073e1db437c80871d2e034c0038026810f034479b8541073e1db437680e91e02021c78c82691e11001e003884704f63c6206fc2832279013e04080df019a034479b82ad00ca38cc0758f0101de3cac1fb83ed07f63ccc7978e970106010c3a486e90802013c79a80871e3234c46a18606809f00cc0688f370a82178c207804f1e5a13c478440ef826e034479b83c7084a3cd431e85e3034503ae0688f370a8603340188271045a1c8439a80eb055209441688f2d078a3cd2075c0d11e6e037c07581571e31037e71980df1e563c6413d80d11e6e150406685f281bf034479b83c7156e178c79a40d181be03444a18e3301a63a5c0548ab70b8e0b341af8a9e81c7250c1538430812b02542e340df81be038c78c8f2b021a18cc6ad8f0122ce172c0af899f02ae38ca071c3c71e6a0386719810d0c5e3c640af86ad04e9037e74b8e33005a034c06f8f2f06460fcc1e083c71e663cb479a889f04fe3c0433389870739037e2d086511c6628cc79a827f01be3c042a985c481bf2c6c79540d1854e171c8e48430813711f42e240958cee315a043c28321c502060438081012a08ec1ba836f05120aea040c081012a08ec0ec9108810f0f1c040c081010e1a7434a86a306de02440ed856f01a2318404d8c5c81a30dbc1ba86950d461a742b785c301a2054404d8bbc81a30dbc1ba86950d461a742b785c302a62f0204dc36f06ea170c04a837305ee16f4541408783a602060f2869d0d2a1a8c1b7856e80ff18c4140857c80fb16a4373802680f70d7c638406d8826435a034c0510abe099460b4067835a020c24c927b01f2021c29480e280af015c0c981911da1015e19a9016805700ac28685a680ab0144325404d854e0a942e3402b8a7e18348ac8980804f00b42164017804e171a006c3e7088e0ea400a80170ffd000600683ed07ea000476e80370a860f047158ee500a208947634001806e089c00683ed000201340208f3d1d0200ac09b828d07d2054c4be402b809a00ac01b800d07da00040208f3d207a0154803854321461c843f08593173e198c39187e50e4a1c1474081530212037c07090390c12062c2f685eb0c5a3a046d48da70a86089c1f485e100ce034487f405599d203c2026c00d07da000481e800d07da000401b804d1e7a3a0402a818321f21c94382812880ab00341f680370002089c05580a901020a341f487e724060602026c00d07da000407880370b26150c15081b101de015422490310bde089c10b838d1d0200c41f4822d0e3a1c94391872d0e321bac3f285592072401c01d8fb300f60a4c15482ab1f5a015c066828d009a01aa02bcc55051a094a02ac1b100f900ee04090b0800303c401b854300023854749803b0782412402884f309b500ee0a58153013611340d880ef1011000603680370076150c078800d0b2601fc40187250e461c8438286eb0fca1f8400086090b7618cc02a80cd1cce054c410400190061c943d2865b0cc600047458e7700ae111c0da84e51cce13e40aa848a80af18cc733400190061c94382815300021bac01d8069019a06ba02ac03701e201b41e088030e4a1c1406f87230fca1c74368803b0a8616dc2f285e10c1a182428585ed0bd605d4070805702a6053c23f8e8517da2fa41da805521fd06be40187250e0a05d60548ce9030639dc094c153021101fe01b8543059e200a036c3c101e201fc71b803701e201fc7a18045001a00c402881750252111c7a685ef08ba01b438e823082eb00c42a18593004609c4369822d01561c8c3908183036a1d4c3f08f35173e198c1668350825303c484a80370a8601fc1138129030606d479a90f90cc61c8c3f2875314f20d3c7a68327224e2e8c179412981e200dc2a1807f035e3d0a03fc04500fd03c600683f11d1a03c40ab8ff681e300341f883ed206e417401b83c1208e01449168ff680af04a40844037801a0fb41f88037206e3e6c746805720ba442417586ef0b963d447fb815301e1015e01b800d07e23e6c2d8856100ae4174340866320ba3a347a881531fee18f40af86331401015e1f883ed206e3a341e0904700a22f74225905d20b214fc33185ef08ba015c036c6d10f220ec41e6842a806f00341fa83ed006e3e0c76e806d200e05d479e8079026e0364740837d1fbe0de40ab898e82eb00341f68fdf02023a040a8903d1fbe18f40af80f08253060c05440eb85c647242e1406d808606d467480ab01b2035c0408e8100ca0adc1758f3d00da05447ef406d85c6170c33a90d2806f00341fa83ed00da011401b80eb089a111c722821f0aaa0f0471b8e8b1d262fac74280e50bde11741d7842f0fe21e4c53e87711cee12c40da8e4f015204dc21281e90c7a16ca075cbdd1c8900de00683ed07ea01b4022803700ff11340e981b101de01f60ba8128806f00341f683f500da011401b8c8701363c0c10f8555130e0f047a68f4308ba03ac78a820908e216b4239868f0d2e1a7c03f808100fa073c17283028413115431e8f2502ae2e22075c3c11e8601444c38f4d08ba2f742aa821f013614fc6438045001a03ac25989b9075e) (ReplayFast.packedGroup 6 0xca427e8b20831b000c0068077188e307c33184eb09d20fb45a38b4b06122d2204dd0990a8d019e27784ed00ce1dd404d82631b99026e27684e90c5e330c2418ce11b81019e27684e90db21e8c67184830c5e37d2006c09b00ee000c0068daf07820f1c6e88e1117e6330c29c862f0da21f4c2be825904f24424665400d8136000c27784ed031a063c10b83c71b9a2fb402883b10eea1dcc36c877d07b237941e38ce31bea003403383fd1c0d085e0c784ef09da364c5e6802d00a20ec43bc86ed179a352c00d82591751063e1e083c51b5106360c683c10006026c31784ef09d613b427484830f3e1dbc3c883d919c6365c6cf841300ce0ff46d1849915790636001809b0c5e13bc27684e919aa364c241879f0ede1e441ec8ce31b763704006806707fa371a04dc18d013600e403b800318021d8c368806707f637441048bf280cf13b4274818f083e019c5a784331691063e27784eb09da2d045a18433167d063604d80030a8a0eb401c807709de13ac1e28c01031e1da47088de50f6e0fec2618413031a381a0c7c003007208320c6c4991685026e001803919ca01dc6fc82170ec61b4404d8dc1078a08346fa409b84122f7a03bc003031a01dc60c84ed09d211f415385c5181e18cc2d0848318661e7c3b78cf480ef01dc045c5a1013501de0018077047e15141d680390b8e196c1128de10cee35e460087630eda1cb43938395196a154c2e28bb30b22344c14a808b0652077469a818f19f101de2a8818d00060f041e380772192093203bc3c70782154427784eb09da13a41298c2b1b9a01dc31784830f3e1e843b787f319ea0f74686850d246a196c26f425389de13b41298cc304c70ec40288bec84a715443ba87730f461df467a8bd717663472126c4ed09d237946dd862f198616743ba423f89de13b423e823f078a2f346c9805107621dcc3be8bb32196341c67a8d96847f000c2778da90c5e08fc20f863d158508fe274863d15c108f63d683b0845b19c42e3420d89da13a4106422589d613a416d83f90f69087e3188545180243bc3b2850b20f5083640c8c00831b063427784e90419018603091ce831b0a9c2e3818d100e45bc05481cb86be34ba0c6c0a9011713ac274818c80072fe40018e170396333c13c808b1bae0f0458d8db48117000c70b81cb199e30446614003811637b400190cb1c39022e0e58ccf044a36d42a4821f1c2e0f145fc808b1bad087e5fc81cb199e08b410f8d24845b000c1538e1c844b072c66780031c3a0a9c1e38bf91a4a385c10fc0310f72426467a41cb89de13a40e5820d8842109455f41cb800638742a98bb31a4a17142d08ded19ea1dfc39888110552171c02784e91a5e0d7c89780a904de3132033c4eb09d22b6a001cbf900060f046da8067189a098c1064067800608946f683c11b6a072c667821f00cd08960018225078236d2112c1e90ede1d8c66f8bf8843b0fb402740039bae2fe40e58ccf043e13bc276805107621dcc368877d0ec608746268043044a150401981e9074637b41fb80031c19089627784ed00a20ec436887d31b6a0f1c0c48e16843b13bc276805107621b443b1802d042e36d41e384691c2d085e2a08a1c841b0f1470b420989de13b464541cb839636d40748bf883d30fb41ea41cb97f200c42a183c71c2e09e432083c71c2e13bc36883b30782375a045c03f09de13b41388051045a1bd41d84067809e0fdc70680430a82000e0418067014a033406c81cb1bae104c036808b0a4206440018401077d072e01984ef09da01441d887790dda01ac13d8d6a80cf0e640c181b1021a019c0e58e00806f00dc1c441e7878e0f140f381e91d822c6c75141e98f5e082406981e90a9212244ef8fe884133dac1fd8f7283cf0b040f380d304123dac7b68f7300a21b5a104c9ab03d33f847ec854304a1079e72e89ab1c7d079608c815e81ef080c3c2852f05de03dc014417d87f6013a0a7c6af0e99050605f8243050e06746a182b30a62153c157413d8c3a177487683b70d0605040a7817c81f3019409e40d1848e0342040c08101f1019e040806683b702040f441d98102206a042c081010904ee040813a83ab02041984171810205c20e9c081067d06be040860481ef020407b412f810204ba0d6c0810a0506a6040862483270204387419181021ba20c5c0810ded05d604084e682a302042e440038102000a0a7c081078504a6040839a821302040f340f181020752077d1f90866129a071c081033e1e140d4800281c33f3c58d8f6881a32d7c298408788a24602027c06501a2021c078823d01c22644542813101e20194043810901de2adc07181dd017e294c6a181ed153e08ec18986bd0eb61d045918a57156245cc55a804f00122aea071c34501de04240668d3111b2077454f80e3069a2aec327861b084a0b1a084c0ef01c203c45ac81090102080c04380bf01a208a42e7824514d204bc39c4109884a03ba078c0ef084a038416340ef86ca44bc04380e10c462e140328991156a2aec0ee84811572435436481d1194e0adc6d98a9281d7083421d40e1826e0d9406880870c7e441456391a9245e1aac3628b8506a62ae455b8ab5150a2aec54981dd0c2613a421b91df0bc21f42004c4bf001103462918a3d010e2adc164832f153d021e11f85bf14a604dc68186cb058d013e360861d0c75)) (q (ReplayFast.packedGroup 6 0x9fc05386d10fa60456222810c814f0f0478e855b1c6235049288f2108b6312c0868f130a7218bc288404587e2013a01dc3c71e4a0f040418f1d00762edc1f18f27080e38c41d986d1022900ee0418045014e057c09183c1078e3c940228421084a201c86b8f270a32178c01d863d1289048e29685810842435a040c0810b8d04563e98188821315041d040ff87820f1c78e82491e49033e0678d4081ef494c0ea40f184e209ec77f40ef8a52075c0ef840103b20a741a140e3883a16ca05bc3a50bad02761539180813701743ab4081803e02a203dc301050901de154823708a1000e001838e80db000c8ee405d80061b7a026c0030e21007e00f81cb00ba01341b08b81030e01b411a8177117a2ecc15b406d809a01741b08187026647645c0801f05ea0bb408a914b0f8a012202ec73b003e33dc1b084d9009a017403b865f0572090c8a1807b016e126c213806d12fe19ac35a407b809a007c1b0805d046a160439d8cf700ee197c15c82470472090c12282b709a206ac17481d30f0a05c414d81a907b618dc213846d07c9017639d801f19ee0d8426c84d1009a160417a897300ba125c0d581a102321a3c8f08a5d084e1e0c094405d85ea0bb424b812303a603c415c82b700ba090c16f40778086304c0bb86b9072231dc15b406d8b960122026c07b003f007c1b0807706b201b410180d7013e0284156868105de04cc120804d08ce076203bc06d013e0d84156819f0406007c0b7878f02ea038c09281370e76006c5cd86810266090486491b3057a0ac200fc06d013e02840da82ad01ae06bc20484d90362069439d80f705de01dc00f914b054e1fbc30b407780da06d40d884d9013e028415680d7035e102420081a5026e1cec07b82ef003e452c30d809c80db01dc03681b3027501b60368c8080ff0bf411b407786c2195a036c3611179019e04c81dc80bf253409b899a807f144c347868d01dd00ee26583a8801b0ff40274003801a00fc0018bff00760f04615807f1755000e01f800d000630e401d83c701fd000e01d844b001a00fc02f8c0500062eaa02fcbdd0075000e006803f00760f1c6208279001a00fc01d83c71882000c03b8c470a7e0f043178c2b0afa41fc104403f807e00ec1e3800300ce2f741e0808100be01b2040cc8919aa31ca02fc07f02a63734657805f19f625ea033c03b00ce111c040809b00760f040018bd70f421fcc31787a30fb2335403b8dc71ba2310c0db8d508137000c0408cd501362f4a040c03f00760f1c64483c11b9a2fb403fc4ed09d2054c38d820880cf00ec1e380030782019a02fc4ed09d218bc243403f80760f1c0408109007e00ec00184ef09d22f5c3cf86d10f22338c03f844b00bd042601f80cd00760f1c03b80031c2214fc1e08dcd04a233145ee844b00cd00fe01d83c7007e03fe001809b0852019a04dc3c100750206001803b17da33541e08bd2807f00ec1e3803f0da20f040408d0517d9020601d803f0da20f0403c83c700ee000c1048dd11b9a13b42748cc3195e18bc87c87250f4a120a03fc03b078e13b45ef8df524a20f046e0403f807601e41e3871d007e2f7c65d8df4807f1f4c38e803b078e011403b800308960ea41e0853500da00fc87c8e111ba218bc13c857c807f00ec022844b075214d41e0807902020f1c001803f195e01fc650406d97da33545e9403f991201e4662403b807601b45e68077007d01b601d806d00ee36bc001803b1b46198404087f90f4a352c27684e90c66055c24340818c1218cc6a5406d810201b2046c3f7009d02060198003166208343b187690da21edc10480811b8e0f14703408187ee130a036c0770006063c0ab8d64807f00fc027405f884a10845b3403f97ca0fdc5f9403b89d613b4274805f00760204636803f026e2f340a9806d13c227c421989e880db04dc27784eb0846276426389d4807f01b4054803e810300ec036807700be36bc01f800309de13ac5238449026e01e40409197179a32a46cb80731a96164c04d83dc8077000c03b805f1b5e14fc6cf8ce30f221fc401d8bf71ae100ee01f805f011a31b402080031b3e338c3ca877d00da00ec6838cf522f2365a046c00300be367c671879b0e0e039483e8bcc80db000c03b805f1b5e00fc0da8d710cc601b426a873b159d01b627584e915b61344571405f807e000c02f813700da023402081b1148e45e45ec8ddd00663392046c08d006600f45d7408d800613b42748c010ed21e8c2418633021203fc631405f807e017c036808d17b207d4084cbaf000613b427484a10ed21e8c2418633178502360018033166203fc3b18ce50da208240c6808d18f2115c63f408d83ea1952036c00300ee01b401980ff011a3394646406d80ee08745f9405f800601dc0a5818f17e608740018545029604240c78bd3007e13bc2748bd903ea104c03690df0a421ff402f815b16cd063e27684e913ce2cc20c6cdbb03ea31ca084c4ef09da13a4242879f0f461b443b4823c807f00340018c25007e2ffc5d580ff89da13a46648b30811b07a43bd8812807f00340468c05001a00fc03b8c4700062eac598876d0e4e08c2046c00d011a30e400680ff05d6307a07fc00319c61e443f8800d00ee29f4623408d801a1124175808d031a30ca046c00d183e112427584e909320234628876b082a303c07f8c150212) (ReplayFast.packedGroup 6 0x8c0108ae5133a347c897801b092a10946974023803604dc2bb86db1a5d008600a811115be05fc00d40159516044456f912f1556005418a86ad15c900560888adf225e00fc0838d2f133a00840ee8acb02222b7c8978aab00ca227407580b5002a008c57383630b120a3c14b875706662a6a01fca8b0262044456f912f15560c4c01081dd06d6006c07f894f159600fc56a847f022900fe0f88095007e107c5738add158216240b580b3013503fe0888d668043044456f842502222b7c8978d2f15562a2c0f2899d062607dc00f8ae70d66081c032811b15ca2b2c26a812500422a6c086837b065a1d5c11d874b056a298414780ff223a464c2d584a915b9046e0888adf20ca2b2a08ac5cb15c904463568acb09f229340d1410d86ee205454d801f06922b9a04cc1ef013203a2084c2bf0211042e2d983e10e6d042671482611d1d00a601482450009016e083805a8027004c08f4107804a170a07fc1b902d9014e095805281fb019c4a840f38976278a074c5b7029d022621f92350a35011e2e38047003e34bc00c8065054e0d8c08b80f31a5e006c032801902220d8c2d1824e808f154c5d98065008e34bc1b181170bcd00660938089003200940fd40198032011c00d828d0112145c2c68cf3090203a200cc01b008e0a1404484251a5e090c00d8047051a022412c804100320054009858d011a079c3aa841081d3047402d4089823a011c00d828d0b1a44bc00a80190026022206fc5ef08ba10ba004cae519e62ab40048c0a817f0024314409d8902268202fc0df1279016e699899c804b1094356813700ca006c0128009240610446a1805b2286043a02dc0650036009435681370012480c208801f23020274146805b009e1844367405b80ca006c356828d026e002400f9181013a18445ee89c30782177a004c32f00ca006c0128d430d5a10943668009115209148c0809d026e08a4210804f0dba016c0e780d9199a14cc2aa83c1009616cc3ed85d904bd016e0329181003600946a186ad084a00244548245017e08a4534815d00be006c12c8065045e184402d405f826e04bc2d94009865e1ab409b89a100120244074899f0c2601948c0828f0036350c122823b017e009406682290822017c09786a080bf263c4d081dd0ebe1c042c4875b0eba1d5c3a0870d0e96295c17d91af132e071c4c6819b070a12e402f89950df62662004c0bf00ca006c01281370382036c6408411131e08440ee8009133503c62db86be81d3019400d802501d22a342c6806500360094074863d151903a6032801b004a04dc4c58481084a2a2206fca83059a2a2a069c6af0b6e0e1a037ced31da214e475f85f701be3a9413b8e2302ae151c01887250e3e050c37587d501a601ba06fc0df1c46001c75f81551da214e42fb802f0502087c8918ecb07823b3206fcebf05d23ae471185f11da20a040ab85390bee2f4436a87fb0fe601bc37087d5064a034e166868a816f0f5c60440ab826e104204bc0ab0292064a02dc02d00b6054c58d8e5c812b025461881cf077610942c084d30d86023410c82eb0bae44ec1dc8d0a812b30c40e783bb084a160426986c3011a02dc429403f898e00fa043c6c1072d01ae5028a7e80c711f40b28063078a18f404e85c7011a480c09b810b04f9018e2e3810b00c20f2400d858d08fa171429685c7240609041538137011a021c13e40618b8e15b45ee80610b8e0f04295808d084e1a0c035406180c2025a00bc095054e42ac053808d002e137432c847d0b8a16840b2822d02a20ab412089b50b8e04dc00d80630656037c11980d281bf0d9c0bc40d380360bb403d819880c7025405390ab0b8e034c356801b011a005c23e85c50b4226d407483c514d642ac15385c50b42171c33680df055a13741778233063e018c0e440e9845a023400b847d02ca05441e4821305de03a4235844081d3006c11984dd055a11f40e48a7702f1034e00b8c9f17ba29aa04ac6ad00d1023604a863d084a44bc2e386c300d2023427f40a7803e171a046c2a7011902562a58107084a2ecc0538b570129029e212817b00d1025627f808d83a203e2035c6231a5d01a62ae85c680770f14238402d805a00ec78d84ad1c6201a477f83c717ba3c942dc83c104fe04342838f1c80d338c401d808d1e3500ee01d8f2700d601a474a804f07de432c78f406b9e4a00ec7938e3100d23a54027827f07de3c7c2d0810d25063bfc2a985c10cb6165a034c0691dfe38c40788b1a80d300b401d8f2721563c64021855302ee0a9c3a48065045a025478781510d2e0d0c0348f070556171c539801f053d01a634b87491a5e03640c88305031500ee00d803b04b238c479285e30946043201dc81d1c6205f474a80e91dfe04243b1876d0e521bb41e28f1d00a2438c12c828300d63c1c06680690d723c3a016c0a700763a541e38e3107823c9401680d31e3a09fc028806b0dda1f7408a40a780763a547918f1b07f2013a046c3c701fe14f4792403b9e4600ec78d808d00763c6c79185c7003e013c05483eb0842201c78f408d811a3c9a01dc03b1e3e0f1c7928f23078238c40af8f1d014e043431e862f0246494422d811b1e4e0fc433080fd05462d9208dc15f023616ca091c3c11e3a38c41e38f250da21f4c13f8444814f0f0478e8e31071a0f1c79280451e4e0a9c787821b0b36))) (q (q (ReplayFast.packedGroup 6 0xc1c04069800601a204ec00708c5026e00180f880f3000c03c4097800e1d52047c0070bad022600182ca810b000c2bb408380061572040c003124d014e00380528093000c024407f8006023a036c0070e2501ae00186b880c7000c64c4057800634ba02ac00319e5014600185e68097000c67440478006251a01fc003129900f600189248077000c4a84039800624fa01bc00707b500ce001893a8063000c4ab402380062522010c003084d001e00185808003001c736800100c239e2000c021000214dc0038e6d0046388c2f180311c8209cc5f7871f0faa0f045868e6e8063013c0038e6d0046388c010800107fa00ea003c0231c4600cc0038e5b00720084000853b1cf618c40188e7907f626043b487e50c16142c00d82590a9900c61cc85c70cb600c2019c0231c4600cc72d802100024a1c7208e7b0c62154c17485b100060ab40238623170a440c6ed8089016a0772011c0210426008c02780371ce2008400083ed07e239b401dce75130e0f047398e6f001e39ea01bc043006b000c69c4023804639e2010c3c71cda00849438e40806705f473c40218036005400182830466008491791030d0e376c059402180ca393472d800319da0564002805b027e008402f82e905ee3952012c0030151007e800803f1ffd00067e9804f004a000480383fb003d009680c8025002e00cc0038057037e0772000c00100c24062000ce770782402c0288033000e1d3c7bb8bdd009e00040178ed1006a0ff48098447202d00ce10980332032000c03c8ed1006e003480b4037800601e4768817d23ea401a019c003042601e4768801b00c2401c02783ef1a924042017c0030271007e80d801f250e3dda012d0190047000c040401f80063b44027801f0d4e406200fc0030d7201e4021800107ee020c80b80a5093a47f40018083014a060c0038545055a007c20b81af0812117c07d8fc101ca499c809401f8306001c01e90df091a126480980e5179603ea004c0330741000e00d800300c6008c00483c50b1616142c68421003e04dc212802500ca46040178345028e08e401b8ba3015600540ee81bd0f862c7c12e84bd0b5e15ac5c983cb0f7612444b78a72806f019401191810012163409b8425004a2502017c009078a00bc5d1858d0d4900be001806300120f142c68425026e00bc4e185b312fe11da017c0090b0a162c00182ad04720194011918100c6007c09b80d90fea480412b8285046611e404b8083099216bc01d86030d02291c177402380120f142c68025084a04dc01187590155009631180028047013c21086dd0012018c00f802f199a18440874009851618f40178063051a089c00f81370006480c21080090282012c30886dd004a013c01b80ed002a18c40114025803e0092025c009005e018c14685570842012c84d84f48097000c1c98221049608e40a08233240610840318065003e109416e830105ca0f6c23386810b5e12b41ef81dd00d6041a012c42100c600bc21286110dba33340de4009805e00943104003801234c41a28d030d1e1aac1079227065e435400f8425026e00540ee804b0bfa2a6453d899b15c62b8432285d303da015455f80b900062a24036880515c63e1c02783192471015610780c101b6013c04880e88097002468186ab003e07740f9804f097a13ec3de87f70b8e00546988345041e489c86a8137009615cc02a85b701e61a245854055826e0272025c4bd068a02742db889924322a72004c01f084a04dc4a580bf0222005401281dd097e1084248804f0b6e070c2b9813700b6120431e8008803f04dc5c2805b00962e1409b801f0b8e01fc050809f010a051402a820301360c4420886bf0a3a1e140ba81ba8137027c050801f0b8e10240c8851d0d7d021600a8137003e051421280ff0302021414882c7242216dc1904085838a16dc133407f828a04dc025801f0b8e015400a8b85190202ec05e87850222016c078804e80ab051c43b404b80aa027c0508b8500fe035c053801f02220054012804f0b6e109405f84bb1ff206bc2008091026e016c0fc85670f7a1e04201804b1f62086c734802f1fc200cc0d2801b028a080c0668421092217445858af90ae63ea414683d1229a05d423c8fe901ba15c202acb85003e109409b813b068a0d543c38015084a02fc088804f03f2169407986451521012e02582230406109400f8b85004a03dc1aa8173027608040c880a103fe19fc16c80ef02f61b340d6404b80360a2c1468233004a088c101813701ee0d540b9813b02ea035c100812f02ce0212018ce6d161e39ea017c0cd078e018c1e0809b0036096490c804b1ffa39a47f490010a72033c02a8ff5005e00c40168f7308962f72025c3c70c7a1a9400d83c7051a15540258bdd0516018c04d92190c7a30741e08137023a112c35f899e8137006c1e383c1023e30741a08421051a013c1458bdd0096155426580b70135047e35283c70c79047623981db1385046e0008388822b0a34525407580ea1cbc6034111804a17e2086c25b03cd01ae00a8137068e0b0c314806b1725041e5398a9f154e2a841878a9081ff0b8c027408b834e022c09a409d813a2ba2065c153005901c6065807081d7046469b40b5953a2ba421b8ae0816700543e085628137000401fc5e30029008e55682c300d500863218638802b044456f8015225e) (ReplayFast.packedGroup 6 0xd141a9835b03ba1ab40068049009a162c017810d0c660004007400d802a228c4538a9d15c200444cf40058036017c00b801f003a0104032800d0b1601a400580510032045c0148043000a00d40379143021900360328041001a00dc037813f0066004c0ef802d060e11e403d401f82f6005e0348017042618f401e80270056002c1758055003e027c90c86630d09005e3568016801302b4004402980520022000c00107a5013e03980088027004c004404d80020612025c6870011011620c800880870e4400440418552015a002c005001100e631f8008806b2e640044033a3b20022016c0c30011009614d80088043091c004400f80023922005c0330059000600d800f00160004113828d050a05ec0128b85006d003e03481eb078a07ac0bd800b078e089c1428001001e0bb4178804f021200848978036804306cc0808021002a077403680370c460d4c18e803901a601fa005c069006a002c020802f0112018c0ef809a8017013c113828d02f6162c086805f02ae002a01bc0570486003201ac15f006a00aa007c01b001e0f1c0f5400f828a006c034804b0086089c0078285048e01142c58036808b017c0078227050a090c9338043008a44bc6ed80c70b6501160078227050a090c0b1822b0e461f94025817b08220112025c1eb003500de170803700ee0a643e791b8808b010c11381990bd2038458d8044801f020c02180571bb6003a022cfe120723f8a021c2e7250e010c018c0310039010e878800102aa38d2018c02b158e016402791a900150026004804300620d4c881403382a60002004c03314e600c41a98008808700cc5394009806629cc6ed800914f500ce1bb8056806329c4018898900860054540803303ca077404c8a7480872624013835f05aa07741a28a7b002a00cc0b486bb12be29d2018c0310c462a02018d12f006229ec10290d5001100c60ee8a71225e0054021803101322bfa021c34b110621fc00880328013002427c8b85010203ac10a4009809e005453f848100be002201ec0a5003a120402a403582ae032a008c1690d5e12fc008402f970a0092015c04f00170054005899b225e0072005c009170a0072004c4f9009200f4010800b001216dc4d08999058a2624015899f005e104c2d98737241a133489d402b89f2012404386c1027a299a004c00b09f200f40128067004201240fe82c503ba26644c484bd0ad61ef43c0840508060e641e5868300b60edc08d85830a7616cc5338009010e1d8c4d0872d059a03a4408898f131a3ad4364829900a5002e0ee803d14c61ef43c0870b00ce12bc16286bb02d6065c5288345001616dc4d0898900e2267c01783cb00560ffa017c4f900421a0c1db8d60805716d453187bb0f5212bc1f6826b0925002e01e806714c61ef43858a51068a12bc3c0848d004a13e4024840508063be41e584e100e20e6401e8067058a13e401280210092267c4c4805b14aa002a008c01102060e0a008d1690f7a1c2c0fe804d020a0042013c0270f120142013c4d30d8601a433c8649072e2d5c04a80f5078e0f041d2809d011e006c1238056802f10440ce8056801f015c89780a8801b017c208400b9d9200047608ec7199a0782000c0011cba002c0308e688017000472e80171c7e002c73189871cca00340228e60801b000472e800d005e3882005c00d1c42005c71f80011cba01ac72885950782397c1c583c71cce14dc013802d01ca002c735400d81220032005c5ef0ab6117406f87930db21dc40058514801b000472e80171c7e0f041e38e5f1cce00344c38e631cd6003c02740278002397400b8e3f0aaa01e48b5800c802f000472e83c7044e2db400b8e67044e39ac31e862f0229005e00083c71cb900060138e69002e009c73485c71cd639940138e69009213e41cc865b0056388404582db0ed21f943db84c50b3e0654016800105d638fc24782e71ca500ae0138e69029a0122013c035008639940138079005638fa021c035004e44ac10e8e60806b0e6402e4027873239ac013800100ba397402783f700963992013c075005a39740138e210086013c1f680351cc101d671f92871cb901762d88255009d0036710800d1cc9013625f91690f7a1fdc38587bb0e961f1c35883691b9229b40b48d1b0c8a26bc04986690be204b4026805d015e01d2038c63d00d2129202dc5dd00e1007602f805a80270074009407381a200da037c0850035017e00d808300ca056412282470d5a017c0a58a4d02be443c146811905d601e404b922f083201cc54a801b04b201bc0008685014201f2041c0830416015a041c05f00361d0c887815f051a0a2c28782e919b20f24175857b17b9017e00d805f245e1b1c0f1805f04160584041805f225e01940ef82b7223a029a041c05f0416489a01cc0d50071017e02f856909ee015a02fc01b00ae019415c82830036026c0af80a3010a017c35680690b1601540868315149a2a8a036c1f303de00fa034c08d00931ab4034806101561164010806d08fa17142d081650092006c053828c80db0324062806c809301842e386ad010602ac35b8048815702ac00d85cb009102ae23e80ab0e861ddc5d9809a8157006c2e58736809b0db4058804c8007000c34d40a9800602ca053c00301cd001e003810a8053001c01440a58006145a02fc00300bd028600180fc813f)) (q (ReplayFast.packedGroup 2 0x8cc11a86ad00160df41bf81cd039e1a3c348800f0012012c01080450b661cdc0038435004a013a005c0050d5a00045c281dd06a60bac006800f0072002a007c2c500290036006834b15390006002800100360dfc347837d039e376c0714001800a0d7400086ad19ad002e018800b0902044a000c0050036) (ReplayFast.packedGroup 1 0x244bc0024001800a00040018ac70076082c01f8047024248c423d80228007000435680028003017c00d80050d5a188c66b80050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27436 : (runProg 6 (evenMask 217) (s27436,get4 s27436 0) p27436).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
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
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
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
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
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
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h42 h44 h68 h86 h88 h90 h92 h100 h102 h104 h108 h120 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27436 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R (R Z7687 u92 92) u122 122),(R u1 Z3 1)⟩,⟨(R u79 Z785 79),Z5056,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1947 u40 40),Z6032,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2961 u122 122),(R Z6671 u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4254 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z990,(R (R Z5326 u22 22) u86 86),Z990,Z990⟩,⟨(R u44 Z2261 44),Z6148,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3228 u122 122),(R Z6845 u68 68),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z459,(R Z4668 u42 42),Z459,Z459⟩,⟨Z1382,(R Z5479 u102 102),Z1382,Z1382⟩,⟨(R u49 Z2509 49),Z6306,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3413,Z7042,Z3413,Z3413⟩⟩,⟨⟨Z669,Z4926,Z669,Z669⟩,⟨(R Z1655 u92 92),(R Z5848 u42 42),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2673 u36 36),Z6518,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3672,Z7251,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3988 u22 22) u86 86),Z7735,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5158 u42 42) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6060,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u127 Z3056 127),(R (R Z6719 u68 68) u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z284,(R (R (R Z4304 u22 22) u86 86) u120 120),Z284,Z284⟩,⟨(R Z1071 u86 86),(R (R Z5365 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2338,(R Z6187 u92 92),Z2338,Z2338⟩,⟨(R u127 Z3258 127),(R Z6900 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u90 Z501 90),Z4732,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1413,Z5698,Z1413,Z1413⟩,⟨(R u113 Z2530 113),Z6342,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3491,(R Z7112 u92 92),Z3491,Z3491⟩⟩,⟨⟨Z704,(R (R Z4951 u22 22) u86 86),Z704,Z704⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5870 u120 120),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2732 113),Z6548,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3726,(R Z7292 u122 122),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4064,Z7773,(R u65 Z66 65)⟩,⟨Z940,(R (R (R Z5201 u22 22) u42 42) u86 86),Z940,Z940⟩,⟨Z2133,Z6091,Z2133,Z2133⟩,⟨(R (R (R Z3123 u92 92) u108 108) u122 122),(R Z6753 u68 68),(R (R (R Z3123 u92 92) u108 108) u122 122),(R (R (R Z3123 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z335 79),Z4368,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1190 24),(R (R (R Z5394 u22 22) u86 86) u120 120),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2368,Z6220,Z2368,Z2368⟩,⟨(R u127 Z3291 127),(R Z6972 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4788 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1496,(R Z5790 u102 102),Z1496,Z1496⟩,⟨(R u49 Z2547 49),Z6442,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3575,(R Z7136 u122 122),Z3575,Z3575⟩⟩,⟨⟨Z723,Z5006,Z723,Z723⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5982 u68 68) u92 92),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6579,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3761,Z7585,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4128 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z974,(R Z5292 u42 42),Z974,Z974⟩,⟨(R u44 Z2193 44),(R Z6122 u92 92),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3194,(R (R Z6821 u68 68) u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z411 1),(R Z4604 u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1268 90),(R (R Z5413 u22 22) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2398 u102 102),Z6256,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3328,(R Z7000 u122 122),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),(R Z4874 u102 102),(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨(R u90 Z1545 90),(R Z5812 u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2621 113),(R Z6483 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3620,Z7217,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z752 79),(R Z5038 u42 42),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1918 u102 102),(R Z6008 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u24 Z2863 24),Z6615,(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3813,(R Z7650 u92 92),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3875,Z7697,(R u1 Z9 1)⟩,⟨(R u79 Z789 79),(R (R Z5075 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1989,Z6038,Z1989,Z1989⟩,⟨(R (R Z2988 u26 26) u42 42),Z6692,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4270 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1019 u68 68) u88 88),(R (R Z5348 u22 22) u86 86),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R u44 (R (R Z2266 u36 36) u42 42) 44),Z6159,(R u44 (R (R Z2266 u36 36) u42 42) 44),(R u44 (R (R Z2266 u36 36) u42 42) 44)⟩,⟨(R u63 Z3238 63),(R Z6861 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4684 u120 120),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R Z1389 u92 92),Z5495,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2514 49),Z6312,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3451,Z7057,Z3451,Z3451⟩⟩,⟨⟨Z682,(R (R Z4937 u22 22) u86 86),Z682,Z682⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5854 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2688,Z6526,Z2688,Z2688⟩,⟨Z3683,Z7257,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4016 u102 102),Z7744,(R u65 Z34 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z5166,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2083,Z6066,Z2083,Z2083⟩,⟨Z3068,(R Z6727 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4308 u22 22) u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1129,(R (R Z5369 u22 22) u86 86),Z1129,Z1129⟩,⟨Z2345,Z6195,Z2345,Z2345⟩,⟨(R u127 Z3263 127),Z6908,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z507,Z4738,Z507,Z507⟩,⟨Z1452,(R Z5723 u102 102),Z1452,Z1452⟩,⟨(R u113 Z2534 113),(R Z6404 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3498,(R (R Z7117 u92 92) u122 122),Z3498,Z3498⟩⟩,⟨⟨Z708,(R Z4959 u42 42),Z708,Z708⟩,⟨(R Z1763 u102 102),(R Z5954 u68 68),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2743 113),Z6559,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3733,(R Z7341 u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4086 u102 102),(R Z7795 u122 122),(R u65 Z70 65)⟩,⟨Z951,(R (R (R Z5205 u22 22) u86 86) u120 120),Z951,Z951⟩,⟨Z2169,Z6096,Z2169,Z2169⟩,⟨(R u127 Z3151 127),(R (R Z6763 u68 68) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4456,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1200 24),(R (R (R Z5399 u22 22) u42 42) u86 86),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2377,Z6226,Z2377,Z2377⟩,⟨(R u127 Z3297 127),(R Z6980 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z562,(R (R Z4793 u22 22) u86 86),Z562,Z562⟩,⟨Z1504,(R (R Z5798 u42 42) u102 102),Z1504,Z1504⟩,⟨(R u49 Z2551 49),(R Z6454 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3587,Z7150,Z3587,Z3587⟩⟩,⟨⟨(R u15 Z732 15),Z5011,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u108 108),(R Z5988 u68 68),(R (R u100 (R Z1868 u68 68) 100) u108 108),(R (R u100 (R Z1868 u68 68) 100) u108 108)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6588,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3765,(R Z7604 u122 122),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4164 u42 42),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z978,Z5301,Z978,Z978⟩,⟨Z2215,Z6128,Z2215,Z2215⟩,⟨Z3200,(R (R Z6827 u68 68) u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z424 1),(R Z4617 u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1322 90),(R (R Z5417 u22 22) u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6270,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3355,Z7010,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z621 15),Z4892,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5824,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),(R (R Z6490 u92 92) u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3637,(R Z7227 u92 92),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z757 79),Z5043,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1923,(R Z6017 u68 68),Z1923,Z1923⟩,⟨Z2912,Z6622,Z2912,Z2912⟩,⟨Z3828,(R Z7658 u92 92),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,Z7709,(R u1 Z18 1)⟩,⟨(R u79 Z793 79),(R (R (R Z5081 u22 22) u42 42) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2002 u40 40),Z6044,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3018,Z6703,Z3018,Z3018⟩⟩,⟨⟨Z247,(R (R (R Z4288 u22 22) u42 42) u86 86),Z247,Z247⟩,⟨Z1037,(R (R Z5352 u22 22) u86 86),Z1037,Z1037⟩,⟨Z2305,(R Z6166 u122 122),Z2305,Z2305⟩,⟨(R u127 Z3250 127),(R Z6881 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4696,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1399,Z5504,Z1399,Z1399⟩,⟨(R u49 Z2521 49),Z6318,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3460,(R Z7081 u122 122),Z3460,Z3460⟩⟩,⟨⟨Z689,(R (R (R Z4943 u22 22) u86 86) u102 102),Z689,Z689⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5858,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,Z6534,Z2700,Z2700⟩,⟨Z3697,Z7266,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4032,Z7756,(R u1 Z38 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z5179,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2108 u42 42),Z6070,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3086,(R (R Z6736 u68 68) u92 92),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z308 15),(R Z4336 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1174,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1174,Z1174⟩,⟨Z2351,Z6200,Z2351,Z2351⟩,⟨(R u63 Z3267 63),Z6915,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4748 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1470,Z5739,Z1470,Z1470⟩,⟨(R u113 Z2538 113),Z6416,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3525,Z7122,Z3525,Z3525⟩⟩,⟨⟨Z715,Z4964,Z715,Z715⟩,⟨(R Z1787 u36 36),(R Z5960 u68 68),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2753,Z6564,Z2753,Z2753⟩,⟨Z3739,(R Z7432 u92 92),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4098,Z7813,(R u1 Z92 1)⟩,⟨Z965,(R Z5240 u42 42),Z965,Z965⟩,⟨(R Z2184 u108 108),Z6102,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3162 127),(R (R Z6781 u68 68) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u24 Z359 24),Z4492,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R Z5403 u22 22) u86 86),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2384,(R Z6232 u122 122),Z2384,Z2384⟩,⟨Z3318,Z6989,Z3318,Z3318⟩⟩,⟨⟨Z579,(R (R Z4797 u22 22) u86 86),Z579,Z579⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5804 u102 102) u120 120),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2573 113),(R Z6459 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3596,Z7167,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z744 79),(R Z5027 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1875,(R Z5994 u68 68),Z1875,Z1875⟩,⟨(R u63 Z2814 63),Z6595,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3773,(R Z7635 u92 92),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4180 u120 120),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u24 Z982 24),(R (R Z5315 u22 22) u86 86),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z2236 u108 108),Z6134,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3217,(R Z6831 u68 68),Z3217,Z3217⟩⟩,⟨⟨(R u65 Z437 65),Z4636,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),Z5442,(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6282,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3373,(R Z7015 u122 122),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4905 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5837,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,Z6495,Z2645,Z2645⟩,⟨Z3644,(R Z7235 u92 92),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z761 15),Z5047,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1932,(R Z6022 u68 68),Z1932,Z1932⟩,⟨(R u49 Z2921 49),Z6660,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3842,(R Z7674 u92 92),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,Z7730,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5086 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2009 104),(R Z6055 u92 92),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3045 127),(R Z6708 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z262,(R (R Z4300 u22 22) u86 86),Z262,Z262⟩,⟨Z1064,(R (R Z5359 u22 22) u86 86),Z1064,Z1064⟩,⟨Z2326,Z6174,Z2326,Z2326⟩,⟨(R u127 Z3254 127),Z6891,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4712 u120 120),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1403,Z5607,Z1403,Z1403⟩,⟨(R u113 Z2526 113),Z6334,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3465,(R Z7107 u92 92),Z3465,Z3465⟩⟩,⟨⟨Z694,(R (R Z4947 u22 22) u86 86),Z694,Z694⟩,⟨Z1712,Z5865,Z1712,Z1712⟩,⟨(R u49 Z2717 49),Z6540,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3704,(R Z7282 u122 122),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4048,Z7764,(R u1 Z42 1)⟩,⟨(R Z913 u86 86),(R (R Z5196 u22 22) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2115,Z6079,Z2115,Z2115⟩,⟨(R (R Z3119 u92 92) u122 122),(R Z6746 u68 68),(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R u15 Z320 15),Z4352,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1180 u88 88),(R (R (R Z5388 u22 22) u86 86) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2358,Z6210,Z2358,Z2358⟩,⟨(R u63 Z3271 63),Z6960,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4768 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1490,(R Z5747 u120 120),Z1490,Z1490⟩,⟨(R u49 Z2543 49),Z6434,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3553,(R Z7127 u122 122),Z3553,Z3553⟩⟩,⟨⟨Z719,Z4996,Z719,Z719⟩,⟨(R u100 Z1798 100),(R Z5968 u68 68),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2774,Z6570,Z2774,Z2774⟩,⟨Z3756,(R Z7570 u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4112 u120 120),Z7837,(R u65 Z126 65)⟩,⟨Z970,(R Z5261 u42 42),Z970,Z970⟩,⟨(R (R Z2188 u108 108) u122 122),Z6110,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u127 Z3166 127),(R Z6812 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u104 Z394 104),Z4548,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u90 Z1262 90),(R (R Z5407 u22 22) u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2393,(R Z6246 u92 92),Z2393,Z2393⟩,⟨Z3324,Z6995,Z3324,Z3324⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4811,(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨Z1536,(R (R Z5808 u102 102) u120 120),Z1536,Z1536⟩,⟨Z2594,(R Z6478 u92 92),Z2594,Z2594⟩,⟨Z3615,(R Z7172 u122 122),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z748 79),Z5031,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1894,(R Z5999 u68 68),Z1894,Z1894⟩,⟨(R u127 Z2847 127),(R Z6600 u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3797,(R Z7643 u92 92),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4192 u22 22) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z986,(R (R (R Z5320 u22 22) u42 42) u86 86),Z986,Z986⟩,⟨Z2241,Z6139,Z2241,Z2241⟩,⟨(R Z3224 u122 122),(R Z6837 u68 68),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4652 u42 42),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1364,Z5458,Z1364,Z1364⟩,⟨Z2454,(R Z6290 u122 122),Z2454,Z2454⟩,⟨Z3380,Z7032,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z657 79),Z4917,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u24 Z1617 24),(R Z5843 u42 42),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2669,Z6503,Z2669,Z2669⟩,⟨Z3651,Z7246,Z3651,Z3651⟩⟩,⟨⟨(R u15 Z765 15),Z5052,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1942,(R (R Z6027 u68 68) u122 122),Z1942,Z1942⟩,⟨(R u113 Z2953 113),Z6667,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3848,(R Z7683 u92 92),Z3848,Z3848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,Z7688,(R u1 Z4 1)⟩,⟨(R u79 Z786 79),(R (R Z5057 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1948 u40 40),Z6034,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2966,(R Z6672 u122 122),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4255 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1000,(R (R Z5341 u22 22) u86 86),Z1000,Z1000⟩,⟨(R u44 (R (R Z2263 u36 36) u42 42) 44),Z6154,(R u44 (R (R Z2263 u36 36) u42 42) 44),(R u44 (R (R Z2263 u36 36) u42 42) 44)⟩,⟨(R Z3229 u122 122),(R Z6846 u68 68),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z460,(R Z4672 u42 42),Z460,Z460⟩,⟨Z1383,Z5486,Z1383,Z1383⟩,⟨(R u49 Z2510 49),Z6308,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3417,Z7050,Z3417,Z3417⟩⟩,⟨⟨Z671,Z4931,Z671,Z671⟩,⟨(R Z1656 u88 88),(R (R Z5850 u42 42) u120 120),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u100 Z2681 100),Z6520,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3677,Z7254,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3992,Z7739,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5159 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2065 104),Z6062,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z3057 127),(R Z6720 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4305 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1072 u86 86),(R (R (R Z5366 u22 22) u42 42) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2342,(R Z6188 u92 92),Z2342,Z2342⟩,⟨(R u127 Z3259 127),(R Z6905 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4733,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1414,Z5701,Z1414,Z1414⟩,⟨(R u113 Z2531 113),(R Z6346 u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3493,(R Z7114 u92 92),Z3493,Z3493⟩⟩,⟨⟨Z705,Z4953,Z705,Z705⟩,⟨(R Z1737 u42 42),(R Z5872 u120 120),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2733 113),Z6555,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3729,(R Z7331 u122 122),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4072,Z7774,(R u65 Z67 65)⟩,⟨Z948,(R (R Z5202 u22 22) u86 86),Z948,Z948⟩,⟨Z2134,Z6092,Z2134,Z2134⟩,⟨(R u63 Z3127 63),(R Z6754 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4428,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1191 24),(R (R Z5395 u22 22) u86 86),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R Z2369 u42 42),Z6222,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3293 127),(R Z6974 u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1497,(R Z5791 u102 102),Z1497,Z1497⟩,⟨(R u49 Z2548 49),(R Z6446 u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3578,Z7142,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z726 15),Z5008,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1847 100),(R (R Z5983 u68 68) u92 92),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6580,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3762,Z7588,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4140,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u24 Z975 24),(R Z5294 u42 42),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u44 Z2197 44),(R Z6123 u92 92),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3195,(R (R Z6823 u68 68) u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z414 1),(R Z4608 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1287,(R (R Z5414 u22 22) u86 86),Z1287,Z1287⟩,⟨(R Z2399 u102 102),Z6258,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3351,Z7001,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),(R Z4883 u42 42),(R (R (R Z617 u68 68) u92 92) u108 108),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨(R Z1550 u86 86),(R (R Z5815 u102 102) u120 120),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2622 113),(R Z6486 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3632,Z7218,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5039 u42 42) u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1919 u102 102),(R Z6014 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u24 Z2872 24),Z6616,(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3817,(R (R Z7651 u92 92) u122 122),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3878,Z7702,(R u1 Z10 1)⟩,⟨(R u79 Z790 79),(R (R Z5076 u22 22) u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1990,Z6040,Z1990,Z1990⟩,⟨(R (R Z2989 u26 26) u42 42),Z6696,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4272 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R (R Z5349 u22 22) u86 86) u120 120),(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R (R Z1021 u68 68) u88 88) u92 92)⟩,⟨(R u44 (R (R Z2268 u36 36) u42 42) 44),Z6160,(R u44 (R (R Z2268 u36 36) u42 42) 44),(R u44 (R (R Z2268 u36 36) u42 42) 44)⟩,⟨(R u63 Z3247 63),(R Z6871 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4685,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R Z1390 u92 92),(R Z5496 u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2515 49),Z6314,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3452,Z7065,Z3452,Z3452⟩⟩,⟨⟨Z683,(R (R Z4939 u22 22) u86 86),Z683,Z683⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5855,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2689 100),Z6528,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3684,Z7259,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z35,Z4020,Z7745,Z35⟩,⟨(R (R Z886 u22 22) u26 26),(R Z5174 u42 42),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R Z2104 u42 42),Z6067,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3071,(R Z6728 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4312 u22 22) u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 Z1130 24),(R (R (R Z5370 u22 22) u86 86) u120 120),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2347,Z6196,Z2347,Z2347⟩,⟨Z3264,Z6909,Z3264,Z3264⟩⟩,⟨⟨Z512,Z4740,Z512,Z512⟩,⟨Z1464,Z5730,Z1464,Z1464⟩,⟨(R u113 Z2535 113),Z6406,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3505,Z7118,Z3505,Z3505⟩⟩,⟨⟨Z710,Z4960,Z710,Z710⟩,⟨Z1765,(R Z5955 u68 68),Z1765,Z1765⟩,⟨(R u113 Z2744 113),Z6560,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3735,(R (R Z7342 u92 92) u122 122),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4088 u102 102),Z7805,(R u65 Z71 65)⟩,⟨Z952,(R (R Z5206 u22 22) u86 86),Z952,Z952⟩,⟨Z2171,(R Z6098 u122 122),Z2171,Z2171⟩,⟨(R u127 Z3152 127),(R (R Z6767 u68 68) u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4460 u120 120),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1201 24),(R (R (R (R Z5400 u22 22) u42 42) u86 86) u120 120),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2378,Z6227,Z2378,Z2378⟩,⟨(R u127 Z3300 127),Z6982,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z565,(R (R Z4794 u22 22) u86 86),Z565,Z565⟩,⟨Z1510,(R (R Z5801 u42 42) u102 102),Z1510,Z1510⟩,⟨(R u113 Z2568 113),(R Z6455 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3589,(R Z7151 u122 122),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z741 15),(R Z5023 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1871,(R Z5990 u68 68),Z1871,Z1871⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z6590,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩,⟨Z3767,(R Z7611 u122 122),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4168,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z979,Z5308,Z979,Z979⟩,⟨Z2229,Z6130,Z2229,Z2229⟩,⟨Z3201,(R (R (R Z6828 u68 68) u92 92) u122 122),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z426 1),(R Z4620 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1331 90),Z5432,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6272,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3357,Z7012,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z622 15),(R Z4898 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5825 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),(R (R Z6491 u92 92) u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3639,(R Z7228 u92 92),Z3639,Z3639⟩⟩,⟨⟨Z758,(R Z5044 u120 120),Z758,Z758⟩,⟨Z1929,(R Z6018 u68 68),Z1929,Z1929⟩,⟨(R u49 Z2914 49),Z6624,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3829,(R Z7663 u92 92),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,Z7720,(R u65 Z19 65)⟩,⟨(R u79 Z794 79),(R (R Z5082 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z2004 104),Z6050,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3025 63),Z6704,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z249,(R (R Z4292 u22 22) u86 86),Z249,Z249⟩,⟨(R Z1046 u22 22),(R (R (R Z5354 u22 22) u86 86) u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2317,(R Z6168 u122 122),Z2317,Z2317⟩,⟨(R u127 Z3251 127),(R (R Z6882 u68 68) u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z489,(R Z4700 u120 120),Z489,Z489⟩,⟨Z1400,(R Z5506 u120 120),Z1400,Z1400⟩,⟨(R u49 Z2522 49),Z6319,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3462,(R Z7095 u92 92),Z3462,Z3462⟩⟩,⟨⟨Z690,(R (R Z4944 u22 22) u86 86),Z690,Z690⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5860 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),Z6535,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3699,Z7269,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4036,Z7757,(R u1 Z39 1)⟩,⟨(R u90 Z904 90),Z5188,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2110,Z6071,Z2110,Z2110⟩,⟨(R u44 Z3087 44),(R Z6737 u68 68),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z309 15),Z4340,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1176 u88 88),(R (R (R Z5385 u22 22) u86 86) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2352,Z6202,Z2352,Z2352⟩,⟨(R u63 Z3268 63),(R Z6916 u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4749,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1471,(R Z5740 u120 120),Z1471,Z1471⟩,⟨(R u113 Z2540 113),Z6418,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3542,Z7124,Z3542,Z3542⟩⟩,⟨⟨Z716,Z4980,Z716,Z716⟩,⟨(R Z1788 u36 36),(R Z5962 u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2755,(R Z6566 u122 122),Z2755,Z2755⟩,⟨Z3741,Z7450,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4100,Z7815,(R u1 Z100 1)⟩,⟨Z966,Z5243,Z966,Z966⟩,⟨(R (R Z2185 u108 108) u122 122),Z6104,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 Z3163 127),(R (R Z6806 u68 68) u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u24 Z365 24),Z4500,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1235,(R (R Z5404 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2386,Z6234,Z2386,Z2386⟩,⟨Z3319,(R Z6991 u122 122),Z3319,Z3319⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4798 u22 22) u86 86),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u90 Z1527 90),(R Z5805 u102 102),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2574 113),(R Z6460 u92 92),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3602,(R Z7169 u122 122),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z745 79),(R Z5028 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1879,(R Z5995 u68 68),Z1879,Z1879⟩,⟨(R u63 Z2815 63),Z6596,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3793,(R Z7640 u92 92),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z194,Z4184,Z194,Z194⟩,⟨(R u24 Z983 24),(R (R Z5316 u22 22) u86 86),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z2237 u108 108),Z6135,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3218,(R Z6833 u68 68),Z3218,Z3218⟩⟩,⟨⟨(R u65 Z440 65),(R Z4640 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u90 Z1339 90) u122 122),Z5453,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6284,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3375,Z7024,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z647 79),Z4910,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5838 u42 42),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,Z6497,Z2647,Z2647⟩,⟨Z3645,(R Z7236 u92 92),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z762 15),Z5049,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1933,(R Z6023 u68 68),Z1933,Z1933⟩,⟨(R u49 Z2930 49),Z6662,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3843,(R Z7675 u92 92),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3976,(R Z7731 u122 122),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5087 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2010 104),(R Z6056 u92 92),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3049 127),(R Z6710 u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4301 u22 22) u86 86) u120 120),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1065,(R (R (R Z5360 u22 22) u86 86) u120 120),Z1065,Z1065⟩,⟨Z2328,Z6182,Z2328,Z2328⟩,⟨(R u127 Z3255 127),Z6893,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z498,Z4716,Z498,Z498⟩,⟨Z1404,(R Z5619 u102 102),Z1404,Z1404⟩,⟨(R u113 Z2527 113),Z6336,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3467,(R Z7108 u92 92),Z3467,Z3467⟩⟩,⟨⟨Z695,(R (R Z4948 u22 22) u86 86),Z695,Z695⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5867 u120 120),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u49 Z2719 49),Z6545,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3706,Z7287,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4052,Z7766,(R u1 Z43 1)⟩,⟨Z917,(R (R Z5197 u22 22) u86 86),Z917,Z917⟩,⟨Z2125,Z6080,Z2125,Z2125⟩,⟨(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R Z6747 u68 68) u122 122),(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R Z3120 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z328 79),Z4356,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1187 24),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2362,Z6211,Z2362,Z2362⟩,⟨(R u63 Z3272 63),Z6961,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4784 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1491,Z5748,Z1491,Z1491⟩,⟨(R u49 Z2544 49),Z6436,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3559,Z7129,Z3559,Z3559⟩⟩,⟨⟨Z720,Z5000,Z720,Z720⟩,⟨(R u100 Z1799 100),(R Z5970 u68 68),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2775 u22 22),Z6571,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3758,(R Z7572 u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4116,(R Z7841 u122 122),(R u65 Z127 65)⟩,⟨(R u24 Z971 24),Z5266,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2189,Z6112,Z2189,Z2189⟩,⟨Z3177,(R (R Z6818 u68 68) u92 92),Z3177,Z3177⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4592 u102 102),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u90 Z1264 90),(R (R Z5408 u22 22) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2395 u102 102),(R Z6248 u92 92),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3325,Z6997,Z3325,Z3325⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4853,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u90 Z1538 90),(R Z5809 u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2597 49),(R Z6480 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3616,(R Z7176 u92 92),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z749 79),Z5032,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1896,(R Z6000 u68 68),Z1896,Z1896⟩,⟨(R u127 Z2850 127),Z6606,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3799,(R Z7644 u92 92),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4228 u42 42),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z987 24),(R (R Z5323 u22 22) u86 86),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u44 Z2248 44),Z6140,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3225 u122 122),(R (R Z6838 u68 68) u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4656 u42 42),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,Z5460,Z1366,Z1366⟩,⟨(R Z2478 u40 40),(R Z6292 u122 122),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3399,Z7034,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z658 79),Z4919,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1629,(R Z5845 u42 42),Z1629,Z1629⟩,⟨(R Z2670 u36 36),Z6504,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3661,(R Z7247 u122 122),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z766 15),Z5053,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1943,(R (R Z6028 u68 68) u122 122),Z1943,Z1943⟩,⟨(R u113 Z2955 113),Z6668,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3849,(R (R Z7684 u92 92) u122 122),Z3849,Z3849⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,Z7691,(R u1 Z5 1)⟩,⟨(R u79 Z787 79),Z5069,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1950 u40 40),Z6035,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2986 u42 42),Z6690,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4264 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1017 u68 68) u88 88) u92 92),(R (R (R Z5343 u22 22) u86 86) u102 102),(R (R (R Z1017 u68 68) u88 88) u92 92),(R (R (R Z1017 u68 68) u88 88) u92 92)⟩,⟨(R u44 (R (R Z2264 u36 36) u42 42) 44),Z6156,(R u44 (R (R Z2264 u36 36) u42 42) 44),(R u44 (R (R Z2264 u36 36) u42 42) 44)⟩,⟨(R u63 Z3232 63),(R Z6853 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z470,Z4676,Z470,Z470⟩,⟨Z1387,(R Z5490 u42 42),Z1387,Z1387⟩,⟨(R u49 Z2511 49),Z6310,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3418,(R Z7052 u122 122),Z3418,Z3418⟩⟩,⟨⟨Z677,Z4933,Z677,Z677⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5852 u42 42),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u100 Z2683 100),Z6522,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3680,Z7255,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4000,(R Z7740 u122 122),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5161 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6063,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u127 Z3061 127),(R Z6721 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4306 u22 22) u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1074 u86 86),(R (R Z5367 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2343,Z6190,Z2343,Z2343⟩,⟨(R u127 Z3260 127),Z6906,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4735 u22 22) u86 86),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R Z1420 u26 26),Z5704,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u113 Z2532 113),(R Z6347 u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3495,(R Z7115 u92 92),Z3495,Z3495⟩⟩,⟨⟨Z706,Z4955,Z706,Z706⟩,⟨(R u100 Z1752 100),(R Z5874 u68 68),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2738 113),Z6556,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3730,(R Z7339 u92 92),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4076,Z7784,(R u65 Z68 65)⟩,⟨Z949,(R (R Z5203 u22 22) u86 86),Z949,Z949⟩,⟨Z2135,Z6094,Z2135,Z2135⟩,⟨(R u63 Z3128 63),(R Z6761 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4444 u42 42),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1192 24),(R (R (R Z5397 u22 22) u42 42) u86 86),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2374 u42 42),Z6223,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u127 Z3294 127),(R Z6978 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4791 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,(R (R Z5796 u42 42) u102 102),Z1500,Z1500⟩,⟨(R u49 Z2549 49),(R Z6448 u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3579,(R Z7144 u122 122),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z728 15),(R Z5009 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z5984 u68 68) u92 92),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6586,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,⟨Z3763,Z7591,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z158,(R Z4156 u102 102),Z158,Z158⟩,⟨(R u24 Z976 24),(R Z5296 u42 42),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u44 Z2198 44),(R Z6124 u92 92),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3196,(R (R Z6825 u68 68) u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4612 u102 102) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1319 90),(R (R (R Z5415 u22 22) u86 86) u120 120),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R Z2400 u102 102),Z6262,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3352,Z7006,Z3352,Z3352⟩⟩,⟨⟨Z618,(R Z4887 u42 42),Z618,Z618⟩,⟨Z1553,(R Z5816 u102 102),Z1553,Z1553⟩,⟨(R u113 Z2624 113),(R Z6487 u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3633,Z7221,Z3633,Z3633⟩⟩,⟨⟨(R u79 Z754 79),(R Z5040 u42 42),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1920 u102 102),(R Z6015 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u24 Z2874 24),Z6619,(R u24 Z2874 24),(R u24 Z2874 24)⟩,⟨Z3823,(R Z7656 u92 92),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R Z7704 u122 122),(R u1 Z12 1)⟩,⟨(R u79 Z791 79),(R (R Z5077 u22 22) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1998 u40 40),Z6042,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6699 u122 122),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4280 u22 22) u86 86) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u92 92),(R (R Z5350 u22 22) u86 86),(R (R (R Z1022 u68 68) u88 88) u92 92),(R (R (R Z1022 u68 68) u88 88) u92 92)⟩,⟨Z2295,Z6163,Z2295,Z2295⟩,⟨(R u127 Z3248 127),(R Z6878 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4688,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R Z1392 u92 92),Z5497,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2518 49),Z6315,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3456,(R Z7067 u122 122),Z3456,Z3456⟩⟩,⟨⟨Z685,(R (R Z4940 u22 22) u86 86),Z685,Z685⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5856,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2693 100),(R Z6530 u122 122),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3686,Z7262,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4024 u42 42),Z7746,(R u1 Z36 1)⟩,⟨(R Z887 u22 22),(R Z5177 u42 42),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2105 u42 42),Z6068,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u44 Z3083 44),(R Z6729 u68 68),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4320,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1155,(R (R Z5371 u22 22) u86 86),Z1155,Z1155⟩,⟨Z2348,Z6198,Z2348,Z2348⟩,⟨(R u63 Z3265 63),Z6911,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4742 u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1466,(R Z5734 u42 42),Z1466,Z1466⟩,⟨(R u113 Z2536 113),Z6410,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3517,Z7119,Z3517,Z3517⟩⟩,⟨⟨Z712,Z4962,Z712,Z712⟩,⟨Z1783,(R Z5958 u68 68),Z1783,Z1783⟩,⟨(R u113 Z2745 113),Z6562,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3737,Z7359,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z88,Z4092,Z7806,Z88⟩,⟨Z960,(R (R Z5207 u22 22) u86 86),Z960,Z960⟩,⟨Z2180,(R Z6099 u122 122),Z2180,Z2180⟩,⟨(R u127 Z3153 127),(R Z6768 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z353,Z4464,Z353,Z353⟩,⟨(R u24 Z1202 24),(R (R (R Z5401 u22 22) u42 42) u86 86),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2380,(R Z6230 u122 122),Z2380,Z2380⟩,⟨(R Z3316 u120 120),Z6983,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4795 u22 22) u86 86),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1516,(R Z5802 u102 102),Z1516,Z1516⟩,⟨(R u113 Z2570 113),(R Z6456 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3591,Z7160,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z742 79),(R Z5024 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1873,(R Z5991 u68 68),Z1873,Z1873⟩,⟨Z2806,Z6591,Z2806,Z2806⟩,⟨Z3769,Z7630,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4172,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z980,Z5309,Z980,Z980⟩,⟨Z2230,Z6131,Z2230,Z2230⟩,⟨Z3211,(R Z6829 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z429,(R Z4624 u42 42),Z429,Z429⟩,⟨(R (R (R u90 Z1336 90) u92 92) u122 122),(R Z5434 u102 102),(R (R (R u90 Z1336 90) u92 92) u122 122),(R (R (R u90 Z1336 90) u92 92) u122 122)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6278,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3359,Z7013,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z634 15),Z4899,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5826,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),(R (R Z6492 u92 92) u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3641,(R Z7229 u92 92),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z759 15),Z5045,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1930,(R Z6019 u68 68),Z1930,Z1930⟩,⟨(R u49 Z2917 49),(R Z6627 u122 122),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3830,(R Z7664 u92 92),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R Z7722 u122 122),(R u65 Z20 65)⟩,⟨Z810,(R (R Z5084 u22 22) u86 86),Z810,Z810⟩,⟨(R u104 Z2006 104),Z6051,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3036 63),(R Z6706 u122 122),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z251,(R (R Z4296 u22 22) u86 86),Z251,Z251⟩,⟨(R Z1048 u22 22),(R (R (R Z5356 u22 22) u42 42) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2318,Z6170,Z2318,Z2318⟩,⟨(R u127 Z3252 127),(R Z6889 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4704,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1401,Z5596,Z1401,Z1401⟩,⟨(R u49 Z2524 49),Z6320,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3463,Z7104,Z3463,Z3463⟩⟩,⟨⟨Z691,(R (R (R Z4945 u22 22) u42 42) u86 86),Z691,Z691⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5862,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),Z6536,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3701,Z7270,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4040 u120 120),(R Z7758 u122 122),(R u1 Z40 1)⟩,⟨(R u90 Z905 90),(R (R Z5193 u22 22) u86 86),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2112,Z6072,Z2112,Z2112⟩,⟨(R u44 Z3091 44),(R Z6738 u68 68),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4344 u42 42),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1177 u88 88),(R (R (R Z5386 u22 22) u86 86) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2356,Z6203,Z2356,Z2356⟩,⟨(R u63 Z3269 63),Z6944,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4750,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1478,Z5741,Z1478,Z1478⟩,⟨Z2541,Z6419,Z2541,Z2541⟩,⟨Z3547,Z7125,Z3547,Z3547⟩⟩,⟨⟨Z717,(R Z4982 u102 102),Z717,Z717⟩,⟨(R Z1789 u36 36),(R Z5964 u68 68),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2765,(R Z6567 u122 122),Z2765,Z2765⟩,⟨Z3745,(R Z7568 u92 92),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4104,(R Z7816 u122 122),(R u1 Z101 1)⟩,⟨Z967,Z5245,Z967,Z967⟩,⟨(R (R Z2186 u108 108) u122 122),Z6106,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 Z3164 127),(R Z6807 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4508,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1259 u26 26),(R (R (R Z5405 u22 22) u86 86) u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2387,Z6242,Z2387,Z2387⟩,⟨Z3320,Z6992,Z3320,Z3320⟩⟩,⟨⟨(R u44 Z581 44),Z4807,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u90 Z1532 90),(R Z5806 u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2577 113),(R Z6470 u92 92),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3613,Z7170,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z746 79),(R Z5029 u42 42),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1892,(R Z5996 u68 68),Z1892,Z1892⟩,⟨(R u63 Z2824 63),(R Z6598 u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3794,(R Z7641 u92 92),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4188,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z984,(R (R (R Z5318 u22 22) u86 86) u102 102),Z984,Z984⟩,⟨(R Z2238 u108 108),Z6136,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3219,(R Z6835 u68 68),Z3219,Z3219⟩⟩,⟨⟨(R u65 Z441 65),Z4644,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),Z5456,(R (R (R u90 Z1340 90) u92 92) u122 122),(R (R (R u90 Z1340 90) u92 92) u122 122)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6286,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3376,Z7025,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z648 79),(R Z4912 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5839 u42 42),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2665,Z6498,Z2665,Z2665⟩,⟨Z3647,(R (R Z7237 u92 92) u122 122),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z763 15),Z5050,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1934,(R Z6024 u68 68),Z1934,Z1934⟩,⟨(R u49 Z2932 49),Z6663,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3845,(R Z7676 u92 92),Z3845,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3980,(R Z7732 u122 122),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5137,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,Z6058,Z2029,Z2029⟩,⟨(R u127 Z3050 127),(R Z6711 u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z272 u22 22),(R (R (R Z4302 u22 22) u86 86) u120 120),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1069,(R (R Z5361 u22 22) u86 86),Z1069,Z1069⟩,⟨Z2329,Z6184,Z2329,Z2329⟩,⟨(R u127 Z3256 127),Z6898,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4720,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1411,Z5661,Z1411,Z1411⟩,⟨(R u113 Z2528 113),Z6339,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3488,(R Z7109 u92 92),Z3488,Z3488⟩⟩,⟨⟨Z697,(R (R (R Z4949 u22 22) u86 86) u120 120),Z697,Z697⟩,⟨(R (R Z1734 u36 36) u42 42),Z5868,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2727 113),Z6546,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3724,Z7290,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4058 u22 22) u86 86),(R Z7767 u122 122),(R u1 Z44 1)⟩,⟨Z922,(R (R (R Z5199 u22 22) u86 86) u102 102),Z922,Z922⟩,⟨Z2130,Z6088,Z2130,Z2130⟩,⟨(R (R (R Z3121 u92 92) u108 108) u122 122),(R Z6748 u68 68),(R (R (R Z3121 u92 92) u108 108) u122 122),(R (R (R Z3121 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4360 u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1188 24),(R (R Z5392 u22 22) u86 86),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2363,Z6212,Z2363,Z2363⟩,⟨(R u63 Z3273 63),(R Z6970 u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4786 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1494,(R Z5750 u120 120),Z1494,Z1494⟩,⟨(R u49 Z2545 49),Z6438,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3560,Z7134,Z3560,Z3560⟩⟩,⟨⟨Z721,(R Z5003 u102 102),Z721,Z721⟩,⟨(R u100 Z1800 100),(R Z5978 u68 68),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2776 u22 22),Z6572,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3759,(R Z7575 u92 92),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4120,(R Z7850 u122 122),(R u65 Z128 65)⟩,⟨Z972,(R Z5281 u102 102),Z972,Z972⟩,⟨(R u44 Z2191 44),Z6118,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3182,(R (R Z6819 u68 68) u92 92),Z3182,Z3182⟩⟩,⟨⟨Z406,(R (R Z4596 u42 42) u102 102),Z406,Z406⟩,⟨(R u90 Z1265 90),(R (R (R Z5409 u22 22) u86 86) u120 120),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2396 u102 102),Z6250,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3326,Z6998,Z3326,Z3326⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4855,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u90 Z1539 90),(R Z5810 u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2598 49),(R Z6481 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3618,Z7185,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z750 79),Z5034,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1897,(R Z6006 u68 68),Z1897,Z1897⟩,⟨(R u127 Z2852 127),Z6607,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3800,(R Z7648 u92 92),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4232,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z988 24),(R (R (R Z5324 u22 22) u86 86) u120 120),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u44 Z2249 44),Z6146,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3226 u122 122),(R Z6840 u68 68),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4660 u42 42),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1367,Z5462,Z1367,Z1367⟩,⟨(R u104 Z2494 104),Z6298,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3403,(R Z7036 u122 122),Z3403,Z3403⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4921 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5846 u42 42),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R Z2671 u36 36),Z6510,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3665,Z7248,Z3665,Z3665⟩⟩,⟨⟨(R u15 Z767 15),(R Z5054 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1944,Z6030,Z1944,Z1944⟩,⟨(R u113 Z2956 113),(R Z6669 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3854,(R Z7685 u92 92),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,Z7694,(R u1 Z8 1)⟩,⟨(R u79 Z788 79),(R (R Z5073 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1977,Z6036,Z1977,Z1977⟩,⟨(R Z2987 u26 26),Z6691,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4268 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R Z5346 u22 22) u86 86),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u44 (R Z2265 u42 42) 44),Z6158,(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨(R u63 Z3237 63),(R Z6860 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4680,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1388 u92 92),(R Z5492 u42 42),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2512 49),Z6311,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3420,(R Z7056 u92 92),Z3420,Z3420⟩⟩,⟨⟨Z679,Z4935,Z679,Z679⟩,⟨Z1659,Z5853,Z1659,Z1659⟩,⟨(R u100 Z2687 100),Z6524,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3682,(R Z7256 u122 122),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4008,Z7742,(R u65 Z32 65)⟩,⟨Z864,(R Z5163 u102 102),Z864,Z864⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),Z6064,(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨(R u127 Z3063 127),(R Z6723 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4307 u22 22) u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1075,(R (R Z5368 u22 22) u86 86),Z1075,Z1075⟩,⟨Z2344,Z6194,Z2344,Z2344⟩,⟨(R u127 Z3261 127),Z6907,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u90 Z505 90),Z4736,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1447,(R Z5719 u102 102),Z1447,Z1447⟩,⟨(R u113 Z2533 113),(R Z6402 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3496,(R Z7116 u92 92),Z3496,Z3496⟩⟩,⟨⟨Z707,(R Z4957 u102 102),Z707,Z707⟩,⟨(R u100 Z1753 100),Z5886,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2739 113),Z6557,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3732,(R Z7340 u92 92),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4080,Z7791,(R u65 Z69 65)⟩,⟨Z950,(R (R Z5204 u22 22) u86 86),Z950,Z950⟩,⟨Z2167,Z6095,Z2167,Z2167⟩,⟨(R u63 Z3140 63),(R Z6762 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4448,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1199 24),(R (R (R Z5398 u22 22) u42 42) u86 86),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2375,Z6224,Z2375,Z2375⟩,⟨(R u127 Z3296 127),(R Z6979 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4792 u22 22) u42 42) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1503,(R (R Z5797 u42 42) u102 102),Z1503,Z1503⟩,⟨(R u49 Z2550 49),(R Z6450 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3582,Z7149,Z3582,Z3582⟩⟩,⟨⟨(R u15 Z731 15),Z5010,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5986 u68 68),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6587,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩,⟨Z3764,(R Z7596 u122 122),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z162,Z4160,Z162,Z162⟩,⟨(R u24 Z977 24),Z5299,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u44 Z2199 44),Z6126,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3197,(R (R Z6826 u68 68) u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z421 1),(R Z4616 u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u90 Z1320 90),(R (R (R Z5416 u22 22) u86 86) u120 120),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2401,Z6264,Z2401,Z2401⟩,⟨Z3353,Z7007,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z620 15),(R Z4891 u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5819 u42 42),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),(R Z6488 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3635,(R Z7226 u122 122),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z755 79),Z5042,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1922 u102 102),(R Z6016 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2880 u40 40),Z6620,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3826,(R Z7657 u92 92),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,Z7706,(R u1 Z15 1)⟩,⟨(R u79 Z792 79),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2001 u40 40),Z6043,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6700 u122 122),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z244,(R (R Z4284 u22 22) u86 86),Z244,Z244⟩,⟨Z1023,(R (R Z5351 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2300,Z6164,Z2300,Z2300⟩,⟨(R u127 Z3249 127),(R Z6879 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4692,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1393,(R Z5503 u120 120),Z1393,Z1393⟩,⟨(R u49 Z2520 49),Z6316,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3458,(R Z7070 u92 92),Z3458,Z3458⟩⟩,⟨⟨Z688,(R (R Z4941 u22 22) u86 86),Z688,Z688⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5857 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2695 u120 120),(R Z6532 u122 122),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3688,(R Z7264 u122 122),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4028,(R Z7747 u122 122),(R u1 Z37 1)⟩,⟨(R Z888 u26 26),Z5178,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2107 u42 42),Z6069,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u44 Z3085 44),(R Z6731 u68 68),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z305 15),Z4328,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1168,(R (R Z5372 u22 22) u86 86),Z1168,Z1168⟩,⟨Z2350,Z6199,Z2350,Z2350⟩,⟨(R u63 Z3266 63),Z6914,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4745,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1468,(R Z5736 u42 42),Z1468,Z1468⟩,⟨(R u113 Z2537 113),Z6414,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3524,Z7120,Z3524,Z3524⟩⟩,⟨⟨Z714,(R Z4963 u120 120),Z714,Z714⟩,⟨(R Z1786 u36 36),(R Z5959 u68 68),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2750,Z6563,Z2750,Z2750⟩,⟨Z3738,(R Z7431 u92 92),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4096 u42 42),Z7812,(R u1 Z91 1)⟩,⟨Z964,Z5236,Z964,Z964⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6100 u122 122),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u127 Z3154 127),(R Z6776 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4488 u42 42),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R (R (R Z5402 u22 22) u42 42) u86 86),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2381,(R Z6231 u122 122),Z2381,Z2381⟩,⟨Z3317,Z6986,Z3317,Z3317⟩⟩,⟨⟨(R u44 Z578 44),(R (R (R Z4796 u22 22) u86 86) u120 120),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5803 u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2571 113),(R Z6458 u92 92),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3595,(R Z7162 u122 122),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z743 79),(R Z5025 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1874,(R Z5992 u68 68),Z1874,Z1874⟩,⟨(R u63 Z2811 63),Z6592,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3771,(R Z7633 u92 92),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4176,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u24 Z981 24),(R (R Z5314 u22 22) u86 86),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2231,Z6132,Z2231,Z2231⟩,⟨Z3212,(R Z6830 u68 68),Z3212,Z3212⟩⟩,⟨⟨(R u65 Z434 65),Z4628,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),Z5439,(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R (R u90 Z1337 90) u92 92) u122 122)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6280,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3372,Z7014,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z645 79),(R Z4901 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5830,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2636 113),Z6494,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3642,(R Z7230 u92 92),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z760 15),Z5046,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1931,(R Z6020 u68 68),Z1931,Z1931⟩,⟨(R u49 Z2920 49),(R Z6628 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3831,(R Z7665 u92 92),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,Z7727,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5085 u22 22) u86 86) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2007 104),Z6052,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3037 63),(R Z6707 u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z256,(R (R Z4298 u22 22) u86 86),Z256,Z256⟩,⟨Z1063,(R (R Z5358 u22 22) u86 86),Z1063,Z1063⟩,⟨Z2319,Z6172,Z2319,Z2319⟩,⟨(R u127 Z3253 127),Z6890,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4708,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1402,Z5606,Z1402,Z1402⟩,⟨(R u113 Z2525 113),Z6326,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3464,(R Z7106 u122 122),Z3464,Z3464⟩⟩,⟨⟨Z693,(R (R Z4946 u22 22) u86 86),Z693,Z693⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5864,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2712 49),Z6539,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3703,Z7280,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4044,Z7763,(R u1 Z41 1)⟩,⟨(R u90 Z910 90),(R (R Z5195 u22 22) u86 86),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2113,Z6078,Z2113,Z2113⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6745 u68 68),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z318 15),Z4348,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1179 u88 88),(R (R (R (R Z5387 u22 22) u86 86) u102 102) u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2357,Z6204,Z2357,Z2357⟩,⟨(R u63 Z3270 63),(R Z6959 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4752 u22 22) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1481,Z5745,Z1481,Z1481⟩,⟨(R u49 Z2542 49),Z6426,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3551,Z7126,Z3551,Z3551⟩⟩,⟨⟨Z718,Z4989,Z718,Z718⟩,⟨(R u100 Z1796 100),(R Z5966 u68 68),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2767,(R Z6568 u122 122),Z2767,Z2767⟩,⟨Z3746,(R Z7569 u92 92),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4108,(R Z7817 u122 122),(R u1 Z104 1)⟩,⟨Z969,Z5254,Z969,Z969⟩,⟨(R Z2187 u122 122),Z6108,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 Z3165 127),(R Z6809 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4544 u120 120),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1260 u26 26),(R (R Z5406 u22 22) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2390,Z6244,Z2390,Z2390⟩,⟨Z3323,Z6993,Z3323,Z3323⟩⟩,⟨⟨(R u44 Z585 44),Z4809,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u90 Z1533 90),(R Z5807 u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2593 u122 122),(R Z6472 u92 92),(R Z2593 u122 122),(R Z2593 u122 122)⟩,⟨Z3614,(R Z7171 u122 122),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z747 79),Z5030,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1893,(R Z5998 u68 68),Z1893,Z1893⟩,⟨(R u63 Z2826 63),(R Z6599 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3795,(R (R Z7642 u92 92) u122 122),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4190 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z985,(R (R Z5319 u22 22) u86 86),Z985,Z985⟩,⟨(R Z2240 u108 108),Z6138,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3223,(R Z6836 u68 68),Z3223,Z3223⟩⟩,⟨⟨(R u65 Z446 65),Z4648,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,(R Z5457 u42 42),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6288,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3378,Z7031,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z656 79),Z4916,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1606,(R Z5841 u42 42),Z1606,Z1606⟩,⟨(R Z2668 u36 36),Z6500,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3649,Z7245,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z764 15),(R Z5051 u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1941,(R (R Z6026 u68 68) u122 122),Z1941,Z1941⟩,⟨(R u113 Z2952 113),Z6664,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3847,(R Z7682 u92 92),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3986 u22 22) u86 86),Z7733,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5144,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6059,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u127 Z3051 127),(R Z6712 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z275,(R (R (R Z4303 u22 22) u86 86) u120 120),Z275,Z275⟩,⟨(R Z1070 u86 86),(R (R (R Z5364 u22 22) u86 86) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2330,(R Z6186 u92 92),Z2330,Z2330⟩,⟨(R u127 Z3257 127),Z6899,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z500,(R Z4724 u120 120),Z500,Z500⟩,⟨Z1412,(R Z5679 u102 102),Z1412,Z1412⟩,⟨(R u113 Z2529 113),Z6340,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3489,(R Z7110 u92 92),Z3489,Z3489⟩⟩,⟨⟨Z702,(R (R Z4950 u22 22) u86 86),Z702,Z702⟩,⟨(R Z1735 u36 36),(R Z5869 u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2731 113),Z6547,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3725,(R Z7291 u122 122),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4060 u22 22) u86 86),(R Z7768 u122 122),(R u1 Z45 1)⟩,⟨Z937,(R (R Z5200 u22 22) u86 86),Z937,Z937⟩,⟨Z2131,Z6090,Z2131,Z2131⟩,⟨(R (R Z3122 u92 92) u108 108),(R (R Z6752 u68 68) u92 92),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u79 Z334 79),Z4364,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1189 24),(R (R Z5393 u22 22) u86 86),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2364,Z6218,Z2364,Z2364⟩,⟨(R u63 Z3274 63),(R Z6971 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4787 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1495,(R (R Z5789 u42 42) u102 102),Z1495,Z1495⟩,⟨(R u49 Z2546 49),Z6440,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3572,Z7135,Z3572,Z3572⟩⟩,⟨⟨Z722,(R Z5005 u42 42),Z722,Z722⟩,⟨Z1817,(R Z5980 u68 68),Z1817,Z1817⟩,⟨(R Z2778 u22 22),Z6578,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3760,(R (R Z7577 u92 92) u122 122),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4126 u22 22) u86 86),(R Z7852 u122 122),(R u65 Z129 65)⟩,⟨Z973,Z5288,Z973,Z973⟩,⟨(R u44 Z2192 44),Z6120,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3184,(R (R Z6820 u68 68) u92 92),Z3184,Z3184⟩⟩,⟨⟨(R u1 Z408 1),(R Z4600 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1267 90),(R (R (R Z5412 u22 22) u86 86) u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2397,Z6254,Z2397,Z2397⟩,⟨Z3327,Z6999,Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),Z4857,(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨Z1542,(R (R Z5811 u102 102) u120 120),Z1542,Z1542⟩,⟨(R u49 Z2610 49),(R Z6482 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3619,(R Z7215 u92 92),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z751 79),(R Z5036 u42 42),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1917,(R Z6007 u68 68),Z1917,Z1917⟩,⟨(R Z2855 u120 120),Z6608,(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3810,(R Z7649 u92 92),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4253 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z989 24),(R (R Z5325 u22 22) u86 86),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u44 Z2252 44),Z6147,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3227,(R Z6844 u68 68),Z3227,Z3227⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4664 u42 42) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1381,(R Z5477 u102 102),Z1381,Z1381⟩,⟨(R Z2503 u108 108),(R Z6302 u92 92),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3412,(R Z7041 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z660 79),Z4924,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5847 u42 42) u120 120),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R Z2672 u36 36),Z6512,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3670,Z7249,Z3670,Z3670⟩⟩,⟨⟨(R u15 Z768 15),(R Z5055 u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1946 u40 40),Z6031,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2958 113),(R Z6670 u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3861,(R (R Z7686 u92 92) u122 122),Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27436 ok27436)
