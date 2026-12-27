import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s14859 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 134148203511828) (lf 90117) (lf 90117)) (lf 15503909063) (lf 16846332147) (lf 774704901438930972)) (node (node (lf 774704907278172292) (lf 801731996492808228) (lf 774704907278172292) (lf 774704907278172292)) (lf 64327672045589) (lf 8658067577) (lf 11543167020)) (node (node (lf 319523) (lf 1098969576328527910) (lf 319523) (lf 319523)) (lf 15101296848) (lf 3227987) (lf 990868890009567240)) (node (node (lf 62125695688721) (lf 9002920932959310135346) (lf 62125695688721) (lf 62125695688721)) (lf 16108036324) (lf 1597494) (lf 990906273405468680))) (node (node (node (lf 872488965) (lf 108856349163540) (lf 872488965) (lf 872488965)) (lf 12175328519691862294538) (lf 1135041812513980628) (lf 138548935098396)) (node (node (lf 44533509398537) (lf 97859890708516) (lf 44533509398537) (lf 44533509398537)) (lf 1843413) (lf 3326217) (lf 116559910174766)) (node (node (lf 57727112241189) (lf 936842186350526506) (lf 57727112241189) (lf 57727112241189)) (lf 1990851) (lf 3228003) (lf 91262015537160)) (node (node (lf 7852154901) (lf 8707854102468317904964) (lf 7852154901) (lf 7852154901)) (lf 68727060930605) (lf 774698303698042896) (lf 909804095509004300))) (node (node (node (lf 13356032135) (lf 945863679390810132) (lf 13356032135) (lf 13356032135)) (lf 62128917192777) (lf 1693419988264583272) (lf 1135002771930857512)) (node (node (lf 1269787) (lf 1098976173398310948) (lf 1269787) (lf 1269787)) (lf 1126020317460381850) (lf 3522857) (lf 14362001480)) (node (node (lf 1417261) (lf 9003074050948594499626) (lf 1417261) (lf 1417261)) (lf 16443613413) (lf 3408249) (lf 1062940778772611080)) (node (node (lf 1126002723126591642) (lf 9003056054142271029322) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1135039063399366828) (lf 774698308798349328) (lf 1098955282677268492))) (node (node (node (lf 11476885643) (lf 945870276460675092) (lf 11476885643) (lf 11476885643)) (lf 102158438020455122562727954) (lf 14020102025498824900700) (lf 15033172008)) (node (node (lf 10478164982626875818004) (lf 990906273405468708) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 121510733455517) (lf 3350935) (lf 14228062292)) (node (node (lf 1433647) (lf 945870276460675120) (lf 1433647) (lf 1433647)) (lf 1908841) (lf 981891930814890000) (lf 134148203610120)) (node (lf 680003) (lf 62129454063665) (lf 131951059927056) (lf 9002947933666353479692)))) (node (node (node (node (lf 77978150488493595035746308) (lf 945847186716147732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 40136939708425) (lf 16577880243) (lf 774704905868115996)) (node (node (lf 9731956875) (lf 1044926379994693668) (lf 9731956875) (lf 9731956875)) (lf 14832804037) (lf 8658034785) (lf 1080958476085690412)) (node (node (lf 1466531) (lf 9002893904764476096550) (lf 1466531) (lf 1466531)) (lf 106994141370981130044981282) (lf 3490139) (lf 93461307097096)) (node (node (lf 62125695639569) (lf 9003001997752602951730) (lf 62125695639569) (lf 62125695639569)) (lf 7315742763) (lf 123158389325896) (lf 1044950569250865160))) (node (node (node (lf 1409392645) (lf 120952453464084) (lf 1409392645) (lf 1409392645)) (lf 14027415695) (lf 138554908639444) (lf 11543085096)) (node (node (lf 114358941237388) (lf 114354578391076) (lf 114358941237388) (lf 114358941237388)) (lf 104576584825608357357961242) (lf 3326221) (lf 9298239972726016966702)) (node (node (lf 26940786647049) (lf 9002812842170206535722) (lf 26940786647049) (lf 26940786647049)) (lf 7852597349) (lf 3309929) (lf 107756703219720)) (node (node (lf 11437512784544503480342) (lf 9003074065242245660740) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 13429788193594314407980) (lf 954842291477217296) (lf 1062926485121302540))) (node (node (node (lf 79791760605864921497911300) (lf 909835981346619412) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1513271052884049936) (lf 8389615675) (lf 123151745204264)) (node (node (lf 10537361555) (lf 1044942872669356068) (lf 10537361555) (lf 10537361555)) (lf 53332555816989) (lf 3326251) (lf 983112)) (node (node (lf 24741897609229) (lf 1098976173398310960) (lf 24741897609229) (lf 24741897609229)) (lf 7047274567) (lf 3187075) (lf 891806189405683720)) (node (node (lf 12550774941) (lf 8560280156475442823248) (lf 12550774941) (lf 12550774941)) (lf 16175194343) (lf 783705508053106704) (lf 8707628891700623392780))) (node (node (node (lf 24740957921293) (lf 990907372917112852) (lf 24740957921293) (lf 24740957921293)) (lf 8929206034056162730178) (lf 16980549869) (lf 1008922871206674472)) (node (node (lf 14832345229) (lf 990907372917112868) (lf 14832345229) (lf 14832345229)) (lf 1135030266232520860) (lf 3227973) (lf 131956428636256)) (node (node (lf 131403384971431) (lf 1098992666072973360) (lf 131403384971431) (lf 131403384971431)) (lf 66528037642313) (lf 13087506460) (lf 936856480001851400)) (node (lf 1728707) (lf 132507192107241) (lf 9298113855443775946768) (lf 9003074034455920082956)))) (node (node (node (node (lf 1335429) (lf 1098969576328445972) (lf 1335429) (lf 1335429)) (lf 57729796874309) (lf 2007157) (lf 10469572636)) (node (node (lf 11745222795) (lf 801734195516096548) (lf 11745222795) (lf 11745222795)) (lf 12618104422856248573974) (lf 3219847) (lf 119858310889516)) (node (node (lf 30239724216359) (lf 8560280133385698639910) (lf 30239724216359) (lf 30239724216359)) (lf 1876163) (lf 3318163) (lf 108856348934152)) (node (node (lf 11216124826914660876304) (lf 8560181070686570725444) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 15906726091) (lf 14630469667) (lf 1062977062656868360))) (node (node (node (lf 4630683653) (lf 882803388063301652) (lf 4630683653) (lf 4630683653)) (lf 16040681671) (lf 7986667575) (lf 94566053412904)) (node (node (lf 5570224147) (lf 129749620228132) (lf 5570224147) (lf 5570224147)) (lf 121510733373595) (lf 3359007) (lf 16107044918)) (node (node (lf 10920940892388331929608) (lf 7453376411968333201450) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 7315693637) (lf 3342701) (lf 120952453365768)) (node (node (lf 12550824107) (lf 8560226107782356140102) (lf 12550824107) (lf 12550824107)) (lf 132507057873069) (lf 774698304369164304) (lf 801717702841630732))) (node (node (node (lf 2885787659) (lf 1062958370958917652) (lf 2885787659) (lf 2885787659)) (lf 132506252353681) (lf 16846315739) (lf 589864)) (node (node (lf 14698111123) (lf 1062958370958917668) (lf 14698111123) (lf 14698111123)) (lf 68725718556701) (lf 3375413) (lf 1135023662652096584)) (node (node (lf 59926672416805) (lf 1044942872669356080) (lf 59926672416805) (lf 59926672416805)) (lf 16577798375) (lf 3539325) (lf 1098971775351734280)) (node (node (lf 2072733) (lf 8560280157574954451026) (lf 2072733) (lf 2072733)) (lf 16040943791) (lf 102264245534736) (lf 1044912086343614476))) (node (node (node (lf 9887652997286160605194) (lf 1044956066809085972) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 51132995625029) (lf 1056891) (lf 131949449314344)) (node (node (lf 221199) (lf 1044956066809085988) (lf 221199) (lf 221199)) (lf 778327) (lf 3342663) (lf 138554572243056)) (node (node (lf 130853629149350) (lf 1044956066809086000) (lf 130853629149350) (lf 130853629149350)) (lf 108807751488355205487820840) (lf 1335336) (lf 1098986069003108360)) (node (lf 125908377182341) (lf 132507124990184) (lf 783712100156768284) (lf 107756703219732)))) (node (node (node (node (lf 1204363) (lf 1062942977795899412) (lf 1204363) (lf 1204363)) (lf 1663051) (lf 8389566549) (lf 119857237147676)) (node (node (lf 26939175837705) (lf 990885382684229668) (lf 26939175837705) (lf 26939175837705)) (lf 135254360342726) (lf 3318163) (lf 1080958476622889004)) (node (node (lf 1035923583015338118) (lf 801734195516145706) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1892547) (lf 3473761) (lf 120952453234696)) (node (node (lf 133052920774802) (lf 9002947964452679057476) (lf 133052920774802) (lf 133052920774802)) (lf 16846250187) (lf 1597560) (lf 765688905285664780))) (node (node (node (lf 4764803079) (lf 1044932977064558612) (lf 4764803079) (lf 4764803079)) (lf 130855844003982) (lf 70926621122665) (lf 11677319208)) (node (node (lf 14161436819) (lf 909824986230177828) (lf 14161436819) (lf 14161436819)) (lf 1126020867820241098) (lf 3309861) (lf 116560715481146)) (node (node (lf 8633913991695816810658) (lf 8560199070791429079082) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 6778560549) (lf 3482023) (lf 91262686642184)) (node (node (lf 16845856939) (lf 9003074066341757288518) (lf 16845856939) (lf 16845856939)) (lf 1135039063399416036) (lf 7822194185559232315408) (lf 945832893064970252))) (node (node (node (lf 10403029131) (lf 990902974870536212) (lf 10403029131) (lf 10403029131)) (lf 63228026183699) (lf 2072701) (lf 8053653544)) (node (node (lf 8043618171440365453450) (lf 1044946171204288548) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 12839492374438441811996) (lf 3359035) (lf 138546787582024)) (node (node (lf 15906218155) (lf 1044943972181000240) (lf 15906218155) (lf 15906218155)) (lf 16040911015) (lf 3506559) (lf 114354578391048)) (node (node (lf 516143) (lf 9003056064037875679324) (lf 516143) (lf 516143)) (lf 1974385) (lf 79172890853392) (lf 8707754992490189996044))) (node (node (node (lf 6346382602072256233604) (lf 1099005860212703252) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 46734814781461) (lf 2056439) (lf 783720897994670124)) (node (node (lf 2214830097) (lf 1099008059235991588) (lf 2214830097) (lf 2214830097)) (lf 12987084341976450695200) (lf 3293515) (lf 76967156219912)) (node (node (lf 26941189365777) (lf 1099005860212703280) (lf 26941189365777) (lf 26941189365777)) (lf 131957033582820) (lf 1008913530458210348) (lf 1062958370958917640)) (node (lf 1630279) (lf 1990771) (lf 10469310492) (lf 115454224138260))))) (node (node (node (node (node (lf 90119) (lf 91262686642196) (lf 90119) (lf 90119)) (lf 1035945575395639430) (lf 16443662547) (lf 774704902646890524)) (node (node (lf 774704907479523460) (lf 909818389160312868) (lf 774704907479523460) (lf 774704907479523460)) (lf 64327135043605) (lf 8658067569) (lf 1080958476085542956)) (node (node (lf 352291) (lf 8560090982201348735014) (lf 352291) (lf 352291)) (lf 876645) (lf 3277139) (lf 1062926485121237000)) (node (node (lf 26941055115281) (lf 9002947954557074407474) (lf 26941055115281) (lf 26941055115281)) (lf 1925227) (lf 13087752250) (lf 1044949469739221000))) (node (node (node (lf 1409359877) (lf 111055640854548) (lf 1409359877) (lf 1409359877)) (lf 1053962173196812426) (lf 138554908754148) (lf 783720896249823272)) (node (node (lf 82209907429036952849072140) (lf 107756703318052) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 15034138836) (lf 3178765) (lf 123156980039726)) (node (node (lf 26940786663433) (lf 990885382684278826) (lf 26940786663433) (lf 26940786663433)) (lf 8929278100447367282850) (lf 3309923) (lf 93461307228168)) (node (node (lf 7852040213) (lf 9003002007648207601732) (lf 7852040213) (lf 7852040213)) (lf 13429788193594314408036) (lf 783705503087001616) (lf 936825693675880460))) (node (node (node (lf 40133315338247) (lf 990899676335603732) (lf 40133315338247) (lf 40133315338247)) (lf 53331750363153) (lf 1693423836756623464) (lf 4832280616)) (node (node (lf 3959660571) (lf 891820483057057828) (lf 3959660571) (lf 3959660571)) (lf 1810525) (lf 3162411) (lf 14630469704)) (node (node (lf 26941055131685) (lf 936846584397054000) (lf 26941055131685) (lf 26941055131685)) (lf 15906676933) (lf 3424633) (lf 1098969576328445960)) (node (node (lf 1532077) (lf 9003074068540780544074) (lf 1532077) (lf 1532077)) (lf 1957999) (lf 783705504831881232) (lf 765688905688498188))) (node (node (node (lf 13624369291) (lf 990906273405468692) (lf 13624369291) (lf 13624369291)) (lf 102158438020456222074355730) (lf 16980599029) (lf 16107044904)) (node (node (lf 10478164982626875817996) (lf 1044949469739221028) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 139103053766813) (lf 3547567) (lf 138552693194836)) (node (node (lf 26941189349415) (lf 990906273405468720) (lf 26941189349415) (lf 26941189349415)) (lf 62129454243913) (lf 878296495806578716) (lf 1044932977064558600)) (node (lf 1614019) (lf 111225898279995991999184976) (lf 9664659472) (lf 9002956940865608237068)))) (node (node (node (node (lf 1106053) (lf 990883183660941332) (lf 1106053) (lf 1106053)) (lf 57729796874311) (lf 16846315731) (lf 85766739247132)) (node (node (lf 9731956871) (lf 1062940778772611108) (lf 9731956871) (lf 9731956871)) (lf 16443482325) (lf 8657969249) (lf 94566053642284)) (node (node (lf 3020234789) (lf 9002920926362240368678) (lf 3020234789) (lf 3020234789)) (lf 1892581) (lf 3244381) (lf 3221389320)) (node (node (lf 11215841098488869093392) (lf 9003056040948131495986) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7181262891) (lf 14227767331) (lf 1098993765584617480))) (node (node (node (lf 2483134469) (lf 127550328537108) (lf 2483134469) (lf 2483134469)) (lf 16040730823) (lf 2023543) (lf 954857684640038952)) (node (node (lf 13959831694) (lf 115454224236580) (lf 13959831694) (lf 13959831694)) (lf 104576584825608357357895706) (lf 3457297) (lf 116553870278710)) (node (node (lf 57727649128485) (lf 7305793452179133595690) (lf 57727649128485) (lf 57727649128485)) (lf 7047258181) (lf 3178861) (lf 108856349065224)) (node (node (lf 1531963) (lf 9002920943954426413126) (lf 1531963) (lf 1531963)) (lf 13429788191944845590572) (lf 79172890591248) (lf 1098955282677137420))) (node (node (node (lf 9740205152082650513412) (lf 936857579513495572) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 16175079633) (lf 8255135803) (lf 102259413696552)) (node (node (lf 10537361547) (lf 1062957271447273508) (lf 10537361547) (lf 10537361547)) (lf 68725718605853) (lf 3359023) (lf 16912449608)) (node (node (lf 59926403964965) (lf 891820483057057840) (lf 59926403964965) (lf 59926403964965)) (lf 7047274535) (lf 3219847) (lf 909820588183601160)) (node (node (lf 16980074653) (lf 9003002014245277368400) (lf 16980074653) (lf 16980074653)) (lf 1974511) (lf 9297942718657935556624) (lf 9002776796880513089548))) (node (node (node (lf 80999653353768227677749252) (lf 1044950569250865172) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 8043744303020015894674) (lf 16980549853) (lf 116556286296104)) (node (node (lf 120956816408716) (lf 1044950569250865188) (lf 120956816408716) (lf 120956816408716)) (lf 1135030266232471708) (lf 3293509) (lf 15033368672)) (node (node (lf 131403384971407) (lf 990907372917112880) (lf 131403384971407) (lf 131403384971407)) (lf 66528037642281) (lf 981891931620196380) (lf 945863679390810120)) (node (lf 11953940559313576148996) (lf 132507192107217) (lf 1080943083460100112) (lf 91262015537172)))) (node (node (node (node (lf 1138823) (lf 801734195516096532) (lf 1138823) (lf 1138823)) (lf 44535120437257) (lf 68727597867093) (lf 85769960620060)) (node (node (lf 1171591) (lf 891806189405683748) (lf 1171591) (lf 1171591)) (lf 14430134471) (lf 3227907) (lf 123156845821996)) (node (node (lf 88859811084653856798556166) (lf 8707908129171172032550) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1876131) (lf 3375457) (lf 111055640625160)) (node (node (lf 3959873587) (lf 8707755023276515573828) (lf 3959873587) (lf 3959873587)) (lf 15906726059) (lf 14631329882) (lf 1099005860212703240))) (node (node (node (lf 4630814725) (lf 891810587452260372) (lf 4630814725) (lf 4630814725)) (lf 13624729743) (lf 16577880279) (lf 1135001672419213352)) (node (node (lf 5570453523) (lf 134148203610148) (lf 5570453523) (lf 5570453523)) (lf 138003542139035) (lf 3178789) (lf 954865381221662778)) (node (node (lf 32438747504683) (lf 8560181056392919564330) (lf 32438747504683) (lf 32438747504683)) (lf 7315693605) (lf 3285391) (lf 127550328438792)) (node (node (lf 12550824091) (lf 8560235114981610897478) (lf 12550824091) (lf 12550824091)) (lf 139104396091621) (lf 6862963493724590800912) (lf 891789696731217932))) (node (node (node (lf 5033271307) (lf 1098987168514752532) (lf 5033271307) (lf 5033271307)) (lf 131956429430928) (lf 16846250203) (lf 116553870278696)) (node (node (lf 12550627467) (lf 1098987168514752548) (lf 12550627467) (lf 12550627467)) (lf 12839492374438441861204) (lf 3391797) (lf 123153356161096)) (node (node (lf 59926672416781) (lf 1062957271447273520) (lf 59926672416781) (lf 59926672416781)) (lf 15638257863) (lf 3359103) (lf 97859890708488)) (node (node (lf 138550948757660) (lf 9003002015344788996178) (lf 138550948757660) (lf 138550948757660)) (lf 1958119) (lf 7822257235954015617040) (lf 1062926485121531916))) (node (node (node (lf 9887652997285959254020) (lf 1062970465587003412) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 64327672045651) (lf 1056887) (lf 1135039055815114792)) (node (node (lf 86441664369572614215221262) (lf 1098999263142838308) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 1843297) (lf 3162443) (lf 16912449656)) (node (node (lf 130853629149326) (lf 1062970465587003440) (lf 130853629149326) (lf 130853629149326)) (lf 108807456308923179341512744) (lf 123158389325864) (lf 936857579513495560)) (node (lf 125358554259650) (lf 132507124990160) (lf 85765531172892) (lf 108856349065236)))) (node (node (node (node (lf 1597587) (lf 1098971775351734292) (lf 1597587) (lf 1597587)) (lf 1486246157188948034) (lf 112434676557187077582389332) (lf 123155772080156)) (node (node (lf 44531361882121) (lf 1044928579017981988) (lf 44531361882121) (lf 44531361882121)) (lf 15101255893) (lf 3178761) (lf 954858784151896110)) (node (node (lf 126455045701766) (lf 882798990016774186) (lf 126455045701766) (lf 126455045701766)) (lf 1892515) (lf 3514795) (lf 127550328307720)) (node (node (lf 1089973376418857106) (lf 8117513256112264724548) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 16846250155) (lf 16913031292) (lf 76969035333644))) (node (node (node (lf 4765048839) (lf 1062947375842476052) (lf 4765048839) (lf 4765048839)) (lf 130855843971214) (lf 13872528070710259515496) (lf 954858784151683112)) (node (node (lf 115460667555987) (lf 936846584397053988) (lf 115460667555987) (lf 115460667555987)) (lf 990912328639266970) (lf 3326245) (lf 131953878499386)) (node (node (lf 8633859947400709554314) (lf 9002920928561263624234) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 15906709733) (lf 3277173) (lf 936839987327189000)) (node (node (lf 16845856923) (lf 9002947967751213940810) (lf 16845856923) (lf 16845856923)) (lf 1080994218402152620) (lf 8043555114444149587984) (lf 990868890009763852))) (node (node (node (lf 11476770955) (lf 1044946171204288532) (lf 11476770955) (lf 11476770955)) (lf 102158438020456222141603906) (lf 68727329366109) (lf 138546787188776)) (node (node (lf 1286173) (lf 1062960569982205988) (lf 1286173) (lf 1286173)) (lf 139103322218715) (lf 3391803) (lf 117661971955796)) (node (node (lf 130303739125901) (lf 1062958370958917680) (lf 130303739125901) (lf 130303739125901)) (lf 16577781959) (lf 878287698908119056) (lf 115454224236552)) (node (node (lf 565315) (lf 9003074078436385194076) (lf 565315) (lf 565315)) (lf 62129722695761) (lf 1134986279256653840) (lf 9002902897670079692812))) (node (node (node (lf 702640716170477700) (lf 1099008059235991572) (lf 702640716170477700) (lf 702640716170477700)) (lf 64327135158293) (lf 2056431) (lf 95669054717996)) (node (node (lf 6509830173) (lf 7453250308979743342630) (lf 6509830173) (lf 6509830173)) (lf 106390194929471084095471648) (lf 3342667) (lf 76968229961736)) (node (node (lf 62125695688749) (lf 1099008059235991600) (lf 62125695688749) (lf 62125695688749)) (lf 131957033582820) (lf 878304193596047406) (lf 1098987168514752520)) (node (lf 56630687899719) (lf 7852679251) (lf 954848888546983964) (lf 120952453365780))))) (node (node (node (node (node (lf 155655) (lf 801731996492808212) (lf 155655) (lf 155655)) (lf 44535120453701) (lf 16443662515) (lf 94568469331996)) (node (node (lf 1171471) (lf 936839987327189028) (lf 1171471) (lf 1171471)) (lf 14295916741) (lf 8658067553) (lf 11543314476)) (node (node (lf 1368227) (lf 9002812839971183280166) (lf 1368227) (lf 1368227)) (lf 876647) (lf 3342675) (lf 2416082952)) (node (node (lf 62125695672361) (lf 9002956961756329164850) (lf 62125695672361) (lf 62125695672361)) (lf 7449976939) (lf 1008913531397734458) (lf 1098992666072973320))) (node (node (node (lf 2483101701) (lf 114354578391060) (lf 2483101701) (lf 2483101701)) (lf 14027415751) (lf 138554908754132) (lf 94561624227880)) (node (node (lf 114908697059469) (lf 108856349163556) (lf 114908697059469) (lf 114908697059469)) (lf 1794139) (lf 3244301) (lf 131953073193006)) (node (node (lf 57727649128487) (lf 1062942977795948586) (lf 57727649128487) (lf 57727649128487)) (lf 1876069) (lf 3178857) (lf 3221520392)) (node (node (lf 169332575715364) (lf 8707908145663846449220) (lf 169332575715364) (lf 169332575715364)) (lf 110016824881924623630630956) (lf 79169669365776) (lf 945832893064839180))) (node (node (node (lf 40134926016521) (lf 1044942872669356052) (lf 40134926016521) (lf 40134926016521)) (lf 62127843385361) (lf 1693423836756607080) (lf 442408)) (node (node (lf 6107144219) (lf 945863679390810148) (lf 6107144219) (lf 6107144219)) (lf 53332555817045) (lf 3244331) (lf 15033172040)) (node (node (lf 26941055131661) (lf 1044932977064558640) (lf 26941055131661) (lf 26941055131661)) (lf 16443547845) (lf 3449251) (lf 93461709930504)) (node (node (lf 1532061) (lf 8560235120479169036368) (lf 1532061) (lf 1532061)) (lf 7584210991) (lf 95667175669776) (lf 7305676342096147333132))) (node (node (node (lf 13624500363) (lf 1062963868517138452) (lf 13624500363) (lf 13624500363)) (lf 133605361361107) (lf 16980599021) (lf 983080)) (node (node (lf 10537361549) (lf 1062963868517138468) (lf 10537361549) (lf 10537361549)) (lf 1135030266232520916) (lf 3178821) (lf 123159932829786)) (node (node (lf 91277957943850287122169870) (lf 1044949469739221040) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 66527500755017) (lf 878297595318222876) (lf 1098976173398310920)) (node (lf 1630403) (lf 111225898279995991998988336) (lf 138548129792016) (lf 9003001976861882023948)))) (node (node (node (node (lf 1138821) (lf 1044926379994693652) (lf 1138821) (lf 1138821)) (lf 44535120453641) (lf 16846315699) (lf 10469425180)) (node (node (lf 11745239183) (lf 1098969576328445988) (lf 11745239183) (lf 11745239183)) (lf 16443416773) (lf 3162371) (lf 116559775957036)) (node (node (lf 88255274378863047984037892) (lf 8117513239619590307878) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1925349) (lf 3277149) (lf 97859890479112)) (node (node (lf 11216124826914795126824) (lf 9003074055346641010738) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 16040960235) (lf 14228676692) (lf 1044956066809085960))) (node (node (node (lf 4630618117) (lf 129749620228116) (lf 4630618117) (lf 4630618117)) (lf 14027382927) (lf 8121147479) (lf 1008900880973791272)) (node (node (lf 13959831692) (lf 120952453464100) (lf 13959831692) (lf 13959831692)) (lf 138003542139091) (lf 3391773) (lf 123151745351734)) (node (node (lf 57727112224777) (lf 7453367404769078444074) (lf 57727112224777) (lf 57727112224777)) (lf 7047258149) (lf 3244397) (lf 111055640756232)) (node (node (lf 11585104751532957909018) (lf 7748569368537659473990) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 13429788193594314358828) (lf 1134986279256391696) (lf 765688905285795852))) (node (node (node (lf 9740205152083120300036) (lf 990900775847247892) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 15101206673) (lf 16980599003) (lf 12482723880)) (node (node (lf 12550643867) (lf 1098986069003108388) (lf 12550643867) (lf 12550643867)) (lf 53332555767837) (lf 3244337) (lf 1080980466318344264)) (node (node (lf 59926403964941) (lf 936856480001851440) (lf 59926403964941) (lf 59926403964941)) (lf 6912794663) (lf 3391869) (lf 1044928579017981960)) (node (node (lf 1417373) (lf 9003056057440805912656) (lf 1417373) (lf 1417373)) (lf 16175194287) (lf 9664118800) (lf 801717702841729036))) (node (node (node (lf 9887580933094851559428) (lf 1062964968028782612) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 8929188018558074372242) (lf 16980484317) (lf 1135023662652096552)) (node (node (lf 270359) (lf 1062964968028782628) (lf 270359) (lf 270359)) (lf 794719) (lf 3342661) (lf 138553498501216)) (node (node (lf 131403384938639) (lf 1044950569250865200) (lf 131403384938639) (lf 131403384938639)) (lf 62129453998121) (lf 1008913529384468508) (lf 1044942872669356040)) (node (lf 97926681115941660810297348) (lf 132507192074449) (lf 9298239956233342550032) (lf 93461307228180)))) (node (node (node (node (lf 1204359) (lf 909820588183601172) (lf 1204359) (lf 1204359)) (lf 57729259970569) (lf 8389599349) (lf 1134992876326420508)) (node (node (lf 1433743) (lf 909820588183601188) (lf 1433743) (lf 1433743)) (lf 16577650899) (lf 3285391) (lf 131952938975276)) (node (node (lf 95668720124038) (lf 9003056034351061729318) (lf 95668720124038) (lf 95668720124038)) (lf 1925351) (lf 3408225) (lf 114354578161672)) (node (node (lf 102266595197074) (lf 9002902928456405270596) (lf 102266595197074) (lf 102266595197074)) (lf 16040943819) (lf 15033983072) (lf 1099008059235991560))) (node (node (node (lf 13221601413) (lf 936846584397053972) (lf 13221601413) (lf 13221601413)) (lf 130855844004038) (lf 135805928259798) (lf 95661135872040)) (node (node (lf 12013756563) (lf 882803388063301668) (lf 12013756563) (lf 12013756563)) (lf 120410684874907) (lf 3195173) (lf 1008908577555415098)) (node (node (lf 90068884478223274941366282) (lf 8707755008982864412714) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 7852564549) (lf 3375473) (lf 129749620129800)) (node (node (lf 16845856947) (lf 8707908146763358076998) (lf 16845856947) (lf 16845856947)) (lf 132507057823917) (lf 774698305577123856) (lf 909804095509135372))) (node (node (node (lf 5033517067) (lf 936859778536783892) (lf 5033517067) (lf 5033517067)) (lf 1728595) (lf 16846119099) (lf 123151745351720)) (node (node (lf 14698111115) (lf 945866977925742628) (lf 14698111115) (lf 14698111115)) (lf 12839366271999406669852) (lf 3359031) (lf 1135030259721961544)) (node (node (lf 59926403915789) (lf 1098986069003108400) (lf 59926403915789) (lf 59926403915789)) (lf 15638257831) (lf 3383707) (lf 107756703318024)) (node (node (lf 516155) (lf 9003056058540317540434) (lf 516155) (lf 516155)) (lf 16040911023) (lf 9664266256) (lf 1098955282677366796))) (node (node (node (lf 9887652997286160605188) (lf 1098999263142838292) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 51132995624981) (lf 1007735) (lf 138546787581992)) (node (node (lf 1269903) (lf 1062977062656868388) (lf 1269903) (lf 1269903)) (lf 12987084341976450695248) (lf 3244363) (lf 111055640977428)) (node (node (lf 130853629116558) (lf 1098999263142838320) (lf 130853629116558) (lf 130853629116558)) (lf 108807751488355205353373736) (lf 13087637548) (lf 945864778902454280)) (node (lf 116561454579844) (lf 132507124957392) (lf 837755296490520604) (lf 111055640756244)))) (node (node (node (node (lf 7158066364012550996100) (lf 97859890708500) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1486237360089219082) (lf 139104664576213) (lf 131951865233436)) (node (node (lf 44533509398541) (lf 1062942977795899428) (lf 44533509398541) (lf 44533509398541)) (lf 1761493) (lf 3211529) (lf 1080959575597318190)) (node (node (lf 26940786663461) (lf 891806189405732906) (lf 26940786663461) (lf 26940786663461)) (lf 1990891) (lf 3539297) (lf 129749619998728)) (node (node (lf 3422855189) (lf 8560235113882099269700) (lf 3422855189) (lf 3422855189)) (lf 15772246187) (lf 1008926176385433690) (lf 801717702841499660))) (node (node (node (lf 11208351879) (lf 1098976173398310932) (lf 11208351879) (lf 11208351879)) (lf 130855441318030) (lf 13872528070710259515496) (lf 1008901980485435432)) (node (node (lf 5704491029) (lf 1044932977064558628) (lf 5704491029) (lf 5704491029)) (lf 1126020867820241050) (lf 3162407) (lf 12483231802)) (node (node (lf 8633913990596238000266) (lf 8117513241818613563434) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 16443580645) (lf 3252619) (lf 990883183660941320)) (node (node (lf 138001260109979) (lf 9002956974950468698186) (lf 138001260109979) (lf 138001260109979)) (lf 1135039063399415980) (lf 8264916043329066860560) (lf 1044912086343516172))) (node (node (node (lf 13624254603) (lf 1062960569982205972) (lf 13624254603) (lf 13624254603)) (lf 102157552558725185994768402) (lf 14020102025499227619420) (lf 14227767336)) (node (node (lf 51129505521685) (lf 1098989367538040868) (lf 51129505521685) (lf 51129505521685)) (lf 123709890977949) (lf 3440955) (lf 119860995244116)) (node (node (lf 15906218125) (lf 1098987168514752560) (lf 15906218125) (lf 15906218125)) (lf 16577781927) (lf 878304191582781456) (lf 127550328537096)) (node (node (lf 581699) (lf 9003074085033454960744) (lf 581699) (lf 581699)) (lf 62129722695729) (lf 116557896908816) (lf 9002920912068589207564))) (node (node (node (lf 774698310208405636) (lf 765703198936973348) (lf 774698310208405636) (lf 774698310208405636)) (lf 64327672045637) (lf 2023663) (lf 8855220876281263800364)) (node (node (lf 6509830161) (lf 936839987327270950) (lf 6509830161) (lf 6509830161)) (lf 12987084341976450596896) (lf 3293521) (lf 765688905285599240)) (node (node (lf 26941189333009) (lf 9002893911361545863218) (lf 26941189333009) (lf 26941189333009)) (lf 15638249700) (lf 13087653934) (lf 1098989367538040840)) (node (lf 47833655336967) (lf 7718199347) (lf 85769960357916) (lf 127550328438804))))) (node (node (node (node (node (lf 155659) (lf 882796790993436692) (lf 155659) (lf 155659)) (lf 57729259987013) (lf 16577880275) (lf 8264916049926136627228)) (node (node (lf 3154255887) (lf 990883183660941348) (lf 3154255887) (lf 3154255887)) (lf 16443416787) (lf 8658034801) (lf 954857684640268332)) (node (node (lf 1400995) (lf 7748515307749944885286) (lf 1400995) (lf 1400995)) (lf 942187) (lf 3424599) (lf 91262015406088)) (node (node (lf 62125695672337) (lf 8560280139982768406578) (lf 62125695672337) (lf 62125695672337)) (lf 7315742795) (lf 1597512) (lf 990907372917112840))) (node (node (node (lf 4630585349) (lf 115454224236564) (lf 4630585349) (lf 4630585349)) (lf 16040730827) (lf 134706416615636) (lf 94562832187432)) (node (node (lf 9731948684) (lf 111055640854564) (lf 9731948684) (lf 9731948684)) (lf 51133398278219) (lf 3293453) (lf 1080959576134516782)) (node (node (lf 57727112241161) (lf 8707664936990316838954) (lf 57727112241161) (lf 57727112241161)) (lf 7315726437) (lf 3211625) (lf 97859890610184)) (node (node (lf 11437512784544503578646) (lf 9003056050843736145988) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 13429734148749317144620) (lf 9664004112) (lf 990868890009632780))) (node (node (node (lf 9740061023700435124228) (lf 1098986069003108372) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 62128917192721) (lf 2056315) (lf 116553870131240)) (node (node (lf 6107389979) (lf 990899676335603748) (lf 6107389979) (lf 6107389979)) (lf 68725987057755) (lf 3309867) (lf 16107044936)) (node (node (lf 59926672416811) (lf 1062947375842476080) (lf 59926672416811) (lf 59926672416811)) (lf 1892455) (lf 3539321) (lf 882798990016725000)) (node (node (lf 2072763) (lf 9002956978249003581520) (lf 2072763) (lf 2072763)) (lf 16175194347) (lf 7822203192758487072784) (lf 8560054939110678544396))) (node (node (node (lf 1155085) (lf 1098992666072973332) (lf 1155085) (lf 1155085)) (lf 120410819158163) (lf 16980599005) (lf 16912449576)) (node (node (lf 14832345243) (lf 1098992666072973348) (lf 14832345243) (lf 14832345243)) (lf 1008927827197329564) (lf 3195205) (lf 138553095848026)) (node (node (lf 96218744414351) (lf 1062963868517138480) (lf 96218744414351) (lf 96218744414351)) (lf 66528037642341) (lf 878304192388087836) (lf 891820483057057800)) (node (lf 1663171) (lf 111225898279995991730552880) (lf 954842293893496848) (lf 8707908114877520871436)))) (node (node (node (node (lf 1204357) (lf 1062940778772611092) (lf 1204357) (lf 1204357)) (lf 57729259986953) (lf 16309182643) (lf 837755297430192156)) (node (node (lf 1187983) (lf 93461709930532) (lf 1187983) (lf 1187983)) (lf 1761367) (lf 3187075) (lf 117659287601196)) (node (node (lf 1368103) (lf 9002956955159259398182) (lf 1368103) (lf 1368103)) (lf 1990885) (lf 3293533) (lf 107756703088648)) (node (node (lf 91882494582086001678942224) (lf 7674737355146901635140) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 16846266603) (lf 14362894422) (lf 1098999263142838280))) (node (node (node (lf 2483200005) (lf 134148203610132) (lf 2483200005) (lf 2483200005)) (lf 16040730767) (lf 8121147447) (lf 1080958476085461032)) (node (node (lf 5570207763) (lf 127550328537124) (lf 5570207763) (lf 5570207763)) (lf 121510733439131) (lf 3522845) (lf 14227767350)) (node (node (lf 57727649128457) (lf 8560172049193664806954) (lf 57727649128457) (lf 57727649128457)) (lf 7852630117) (lf 3309933) (lf 114354578292744)) (node (node (lf 11585104751532957843482) (lf 8117504250012521594950) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 139104396091627) (lf 6420241635954756255760) (lf 76969035464716))) (node (node (node (lf 1138699) (lf 1044943972181000212) (lf 1138699) (lf 1138699)) (lf 16174948497) (lf 16980598971) (lf 1008908577555300392)) (node (node (lf 14698127515) (lf 1044943972181000228) (lf 14698127515) (lf 14698127515)) (lf 68725987057693) (lf 3326257) (lf 116556286296136)) (node (node (lf 26941055082509) (lf 945863679390810160) (lf 26941055082509) (lf 26941055082509)) (lf 16040927463) (lf 3416479) (lf 1062942977795899400)) (node (node (lf 2072749) (lf 9003074071839315427408) (lf 2072749) (lf 2072749)) (lf 1958123) (lf 954842291477331984) (lf 936825693676109836))) (node (node (node (lf 9887652990688889487364) (lf 1098993765584617492) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 1744981) (lf 1139548161054703836) (lf 123153356161064)) (node (node (lf 221207) (lf 1098993765584617508) (lf 221207) (lf 221207)) (lf 778331) (lf 3162439) (lf 16107110512)) (node (node (lf 96218677297294) (lf 1098993765584617520) (lf 96218677297294) (lf 96218677297294)) (lf 66527500509225) (lf 13086818344) (lf 1062957271447273480)) (node (lf 11953940565910645915652) (lf 132507057856721) (lf 774704900767809564) (lf 3221520404)))) (node (node (node (node (lf 1597575) (lf 990885382684229652) (lf 1597575) (lf 1597575)) (lf 57729796874249) (lf 8121131093) (lf 116558702215196)) (node (node (lf 1187857) (lf 945849385739436068) (lf 1187857) (lf 1187857)) (lf 16577650887) (lf 3293443) (lf 11543707692)) (node (node (lf 126455515504802) (lf 9003074048749571244070) (lf 126455515504802) (lf 126455515504802)) (lf 1990887) (lf 3440993) (lf 115454224007176)) (node (node (lf 133053390676130) (lf 8560226106682844512324) (lf 133053390676130) (lf 133053390676130)) (lf 16040943787) (lf 16107724912) (lf 76968230027276))) (node (node (node (lf 2617319431) (lf 945853783786012692) (lf 2617319431) (lf 2617319431)) (lf 114362766901390) (lf 66528440393833) (lf 95662343831592)) (node (node (lf 14161240211) (lf 891810587452260388) (lf 14161240211) (lf 14161240211)) (lf 138003407790235) (lf 3227941) (lf 102262635036730)) (node (node (lf 90068884532266470469812234) (lf 7748542331546732412970) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 7852564517) (lf 3441009) (lf 134148203511816)) (node (node (lf 12550758555) (lf 9003056051943247773766) (lf 12550758555) (lf 12550758555)) (lf 139104396091565) (lf 94567664025616) (lf 936825693676011532))) (node (node (node (lf 9597722763) (lf 945866977925742612) (lf 9597722763) (lf 9597722763)) (lf 50033618231379) (lf 9298289549712696230074) (lf 131948912115752)) (node (node (lf 14698373275) (lf 990902974870536228) (lf 14698373275) (lf 14698373275)) (lf 12839492372788973043740) (lf 3424567) (lf 1135039055815114824)) (node (node (lf 11611234445) (lf 945864778902454320) (lf 11611234445) (lf 11611234445)) (lf 16040911047) (lf 3408255) (lf 108856349163528)) (node (node (lf 516151) (lf 9003074072938827055186) (lf 516151) (lf 516151)) (lf 1958063) (lf 1080943082922901520) (lf 9002812825677532119052))) (node (node (node (lf 86321394720901) (lf 1062977062656868372) (lf 86321394720901) (lf 86321394720901)) (lf 64327135158341) (lf 115457138689183988937637950) (lf 783720896786710572)) (node (node (lf 1261710) (lf 1099005860212703268) (lf 1261710) (lf 1261710)) (lf 12986944728738600452128) (lf 3260747) (lf 111057050353684)) (node (node (lf 26941189365801) (lf 1062977062656868400) (lf 26941189365801) (lf 26941189365801)) (lf 131957033582820) (lf 1008900885470511148) (lf 1044943972181000200)) (node (lf 125357547602052) (lf 132506990739664) (lf 85766739132444) (lf 114354578292756)))) (node (node (node (node (lf 1089541) (lf 107756703318036) (lf 1089541) (lf 1089541)) (lf 1486246156182241290) (lf 139104664461525) (lf 10469965852)) (node (node (lf 26940249612297) (lf 1098971775351734308) (lf 26940249612297) (lf 26940249612297)) (lf 1843415) (lf 3293449) (lf 95665565270062)) (node (node (lf 22542605918217) (lf 909820588183650346) (lf 22542605918217) (lf 22542605918217)) (lf 1925315) (lf 3162467) (lf 134148203380744)) (node (node (lf 7852154917) (lf 9002956971651933814852) (lf 7852154917) (lf 7852154917)) (lf 1941613) (lf 85771570872336) (lf 891789696731086860))) (node (node (node (lf 13355835527) (lf 891820483057057812) (lf 13355835527) (lf 13355835527)) (lf 1712209) (lf 1693423836756623476) (lf 95665565057064)) (node (node (lf 5838921751) (lf 1062947375842476068) (lf 5838921751) (lf 5838921751)) (lf 1126020867820175514) (lf 3227943) (lf 14227767368)) (node (node (lf 8633913991695749628042) (lf 8707908131370195288106) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 15638241477) (lf 3375481) (lf 1044926379994693640)) (node (node (lf 138001260044443) (lf 9003002010946742485066) (lf 138001260044443) (lf 138001260044443)) (lf 1135037413930598572) (lf 8855211853688846254096) (lf 1062926485121433612))) (node (node (node (lf 11476787339) (lf 1098989367538040852) (lf 11476787339) (lf 11476787339)) (lf 102158438002440724053245970) (lf 14020102025499227553884) (lf 14630469672)) (node (node (lf 51129237020685) (lf 945870276460675108) (lf 51129237020685) (lf 51129237020685)) (lf 139103053766869) (lf 3522875) (lf 131955623329876)) (node (node (lf 129753983303820) (lf 1098989367538040880) (lf 129753983303820) (lf 129753983303820)) (lf 15503777959) (lf 13087408144) (lf 129749620228104)) (node (lf 614467) (lf 62129722499121) (lf 123154966773776) (lf 8707800028486463782924))) (node (node (node (lf 774704907479523466) (lf 91262686642212) (lf 774704907479523466) (lf 774704907479523466)) (lf 51132995510293) (lf 16779231470) (lf 783720901215895596)) (node (node (lf 303139) (lf 1044926379994775590) (lf 303139) (lf 303139)) (lf 15101305041) (lf 3162451) (lf 76969035268104)) (node (node (lf 62125695688745) (lf 9002902918560800620594) (lf 62125695688745) (lf 62125695688745)) (lf 16108036326) (lf 1008913530592428078) (lf 945870276460675080)) (node (lf 12027736542807803314182) (lf 16577896691) (lf 6420241642551826022428) (lf 129749620129812))))))
set_option maxRecDepth 524288 in
private def p14859 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x432501c40d1405117e224845e94a70944180443b885a10ea528c0d708aa0af2044c08901160072527c0fd04860bf2071c2cf01c5135e26b84dc92b325641048950949b25dc3c8812911e9118629e84608aaf155c17c4a4b949605540a988ae94971f440a887bc949323d44bb814f0fcd0e861d08460948f10b421f40b7816e03da522c00b00260202521c0cd01ed290616e8300886302fc2184a3f80b628f61c9810694771014213437f86fe0c2c1c04a398682108a518c3d7146128de0ac854c946b0e6c09e44ad890a12b2519c19305c515162428544946302540ba44318862069a517c03706960022256c2cf095909960cb8109016a09922a6c0950a99139e24884e6945714f417c4a0d81ea02aa504c30d063a109a283c5070a2d032606480cb0039280e204847e94030b3c24282fa93f700d40fa43d182de05d41e8813c85ef038c47e851505ed13b625d84ec93df115416043b5876a0c8a2a8c30f033112be25785508a8b151417d4535868607ca265c0cf057d0f961af820282cb27d41d540f188920f941e281330a6a132c26c80f102c9156606f882a8aaf281c0714555811a24222a7c33d06f903c607881ae8a9b0f5c0b94549867e07ca2a2c45f0a7b14cc28a453b824e22ba004c009092d149e1e583f48a3b09dc40f44df8e0a09ec39b42ed89be1472079c2ed01e5146e0828a2a8a2300944fd43e589060f92154c2ef055114260a68a0c83b7076c50441dd83ba149a271c32d13dd05960ec8164826b040c09a42fb85da0bea0d4c1d70351044e0808112843f077c10f41eb83b607aa0f7c1db03dd097e0f0825e83ff07740ff425b83c2096a131c1e104c509760f0825c85570bbc15544df89c6137a260c4e30981138628d8508899f138426744bb89c212ea254c4e10951128627084a080131444004450f8a22143a27ec51109f9129e28884a68a0f151428345338a9e153226dc54f09b5134e2a784d289b3155426c44d58aaa1352291c5330a751436299850c8a1714f428544f58a7a13d2266c53d0999129629e84a48a3f152428f448d8a92123227fc54909fd11de2ab84768a43156423b43098a420c2228fc51f0611125e29183088013125c004449389260022246c48d001112b607d82ed05f614542a784ad018603842a6844908ba144c2aa84d9034206b60ea81ac835f07540d7429185e20a4210ec1df043908860ef82208437077c10d426183c2098217cc2ed05f10bd617682f485ef0bb417b492583ce280a171c1d5140109a601a84c482770b8c4924107820e04ea09cc107027107d60f181f483e7078c0f9419583d209a208dc1050235045e0828116827b041c09e4109821206520ccc109033109ae0f4826a822b041408a420383ca080a0cbc109032d066e084819a827f041c09f422383ce088a4f0c1e713c128660838a1893ff04244ff4a2d806a07da515c11502360d640b94909879a05ca483c3170845135e2a284d690130f341f84807900e24221d9c3af07660c8a0b6c16d01ed07b60ed81ec817307a405c4807900e20241418906900f09ec13b8806933709ec4cd4a29850609ec4ce4a2786760df2512c489059a243c07d851d01c212be27184ae8553031c225825705510bf617682fc94470d541be4a2187920f1c19149a38a2e150e2a28542921f0bb407d82cd05f111e643a89a304f2274a207c47908dd02e620780b8921320444878279121109b64aa882f04f225ba05cc0b904d9132627084c8943f0d741ac847e943b07a4136449f8a22127a50dc10506aa045a50cc39d00ca04f250bc481082a117209bc10300a204da50ac5d50c2201a434244c7829a01442634a0d8712040c0288a0d026e130c25144c783be0e2c263810300aa04da275c51109d511ae1a0846908450a2e235828b0849284e18a831708ad2846186830f08ad10a61af8428941f02f407043e5878a0e841f24a0d80a227c2054c08f0151232e4658337066626a2465c8cb065e23320d3c1d7034d282e24e84e69413009c0f544cb8aaa132a503c51511fb153c2564083915223f408f875880ff01fc00680828233041408c4429820a10a2502c08f0155280e02e822284cb114413282bc9403112c06381ac93ff103c05c819893fb023405349fb823e04344fcc0490a9712d424ec54b093927de1e683f28493085c12449f58a5a12da124c09b07b609224f9c12d021927c6010809b00dd27be0958143021927b61c383a693d706dc07b44e989d214b629e852c89e713cc2a484b289630fa423f40f381f603cc17c84b10aaa144a4f4c3cb07e5279e1e68174875b0eb40a8814f0e050eb637d81530e690ea61d683030751154e1eb823c8a0711dc1f385530aaa14d2277c54909e5123e24784ee898715242614495892a140a293c34903fd124624885268a7313d429e8500898f087c24c84c689f30eac27985490a5507de0f1833f03ed126624c84f8897b152425e44c583c607da255c53d09890f0629c84aa877b0f0418683bc924b113406782bc8853010408d442588520c3c21247c38f921f0c0aa89248f9305440a781430f91223e3d788b1029a223a4f2c8f91166054c3e049e382aa05443ea49e18196033c111410d81fe04324efc59304ae163a362c6c5048e175237cc03d01ed00a601486f9004200943cb46f980521c1401586f88053008c014802f0df5) (q (ReplayFast.packedGroup 6 0x2ab44af418f85fe09244af89ab040608ac14b83dd0492257c0c781610556036c0358051127604fc0e4810685570bac1b882e684b30c3c54c424980a601ba0fec30f153607f4187830d064a0c2c12c836306ca0aac400885f025a055408684b30972123c27e8a8310a60894124886685570c34192830b05561fd411182a50752143c1fd830b070a0ac429583750a5d0ea609787ee870b14942948375891e13fc2538a830fe6080c112828f0fee098c00389f085630c9415887f7044a1fcc1078039150613c4250804a8563085c1ed83a908260dd2155c12d02aa043425984b9096e12d424f84a70a5a124415882ab15022152155c27310b213fc24782ff15062124101822b045a0a3c14b882105560f744114371889a11fa159c2e5019e0baa155c47f10b21bdc37a83fb088e0acc1d28305070a0dc421c84370a42138402380f7000a030415582628567116417282b301ed0ac60968155021a12e425384b309fe123c13983fb04460a9454182b1000600144f88263051e080c42683ab10950ac60968155021a12cc2478a83054a12e424f84ff04e60fec1588263051e080c42683ab1096085c53043ab85fe0a8a158c12d02aa0434259848f150612e424f8273000e0ac42a88046856304b40aa810d0972129c4f882250466218c15880f686cb21ec3ff885d07f604b41b28223096612e4152848f09fe127c541885104060894147886504c6085c04d800500910d8e1d5887b0ffe162c1c5881906c614122c5c365096613bc029821e86cb04b41b28505833e20ea1d5c505100209cc3fd8aad09f613bc254852b070e014c2878509075601cc3fb845901b6295a287c1530fdd14160968155021a12cc263c4ef15590966187830d064a0c2c3d487970f56131c13984b3096e1e9c296825914de1e7a12cc50504060a3c12c87a104460ac411980f684b313fc27783fb070e14243d18259054a088400382628a130e1c1ed83a684b308b417f82e7033e290c0cd879c80130c34192830b003e003c006800b03c22a7400481fd04b21ea43cb87ab01fe0fec26384b3091e13bc27f85090f420e1c28f83490f3e080c147825f000e087a284c223054a096c541828f04061e7a282c1510f35131e096830f064a067c086879d02960d8c3cc4259861e0c34192830b04b221ec3ff84c7154e2142263c12d07f6080c147819f10760d9426384b310ba13fc2828222898f014c0968365096613bc35f821710ca087415282a7155621ca1b2c10d029220641b1c1b103350966186832506160784284825910021fdc1fd8aa70fe608943fa8387155a1afc2c58499092e0d9437042598a1204b40aa810d0966123c287886704b2217c1128a8310a509660968155021a12dc29684b9094e12cc27780ff03c2014c1c384c706c60964110450f825a055408684b70a5a12cc07f81e107f6143c1b18aa7153d0d8e1c3851f074e0d8c35f4a9f87f604b40aa810d0972129c25984ff1092080c147825f000e2a7a555c2ff154b0b9417381cb03352a7e03788218132208a287c3fb025a055408684b90a1e12cc27f848f0a12088c152826104b600141478203153e212c15182f305fe213422d82d28aa302644104505854a096a0fec70503fa1c7a12ec19b035606c4554870883fb0c3c0cf81990e190026187830d064a0c2c00f800f001a002c057825d07f615440d187350df6002428284c903421c9c0cd81ab03622aa4391400983c2097c130828f054a080c111872b0e5a0d2402983870d7e162c0fe80088aa30c3c552855103460fec05788bf03420c2c555850109ea2aba541c349041e2a0a557c50911761afc10788b7044a22e4556c053070e087a555c25f051e080c55388b6917f068445f4aa98712053409b4aa7841e1afa552c1990342068c3d8425d861e003c12e87c103322a8e0ce87d684bb0c3c007825d11f206740cc898c84bb0c3c007825d0e6e2a860ce81990ec9131e029848d00de010c35f425d861e0c34192830b001e002c12e850911ce02bc35f820f11a6080c112828f11ba014c1c3821f09ee125412f83fd098e2302284c2170d7d131e0cd81ab0362227c28484c711ce089446e425d815e007c007800d001603fc0aa812d021a12cc27784ff033a2a840018039154a080c147825f04ba0c1c1528223043e2a8a552c19912fd2a8e0cc8980954313fc247801f001e0784246805303320034005898104460a9412e828f040625fc54fc20f03b92a76187800f15362a7454cc8f7001e2a6254ec00f061e068c0d0819911792a6e43c87fd033e066441c4a99833a06644c544f980a60e1c27c821e897f044c0c784cd097d2a5e00c8080952b04740864a93803201f2548c0b307fa0982547c4bd02252a36007801900f52a2e0f784e9074d2a2623683be831b058c0c64a8782aa0432542c2a704412a0e01c81fe93eb27d41d34a81842e27c404d8003009129fe1a4837294cb29942514a7d83020e9a53dc02703da282c0244a79862a0efa53bc315077129d618e842294e701440374a7185fe094a537c20f007212cc24781dc94db0e74032813e94d70e2c10f454b8a9604321afc35f14d3010408c4a67802601ea532c4ef043d298e02984b9094e01ca530c09b0091297e029807294bb0d140f94a5b864e0f741d34a59880a065a52bc2ff05d5129625284b694ab0d4c10144ed89da) (ReplayFast.packedGroup 6 0x81620d820507f2083c1f44205883608143b4820b0ed9106e21b83f908360fa221bc2050ecd106e1fc8217131d0fa61f4899687f3084c1fc41138696044a209c413033a068c4c1441390ce067c41a44098812067c0ce8852881320cc0d1897e87fb0ff44c581a310710ff60cf819d10f10fe610a820913610fa610b820d132108161028783040e1dca102c211040a1dda023c11f0a96011a1f2ca1f0df2046a1d5ca0303350ea604780f6870b0b2417c438390c623840d189ca87030f3c191437180b604f21b2c4050845036e15380db06c90d8e18e830f077d0ac602d82b0869b016c0834309806607aa16ac19903810af622d841a854b058c25f4265806e144212ec21503b509561a58037024e044a10ec32d13e5086e196810c84330e4c09e41ff80760d340ff41fb892613d455641ef9346110a0eec387054e086a0d5c30b14f104de1a1826881ff003c13540b3851207ca054c03309da07ba04dc1c7027901ce0ae807e803f0e1c1988a8a801301041f2400789ce0dca002c035001e003412a826304de01cc1fd809b000a1c14057830705121cc406f800703361034004872d04460a9415e826113c21404285801f044e280a00fc72f0152167c308824305a90026382828907f609bc10c821c800f1cc412a81b114a21c8c111872d054e0e2c130853906c9001603981a300e60c1c006809b07060014039833707f6098c137801f001e002c003810d096613fc13082a504461c4c15381aa800f002408d800680130c5c0cc400786e21c1a002c073066e03fc04d83fb04c609bc004801f001e003400581e104aa02cc057870d0706001425184b30a56043409b8223000e0e0438e81dd062e0d1c12e819b095606c418483890e1107761be871b0242046c383413787060cdc08680ff07f6078412a871303ba1c741c0871904ca0a9c27d84f709320d8c2648495092e04dc12d8347081a0a3c15c82030d8607ec388438185561c2438584e3023a1c6c38381fd86aa046a0eec38704920e9c0c4870a800b003404d80af01661c3413184ef000a1c740ee82230e260e1c1c041dd801e0954144800794a20422002c0af00e6098c04d84ef091e0034059870d070600140038009001e09540fe846d0e320994389822314a2066c18b8a0303ba0f2c1bb871a84cb0d8c1b241dd844e08c438a8711041607720fec4c30e1a0cdc07f83fb0012003c006800b03c209541dc81fd03321c2418b8409081a12c438d83850a3e0e2c3898223051229441324385860a0d2c09a870702c204621c1c14102920ac4384438186ca06ae1448718826f066c0d581b10e12052409b4371823a1c2a04dc09b00e50d960298a84869305243a7409b801e026c183c307033e068438243078e1a068c393409b863a0662039c009003e003c005871f0e6e0c1c3ca8155066601cc259810d01361e4c5118743023a1d82039c71f015e1cdc131826f060e1e54039877d001e003426184ff033a1d941a48223054a09841fc836486930c741ce819b0ea206ac554430780e61df439b871f015e098c1378009001e003412a839104460a941c084c309fe0984548830707f21d941a483710ea204dc0d5819a8703003439b871f0012007c007800b096606743b283710701036e183826080e7003439b871f033a1d941b880db0f2a002400f800f00160e0402984b3097213bc253807301be1e3c1558a6b0ea10e060ce876501361e4c1c083e906eb280c0cc40db80a61c7c39b8263003e055406d807301be0a243c74365833606ac0d8836486e305040aa81490f2a1d441c982b086cb2aa43a8421d815e1cb43988053054e098428084f504390d8e1c1838b0e12056409e81b1033e1c321a4c39302b20aac528813c856306c409e42ab88da07f2131c00903e5096622682b883fb0e4c0ac83be83e30e4c1dd409b865a04340ce81210eca1d0c0cc8317023501ae18a8118809b0e741114009806a007c007800d00160c3c1a2834303e20cfc00481fd04f6013455084de809b002c006800f003e07f413d8259009a1fa413d832504ea1f04186830b061e01ac1fe81990fad01ae3f2812d00d60434259848f15061f6c101828f096e14b427f80af04c60a940ce87d704462a943ee82ff0a121f82035c14102961f2c09e81b115450136005800d001e007c0fe827504f6096402688f911e62794192806b11ba026c0c7c12f1165026e192809b044a0bfc4698349041e00e454184f1091e1284292804906e6025c158409b91ce085c04d80ad0ba901ae03580db898e128a035c05313e201cc47380db05fe0bac22c84f8809b002c006800f003e07f413d8259061a0c94185812d031e01ac4e182ab021a12cc25c848f093e2a0c4dc8225139e085c04d804c855700340a08149128204f40d8819d131901ae13d806b029e25ea035c05304f609d44ed812d01fe02bc00f800b03c2043425984b9091a127c25380391372080c14b806b009a02644bd406b807226e402982170086273c03582ff0456036c155418f80160034007801f03fa09ec12c812d064a055408684b3097212dc24784ef093e129c266818e85630f64129418f84f609d4186830b031e2a0c15880bd008e000c03542b181320ac4112895c831f0d8c0c789bf12ea02641244363815a0fdc158824912be26ec1ee82170bad0ac604c809b12d1063e541818f0132))) (q (q (ReplayFast.packedGroup 6 0x6161eb818482d705a40b585d4830f061c29743c98b8e05e42d443c78c5e19dc4f54379816a06cc0844185830a11720c1c18302f213f20c2c18506f20f540468441014d0de628f816d078e0de41e786e8878f05b41e483c704a2294c1be853286e3168c39a4185887a0f5c0b683d906f2147c0c2817b07861c14311863f0c7a090431a8371028e054452584d311351426091888b028e21f221ec3cb07ae147c34e816d06f20f3e28f816d079e023c3ba80ab04560eec284814302a224fc49a820f0e9d03ce03080f6817f02fc0794411882210f20c1c5c3030618da079c2c9018a03ca2e3c5c7030618ea17cc7ed028e1ffa071c2cf05f2038a317c397027115e60a88143103115de39d8129110915061f183d1041a1022299ca8907ed147e33d83cb0d2911761e5851e85a30b4422e45258186283a269c397069913464d1843c86f30d3c1bc43d3804a27e410e438187a60e02239c5770af20c8a209c41307a111c64678209119111161b4836f0c5d110629285d4887b11142398440834b064c21781a5087a13440778532887b069426884d309b215040d68471087914ce26a81a688eb11d40c181770b9111d631f81790b5510fe20b84150cd90bd6244841505ea145c28a85430a6610fc23a8a168cef017c08344af8db2105c368445d88ba12bc070445f9456117a312c12b023a1cfa2dfc12f024604a444445a382861d3a2d0c7c90b4105b61e5816c89fb170c0bb85a4893319040bc85ac888f122420a844682db126427e85bf0c4a05b42d146258b7e13f424c833b06820c3c18586990c5e1a0c312867d022e023c08884df0d120dbc48a8889033e240a312c5bf02da1262230c3fd0812083c1e84447859e118422344fd89fa14a42df44fd89320e7c1e184fd030a05ec1eb86790c6a18f431f824106e113f624c839f07860f5c33c879709fa05fc33f83710ced13f631883710c490e8620a83a08963227c0a287c085f3281c17c4413825e04a420943fd87fa104e384878911ed0f8e20988e70fee068445d43d1860e0f421b8c36907c5061e27e8185030d05b6186808d077a07440e381ef02da0dc4005851b09611e5e12086928f1306840d188bc8cf3188c313817f0cf11e0e20b84788efb07441de448b891604bc095872e8917238c094878285fb122c17e470987fa1ff2204c4090e111dee10a820f11851dde05a80f68eeb0d340f7471d8f2a068c38e4773804a0874107803913f11db637e87c5041e1f1a3b4ca8f09651d9e3f38703041e1f6229bc791134a08244da430980660c220d4c4d5035113b605a8536861313b4184476380561294539451180560004252c4a502191266288876302a2050c3b3811d025212623b3c6630ec605ec1eb863889331d3c24c874082db0204285805b02da12c23b1c6950cf718a40bf83d70cf50c1e183871f033a1d92393c7270e35088627982208ea300bc0864727833a1d8a29ec0bd14490e8616784470a7a0e822dfc3d70a3d061e31381870b49147e29c851f0c5e16fc0be867c8bbf0f5c53445a18b42177a390c79703421ec238ac28903e91c360d087ec8e13234c3f981a1116d01f602e807c8e0b05ec0c2862306d218fa2d1c66302ee1a9229cc539030e05ec0c285a28def23940a987b68a230dfc28846f5885e138a374c6230d3b195c0bb869c8c4705ec0c286368b6b083c3d9454b81ae0702288c6230a96144418681ef140a1ba41a6822b0b6a142432b46e98a22152c50281ef014a1ba42da84990bab05bc07b45b58b6a04bc2ea88f48dd3188c33146e18e42049439946238a0214440c2817b0a960c340f783d70c6e0d34370454b8a22188c2a546e1845614262da8509028e226c10788928c47061c0bd83d70b89177e44e81450f7d17560a3889a8b6b1cd42d7c1470e4516860a981470f590f46183873682df03d41e8816e8b171dec3c982070ee1154606b80cf03a5152e1eb85398bc205e435245378366066a297c6570306175a294c24d140912062408415087d1446288837f0d3214a40f7862f06161a241b787330246149444445298d3218bc2df868906de0114399452588f60f94292811a8a3f147c0bf81890b5d14461bf85108a4b002c28545118a0214441ee87330a4a07bc05286850a52232401a850b01ed14a6104822b119d149628883dd0e660c2c1eb81171112048c28fc5a10302188a288c50111ea1cd4097862704561422280c51107be1402288c8f507c22392287c28913f5142e02c80e50101142647a84e70e6914061ee88e289fb189c0c485b489eb00e453d43d1836e01841e844f1836e04f2273c20f11a1138e244807489bf065c0d980f68993083c10a899283df023c053407583de0bf2038c42f0885000603a800100e1076e50581da87c7121c21783e3088612fe2a18536896302340b744ab8c5e18c41b48626894303d40534007800e07aa24cc30d061612621b9c18106e512660b481190026041a023c025008d0af619782bc892f292c52443a189060e82071c0fb01c50e1607d8384892700ac543430986720c2221cc14d08710876012821c888f03ec500415b82b628fa12ec32b04b910e60288389026910de1a7835108fd069e21781a68837016c02b817287f30c64188837684170fe410b820b0ee90fe64d9820d0f1100fe01f80f687d30fa412182410bc10fa62ef82450dd1) (ReplayFast.packedGroup 6 0x1664161844b05de07540f281e703d2031c27082a90532163a063c4870a26006c29040878b26165400b80870b1a166400b83210622078c0f481d105ce109c3c14087858a163200dc42f0b01005e2cc829d0b1e005c1508594802f006c2c380170486157a00bc4890b0e038452785190782031c00b808703a215a2043c0fd00d2021c26c40e18036005c3ce85610f32156c07081c70ab906be1e583f0818f1e5c2ba401b8542031c2c48799018e005c3ce832100360c4418f8319070a073c2b782a108e6071c2b6859d0afe066c2c280c5089604cc0d784dd0a860afc1b78572818f005c3ce8385039e071c0e881d9091210b4178875d0ad6158c2b38565018e112c09981af09b611dc1e1857a8ebb160c2c980e1859203822bdc1e503ce1d720ecc1d503b215ea3cec2df04b11e660e880168f2f073c00b47918fda204c0cf881a8adf0c4418c837c802f0e1418883210846006c00b831903ca04640cc837d0a7611842b7425184a20fca3aec08f0479154e3ae815e81530ce40544545804a0ccc4fa810c81c71214071451786720432289c3c509b30e142be41db83b6012a11ac1e503ce0f2c125823485b70b6c12c441991e606744c4425983ce07a412c43d788921512168c7e50f1e02644ba40bd817a1064168438587ae07940f3809504790b8e04a855281c3030c07d8489070a145c28985150a86136447e82e301c20684523478d93f603aa3c4c0d502e51dee0048a308eeb0fa432847738aa206ec509476b87e60fd41a98a268ed311940d54071885e01c23b1c64b01de196a3aec1c3027d151616780fb0a891cae1cd81b9027d04463958110871b0e341c7847e8dfb0c2c53b45ab861a29d209ac74508fd044e31f81810b55000e0a38002805b00b40f5400382c60e2408980030269099e13382e880bf0e4c02f44d782b228f20bac18507e9017e10c813900be05d2131c26303e90bee07d82c905f510c64a4819d105d044608888cc80d7064c51984d708610136111806b009a15322abc11b143600f40b9453f825a1dca21cc1630871135618b830f06f9028e18783b8810f05e404380a2817f122405f443f834222ca0d2c1931232249c0a8843f03491236232847e81e7017c079447d855a06520d4c26d0d7d04c61b5813082231cac4be819d108d03b619586fc80eb0c54186837680e312241b7811100e201d429f80ed035101460818051091909e613c883d04ee20da13cc28304f2261222ec769021903be0c9842f0892117426a84d901dd035604a835e81a303ec2ab401d81aa034400e4299846a11f414c445381ae27ba228c45108a60c8a11cc3cb04711d5e1a884330645017601a805d00f51d5618a83ba8e9f106427c450784de15221dac33915290bf6010804885230bf4283829087630ec41da404d80ca0132258c4b1029e050c3e54747801e2a4a3a0c6f902311cae3a081a3033e20c2394c92b125e083c3a344718e521dec23847298e661ca4103872a8e8b06e451a47418fe2068445a4401879a279c20081708e7f0c54186837c8e7b280c0cb44af895e106420a86ce8e77055c03f44078816101c23f470d86861312200c09102790aae155824b13ed0aae1e682ab04960fd21ffc40107fe11fa155c3cd06760fbc1808a23055605c233ec24b0a4d10fe3868890849f093c502435b86b611fa21dc43f087519d612280f0887719ac20c867487cf0da41e283e70875100e2018194897f19f44d343e7897e0f9a39cc96d12a209e441547178252124a341c38702a2296a2acc5590fa103c60bd80f08bbf16843414331873e0cc2249c33309250d661ac85de8e07197431186be8d07223c38b87c302921f4a2e3c8f50b8e1f9a33ec9d504f221e2240c4810cfa2002240c27705061fe2136c683090209b2105c20b138a26b4107877e8dc31c0c370812d023e24422dfc359022d14ee2df853a8e2f223c0a587c28e131d7c09688b08bab17540a681550e451bde37b891311ea047c3c846f78dee1cd409087408def04b437b4705842a08244db47038e7a1cc4090878c8dc323c409388868c4b23a43fd827b11e516fe2df86250dc11bf619a88f68def222c09388f48d3b1a74387871704ee1c7a34ec69d050609e43c5469d8ee209ec3b5467d84f223ba29dc53b0eba19f4392453b8d3a14ec43f469d825a047c47f468384da09ec141894e8cff003c54b467d825a048439c467b918a1fc413d88cc8cf31c940a587448cdb259c0a5892085ef03ec17b463b8c761d644b28215129918ee31d8211042e1d5231dc75d04262542023c037008d18d631a875d0eae081c3aa463592b2083c10a894a8c5f0a64151462386de0db437745d58dfa052c37d45c7829224fa1a4c70306921cd22e1c15502c90cc619888ca8b47254c4ad82090ebd14ce37b81510fbe053c37b452f915205543e7451f87b61b1a28ec5a10a3d13f648d814b1145134e452814b123902de05b826a899721a413b884286130ce418444818a3a209a1e7c1490ec5099e0688266835b08fc1fb41a7872e04fc1e7805f01ed03be0d380ef035911be16f846e88bf0b74265445d8a7e1202220c00b14cd0ae615c80d8887b0b3c22f441190e223c40ce8986879f01841e742c182ba07ba133c26705810f5645f87fe857f10441fe4237811e08da133c2bf04ce0baa1e7c397027d015e02c805701ed)) (q (ReplayFast.packedGroup 6 0x5040c280f7018206ec21b847f086a0bdc14e85fa86f7050419a43718246201a19ac33b0e7e0df41c283be811302240554331890e110a162c33506720cc447c41a5867a0ffc21141338266069215cc6770b41078e204811107a213d40ecc409022208241e84175871a0eea09cc33b06f5046e22a854a8217015c040408787fe28e202dc08700b605040c283f080b7021c0858371020a016c0a0846503a201fc1d781c70272060c08d82f1058a11b40c2817508fe101c1e18013002a00fc11282b88217021c0a0818507ea042c0ec846a82f3078c1c6410b80b60dc40a081ab078e042c09b8343098a0cac005838d023214ec0bc81e30235042e0a0805b06e206141e384750216016c1b8814100e61d1c0e283ab07a60ff41e8812f02f10f1e0db83930cee03da076c0ed0221042e08584b1082a12621e1c2f1040610cc16243ad880e28721d0c6b508621ab21b8c24f010d086629d8650810f016c29c81ef00b614e404380350282142c0a78a0483730b243514143807e080a043c05b0a72016c0a186e9010e28140a081c703a2291433f822b01b21134178818783c611fa0a1ca05014a054c0a1814103a5050e02d86e9010e0d7c29d8a05038a08fc126814282f71be408a41438cc605ec31f85f10c7a0e8432040d9829e015c06c408780b611c41e1814302b6021a0a8c37102a216ba0b6c46708fd053e05280f6828b19dc18a874080b7016c2a6411b887a053c0a283c70896083c391410b82160f1c09786fb028a1c8a048c17102e600f4228405f807a046a02dc05b13fa017c4048187012210a4518405b9462059c02d814102a62914228415381ca03da048c497075a0244107876702a21eca048c14f02a6125c27383ac80bf05041c9809108ca071c10c8013080207c40b6847f0782017a048c141036e02440e981b907ca28c2048c1b7038a086404880f688031004228ca1f0235112e3d9814511250f560ce81a3125109fe13f88c70502233213fc27f050623ca0a3c147050209fc4d481511199051e0a383d513b5112613f8270887f09c41418478887b1db40a183c70b6a1bea218c0ef0da5102e2f485e70b9e03bc2e943f9862a0f9a103c207108a1c6c104884e840f0fe410a82070e210fe6387820f107d0be62bc82f887330e6423f43eb8542094a1e1c47102a20f0a1f3c31d08690f56141828113410f4e08883d1042a0ff21e3c89b028a1ef21e2c3ff08d5070623f81c1140610d20dbc1b700c20862003c12f000d0f0e29b84c90ede081c3bc40878e520f0c04387488787081c104874c87830d7408d43b58e7e04f21d9c73511ca085c47a43b18fda227c0d0889086570d0c1df40078656001a0bcc5a502f218da1bdc75506ed09661bd8258873b0e743df83270f790e7619683330fcd0e5e45989e312f50e46299852f12cd0e16232843687030e1c53e437b834610c20a3c151028e22621adc4d312b50c0e4568923029625ca04ec14f013a0c0c1ad433786660cdc43d409d813a00ac252824886b702740298a65049300ac1244221870e08820dfc857034623520a4c35b037e1f640a48934837f052c0aa87c4827f06fc09f436f889a03621b2c43706f90d6e3d988d1029a224a188c21302520c421abc357025204ac3c9427d86b21e241af427186b609c4437827d108109c61388273108d0d6e2658874811b023407b8555036e018410c813d0e7e20221abc8b312f204b43b04349896a124453f432382aa0c22025c025006e047c02540db89de13fc06d432182a204a42a2431f86aa0dea163c667058e197a167c2c90dda1b94165861a85930b2431082c70c310b2616482cf0dcd0c6e18e830f077509161ea81a30a0908c619e8364820b041412282308633080c10242ef8f5e1f340cf87d4846314ec2b84107905e20740cf87ee81930324075406580ca0e7408340bd889202f200bc39106860d4c262800b001a080c111823105de005c23f431182a20c22178c35706b5005e00b845085df005c3ab401d802e0072064c01701910b9e00b83b085b7005c1c04089802e0222162c01707650afe00b8a208553005c191429985322792152c7210f8105a60b4815f0a390a660a781510fd1096621f88a0848b0c4c18d837c83d303ec0f440e381f6038a121c44d08dd079e01983b482d705ac0f342378066145a11ac40b08f903b619c80ec818f0a3452e405b80b6031a0f4c4850879079e1cb83c6830f05040c340c3825a0f4a05ec0c30179079645881a31059078e14b820283b7051c15241d987d60ffa0eac9690277209407ec1a31151038619d83b8818f055c3a240c58baa0d22043c2151265006e01381da802f1e642b4801b018a031c2ca8017010e1632063c29f01c2031c0f281e7046a08dc2cb855f0b0e16640f48369048a0fe44e240e18b32005c0f181e9047e0934063858d0b1e157c1c282350afa165c1fc85870302121c1b483e7133a09f417f89d0818f005c063858c8037006c0f381e90b06114c2c940c793be006c0f381e908a6160a043c53d0b31006e2cc801b01de160200dc59b003607a409d85690036096416182db0b32021c2ca848901f6243c28a88fd0a49021e00b858c8037031c11f859308960bbc04381d50b3209341c282350afa165c2c3855f078a060424383690036140a063c0870602021c06382350b2d031e00b858d0b26) (ReplayFast.packedGroup 6 0x12844fe817a82970a840a581cf047e0abe0e18442829707bc01a810a828f171c0a3814b0b8d0aa63c9871b03461cca13dc97b128e068441640cb819627841fc83c8817f02fc302423b868208ea108c70b04221d820bac35d086a05d20b8c38d0551017e484805f02e108ee18d8426817f1a043488697017e1a3a0edc62d0c620bd431941d7822e16fc50981d6824b048c0ed4003824a000a0a2c0f50289076e1ee81da800f009c00341a7834e240210cc20f135d08460d1872483c7106443a403d88520b8c01e41a79006068c43f418f8a6a01d20aec96b105209ec4ba4115834e08f2089c1b507c501d616080748117068c103407580ea022c0ac815d0a9a18ec08981cf031e10540f1811482bb022c0ae8635146e073c051811308d6115420a818f8776190433981810b590576045815d061e0d0411681c303360f4a0aec1cf0dfa028c1dc838d052e10d208ac2af022a084410987928117022c03ac1cf00e902f6091811d0e5d022e0ae81cf017a27f40458218817b08ec15081cf0386073405e8425095e03e61ab88f7031e1cda05ec5a50cae196c2fb864b0ca6120c07c80bc848f038405083d084770e7c0ae81cf039a08ec4fe80ad094208fc0bd853b08e508ee0ac834d047e091c2a6853b06be05ec2df823a869b07340e181cf073e0d6c239834d05f2111c12986d709160dac4b244138a76110a1b8c41301c109b613683710d3911b6236882888e7196c32c8655088e17da238c2ff04e111b638c80990f4d022e053808b08d9078e0518a3881db03b40f1446f852602e2236c6fd0231119e24588a912ca04b43ac44518f26047c48a444f825a04843a141158ee2085c4d3403d86be04542df803d0479091e2d28657048e19521f4c3e90d8a1b1a157c9cd133208543c24235846a11440de82af016d0e9e1a5845c85d7033c15d40b5822e05ec05a8a1e824f1cdc47b8127111907fe44681ff11a50aa617882a881cf039c17541eb83d60e9a1b7c117143e113c08b811502f6287c009801506dd09de25f8a2910d609dc42244558b161c144ca820f134d114e0e2840c88a303d40de44318862189a074c29d01d108ee07a823a800f085400340698bf201a42d34395872a2492225c24f0b4d07ae27481ea83d3198433385f903d21932224c05700f5101e2038194888719342fc8667095a198221fc00b040510f61b686988867185c03485dc8863169403485f682870d4c0a1414d912e1ee40a688ec88470d542ab43d588fe0bc421a419b8eee066a1d8c79107aa0ec2206c40d04051086240867a881f123c0ff440d94260bc2073c0e701ed0bde185890685ab190c3b1865884e30bdc138828105a910260ce81a312091006313868b06d61a221ffc7f511ba068445c40d3880a034c0cb43f3905625e40d08944872f0e5c311866306d219921f8c55912e10f261ca8222878f06c42ef439980ca070c5364395872a0e62120c6510cc6090433041e583ca25ea1dfc8a70346208a083c107115d096602d83be820f20ac0d1897881c30964083407580ea03821e1c54d14320b8a1dfc5b70c52062434a43af865a1442089c3af02250eee1dd817f0312172a1ddc5ed02fa1aa21d7c3af02fe06242e443af8d4e05f42f54113822619c21d5c17d03121a921cbc6510d920dac3634175868205d21aec30b0ea9028e18e80a2860720ac457819d12890a6614c8396831b016c181416780b606320a2c1670289062e02d818a8323016c0c841b5881a06d20f3c05b03cd02d620680b4836f05640db41d786ba11fa05fc1d7017d0e8602d87ef105a05543cd438f8882057a1c2c9551146068c40f42d584ea11244cf40d38362057a00cc01901a60b521bdc6670c8a1934077866483b700dc1a581da869b0d34309435b87421b521a6c60f0c2a03bc30542f98db2184c25686b685ef11e421f899b04e10b961e685be836b06d40cb42cd904a068c4b442c988fe06d41d542ad855a0b92161c489082e134448742b9943e045a0dec2f10285007600e82ba816b06f405a819a84a317e4166865c83730ffc210418392d220940d089428297052c0aa87c682ef016c3364151868a13120a3c7bd029a226a046c05b06b6168c04682090cf103a61a88434812b11941c783be811b13f402dc17700b60dfc02d81410e7e02342d0813301ee025433b408d811a016c0a0873f012a03dc0998908811b016c0a08185145a06e4046818301d20d4c21b81d9036a1cf2074c05b0282061439f834d1436054416182f9011a060c51681b904a201fc07481c5028e1cf41e481d9053a050a128c0e500fd06e62a781a50333118c21b413380c213c2046c05b06fe04cc0a0808c8267016c1bd805b0e7e04cc0a082b9014d04ce02d837f02820234099817786f6016a099c141030a0fcc05280f701ca05040c283f300b60944052873f069a286c0a882c309aa28b411f83610cfe06640bb81c70372193c31e866f02661922161c1290a1106e60a0818504a20fcc11f805b145a02940bb81c709aa19fc0cc873f069a019c1b080f701820364226843708fe153c20782c305ee17c42fa85fd026617ca0bbc05b09aa050433f81990e7e0d340a88a1b03a6046c164866105d205dc0dc83ae8593016c26a81410cfe06640e9811b05d206140d2815100ce0b241d782f9028e0e121d7c1290246221a1c2c05b09aa)))) (q (q (ReplayFast.packedGroup 6 0x21e2027c71f105e02642254027804e093c400882f0e3e028409485a4804f084c38f4007804e001a024c6dd0d721abc03586da808f00d403e403b858e1982017ca0309bd00b619d836480572254127802d11f600ac496874b0076030449c820f005d00ee01688fb005e00ac496802d11f6093c04b80390182011c49c402f84fa24c2015c02f00561d2c1848129123d00be3a5824f042a00ba019c05b02520c22016c74b005a00ec0198025006e025c08f8049093a12d40f3891e8077093c01d8939067a0ddc1a98931041200ca016c02d1275011e01580c280770854019c0c7125900be1bf8938805b068c40a402b80b6247a00bc765005a241401b88c1023e00044c1801712fa084c19c801a802f141c4a4802d120a230402d811d002e02a44be40178056005c4c0833f005a2414460811d0002260c134809d0fad005e01689050eca00044c180a1067e230408e82690fae041400b898d07be0104249402b918220f40178001130600b4482897f0076252408e876501420834024840f093500064a488c1005a241408e8001146218e2000c8c100022634199802d120a047402d802b0fae124c25c84b7094e14b4019898107020922019c02d120a058c4948161073100ae016890502c624a40b0802b1302055c032402b80022634015898b1182042c460805b043a1d92015c765145a25f4015897f04120352015c8c1005a2414516897d03ce12dc2968001131a0ccc02d8225130227b40c08046800300b44828001005605840b1815b125100ae01689050eca00dc02783ef06762304015897d00660ce408e805b08ba0d1c1bb404f918200b4482802b12fa262c3b2834b03ce12d424884b3097a0ce408e805b042a09541b98264805704dc000c8c10fae00ac0168905023a016c072800112fa0ce40f383cf097224a4253806f009e28c426b400181ca2304015802d120a047402d834301661d9429a883d131200dc14280df130a0ebc00081e1015e262c251805107de24a40ac81f0805b2524078802d0fae039604c8764805b2524016898b01ca0f744c680f107b2025c08b813700e9045e3be807e81cb00b44c588c1129204ac072897d00b608dc25c84eb04ba1d92072c117131a03c44a487650132039208bc8c1005a262c4a4805b022e25fc0768764822f04cc4c081170ec904ce0788949044a260c050876481e303c43b24117918200b44c5894900b60874085c4b70a5a1a0a078c8c1005a262c4a4805b0a7e25fc10e84b7099a04ac1af8161031500b6016897d067e288a020c4b7099a0642016c94900821f5c3b28099118204a402d8339046e12e424f84a709d603c40168983021608944bf410b8072082417e402d842600b2078c7d7118209244c040418eca252402080d5918204a402d8a2d061225f2020c0f112fe01041e0835f01aa0d640b9841b02ae04d2078c209145a25f2076c32d025a08741078348800f08541ee832700b6001c18281ea81cb04dc3eb40e3845a054a02fc33500bd02f637c81fc80bf14ec02f8145036e03da02fc53b077a06140d5805f0179037618a839300bd036602d8628812306dc04840d787120e1c49b40c9820a003c00a8747019103460f981f5061610fa062c2970379030619f831e810700ac53180c08103020404140c18056043205dca15017502fe4a28753025a2282002c787000a1c0205ec1170ed20ae205dc7af0dfe04b43e840a792aa1d8410a89788117022c22a407187fa0f7405d403d807a01c40f74081817a15da031c3330b86124a030c2f104050166031808108fd015e030847f073604fa01ec03d00ae0164052c1cf0849015e1d480f500ae1ddc01e81c30211015e02c8a0d049a0a8c2508067014e0304127837f007a073c159805704e20a4c1b884610149029e07a805913f6029a02bc37f0e060ff201ec03d14090136127837e807b093402681ef029e015c1278059148a0dfc0a380bf007a14ea05fc6310c5617bc161862c809b09340f7814f00ae093c0338059148a042c01a837f017e00f6214803d0782013415a862e817f0a8c02d80c10a76194431a8293017e0e5c39c40bf8cd219ac2fd82510912034205dc245131a23e40ce887a814b195432d80e30bed023e16288ca811b02fc3494081856e088a03bc6870d361acc36680f10da101660f7805900e303941d4405987520a740f78059049e01dc03a826f012e06dc1bc837f06ba023c522854d0232080c29d80ec80b3016450281cf03de055c12780a5047e070c15080f706fe1534157853b007a0ae415b81d680b3016407a83a880b307bc038805901ed01c614e80f700e204cc0b58315063a10d409a4071853a01dc0f780f706f202ac11f824f06fe0a84040800b001e004428d816f0a76035c0e980d9018a0b7c226841f083a0b6c1ea847f085619441bf853b011a081c0a38071017618b431880dd09c5035e06b81c705d20b3c0c681da810302040f7414789561004222843c818b090c2a840718bfe17bc30186070c1201c430040bb8dc212ac208408f863605d2044c147018a083c0a4407782960bd403b8269061e023c521819a80ef052c17a828504d20c4c194807701ca02ec044432982960bd4052815285eb052c14484a101d50b060bd88f5065e23da0bdc32d06520c9c47c414b940a0a34127814b06fe14ec0bd8269014a0c3c26f837082f7) (q (ReplayFast.packedGroup 6 0x714065802185c60082034c92507ce0e52024c0b7045e101a00dc01505fe0a7c150803d019e006c07b8049075a0734064404984520aea00dc47b044e117a00ac059148200fc14f82a1002a081403480ff03e9005600a805b039a1a1200ac001007e0a7c1508015018e100c10286c70d7e1b0436186c90e72095c1b3836b129e1d6c00d8956802b000414f82a103a2012405c826b032a003c00a8317014607d418c827b07e6147c0c14049807e0a840e8804900d30814131820a809312bc4b78263035100fe14f804900d2074416e803f08a50126034829f05ba032c034829f03a20b74066840d00161c5417f80f5054208d411c842506fe0e5c13b804880d30c0411680f706020a7c0e880cd019e103411582a1001607d405b8069037209c40244069860208ac14f81d1019a033c1878a1107a90106171804080cf06c439e406586660594086403982ba00e44138273000d018e47480df0ff1017e45881a312f500e60ae8275050225ba00dc03900350166000837e80af00f403f4055865a0e9a028c775088501360288001009a00f412c81c3039e015402b80ef0d7606242e840578bca062437840558d6206242e64051809a016c31481cf0386199c32280ef0c9901363328051009a178c0c480010ddd0146028805b00aa1a5c33286f3007a178c0c486ef079a0fd440482ab0386073411f839f0dd61af41eb861e80ab016c0e7869680a3000401e80510bc20eac331405180a200f42e281890c71014601e818102fe169a020ca6d022900c6219868c805f00d4224401f8716007a016c1df00a607ea00fc1df00aa28ba00cc52900f5005e1998040800300b40d78001067a00642318364800300640e781c7000203cc1da4001803207440e781c7005a27a41f6873d01c2005c22c824f07b2108c1d8807f003e001c000819d054a02641e8401f80b609141978389074a14ac29884c3099e00bc00f81a1033e1faa017c43902ce0474152401f9102102440240178032073c0e381d1005a093c11f83ed0e7a038402d86050b6617042d88193002e105c2dc82a1048616f42dd848914660bb417d4019803228b419f84d50e7e0df421b801f039a07143b9845701d60b840f9401f80a20fb40d28019067e0df421b81b501c2016c511873f145a00b42a4829d049628c40fb800d0aa61cac0e98773023603dc042808c803301441f681a5005a093c00f873d036a0dd40178a0306f227fc0e281c30362006421b800f00f2177c0e0824b0452099c14e82710d19007e02883ed034a038402d801f0852015c018805900bd00c602883ed003e0694070805707a210a41b080590061015e39f84d5085228c41a9802d049e0a740a18a5507aa10d402b81bb08ae1544067838e8063016c11f824f00620a7c03180450b72070c20540638b52191c334866b013e1bd202cc11104de00c4149842104da09e421d819d000d00c612582a2803f01441f681a503b2007c137805107da069408884af0002001c0ce827f09020bfc1518295055a11fa00fc05107da0694070805b047e00b412783d900c6135439f801f0d9610542ec86590d1605f40e181cd0d3e0be4155835a803f038402d8111011e0004003819d006223e40f6801f09ca0ffc24780e900b202f40ff406380a20fb40d280e100b6017e34386d10d9e1aac0e180ef0d6501464f4802d849e0f2c028805f07de135419d8a23005a1dac23581b508ca020407083d10a82048c09480a1111a176c20a85d880bf017c028c3cb049e01941f78063010e014432c865b05aa10540e281c300fe10c406c87d480a30f2c03283ef00c6021c03380d90386073439e83d308c214d4150805080cf038439e81b3036a0dd423f800f018a1c3431a40658796093c1fa84d5005a1dac23581b50a821694123811280c70f2c1db81c703a2093c03984690e7a017c06c82ef00d218a202fc53b05ca017c23281d106de02441f2405f8a760b941e2805f016a0dc202fc53b05ca10a412780dd146e0cac02f863500c6071403f80ba80c714ec2148a37078501460e9815907de08fc13e8412809f1894027880104ea23ba027c27305021fe2013c2970ef5008635f86a10dbe1774371868d0cea1ae2003c71f000e21e4013837e800f013c43d8021000d013e010802700ea013c06c882e809f200441781290e3d0086010833f004e07cc01e804f10ce0a841f4404f807a008419f81f3004e0faa010c0210e3d0106029849304420e1c0aa80830596018a019c32d09f613bc25d852b04360db44f64021905e00843d58879026e21ec1ee812f00b6009c40080ed10a6195c09b887b07ba085c433822510be0e1c1908800804321e402d8021013200cc42f805300de129c25c821d100100ce43c809900ce016c019822510a614fc4004033804e219c056821707c2175a013c71f105e00cc3d58099004e21ec1ec88010252010438b403380662002003c82f000e211a019c033108e014442f8a2d105e016c013871f07b2013a028c71f105e04a402d8027066e009408684b70a5a21ec1ec89ec809f21e41fb80ed009d00ce38f882f0252016c0138337004a043425b852d10f60f6418889ed10ce217c0198209009f08944294033905e00cc38f4027905e009c38f8123025e204443c8355144d009e02787ab100220bc02d871f026e211c013823710ce12e41f784eb04ba) (ReplayFast.packedGroup 6 0x11ac2d580a902820e441588176801b0a2c4b1400b801622a40ce80731285002e07e8968801301c40704005809a0cfc262800f06fa0d3c1a880c705920382001c03d13f60a844fd8285026e143c082803502a228b4001800500ba01fc220801d035e094c1f48467039e00ec328878104322722002c13703a206bc12983e908ce001401d8382800b0bac0e680468007002c00281370106000c0068009149a04ac38440098006020c00281370012002c00683f7048201ea006c3f711ea1cd41d988b10a0204bc32b400b804200141348325026e00d40418003018e089411680f70a1605040ab827d00160fec00688f50ffe1cd446d889d111602bc0118103003d003606380030106001409b8035045a03dc285814102ae09f400586f70e3a068c0128877105a2064014880e80171bdc3ca88f913ba25ec4a08917004a00a2004c00504d20c2c4fd829b0406024c009803502a60062002c0c700060034002828904c614d400d4005818e005c1a18535098a002c008802b005e00340028083005a0a7400486e100d2112a015c017068613140058011005600be2328061052e12340b883cb039e0c6a015c017068613140058083001a000c015802d005e0024293853b0cfa08940198a5105d607a2019c40d03920b3a017c01706861314005802d00560044063820105ce0f2c501804d01c100b637e8179077100ae00b8343098a00440058095077a0d8c0d582bf030d00a601b816300a90086026800d018e25bc010804d001a068c4134021809a0034455401b93ae23b40d1886c802f000c063804d03c90036149828501a1000e0638087000627ec131854903e60c2c0fa800b04060a4c00b8297001a0c34192839f00361ee446f8225045a08ac46a8021009e018c474804508b613e43718141029a072c09e401b818e021c001826303e60c2c0fa800b04060a4c03e80c7010e000c4fd82630a9207cc18581f50016080c149801700520894035801b037d008617f816d01cd006e0aa8aad00421afc01981a310d5005e47789d5138e1f8c3c5801b044a12cc26389bc8007031c0018017009a22ca00bc02b0512000c456808711c208b4398808311e2005c01a80e301ee142c0178157012e226413e8125110d00ae00b802b044a00b2015c003010e00ac02688a88057005c01a8269050a000c01f8325010609bc04381f901c608b407b80890a161cb446c88a7005e055c04b802b04fa0494441403f809a22aa001c017006a020c1448285010e031c01f8225045a038c07b850b005e05040ab809704fa000c021805313a21e1c4b5893d024a2432029c0d70a76116c0268065004a1d6a021c04d12dd000e00b8035010609a40638087007e08b407b850b02ae09f429d8141044a0c940218053000e1d4425984c3097a13bc0ee89c112be24ec001890a80a7010c00b8035010609a4063808704de00fc11680f70a16055c13e8141044a0c3c19281f90346022442d8713043a12cc0cf84c3097a13b4402881300062072021c0c7010e0a24041801704d200fc01a822d01ee142c0ab80e3005e09f404b830f0086068c43887191052205c092880a8087137c0f1403f809a0b32016c23302a602ac02e4017810e031c00b804d03a9005e00b802901060a24142826f010e031c112803f011a023c00380af01be0114175809100a60a9c03780db0b221b0c0aa84a3005a1cdc021806c812301344af408f809a09bc0fc832f01120efa046c39f03f20e7404687b501121f02046c04d0faa0e7c1ce81f90112068c046408988b60fec1c382a703ba13dc2778523092a143429582bd04c2096c16982d7074610b405880fb052100fe014803f03c20e7c04482c111e21fec39888f311ae02bc1fd838700a62ab427b849504be0a3c0048887020228ba044c0890f1e26fc4ec8aad09e6006a044c089092610a43704089896613bc5568088802f0a2414280c7002e21a44e981a311d1005e0638285010e005c03e822511aa26f40d1885680fb218446f81a3138d005e0638087050a020c03e806b011e237c3bf812d002d023e063826f050a0a24041807d00d6014c1c3839f02f600a404788ef00c6116c10f84fb09ee13bc254850d0a5601b416c809705e6094c1ec83a2811f013400b812d0eb502363d182250f41022604483830346089442c408991c2089446b40878106031c0268107009a020c1cf80c707b606b436382170421021636382170ec101f603e88ea81070cfc1a9837c80fb21ac0d189d480f7031c4e781a310c901e61998155010501de0da837907c901d61418950808b000430f86110c3a00f42cf804d06fe18342fc842f008a01d42a384c10262043c29d407586d20cc2039c049046101be06d84a314bd01ae3d287b903461f8a034c2d108da068c3dd8099115901260e38a588083251c458819d105900fe3d387bb03461f9201cc33d1445008619781550e9d006e0aa821c802b0744150829f007e005411f82ff00360124125802113f6031c0fa81f30a9214d43c6800d061a03d4066822305c608f40208069030a00e403b80890d1901a601f82a1002a0bfc010878d01ea03344fd801b03ea00340f9830d0446010429a815e8043073400a824b007a0a8414f801b009200fc0e8842508e201ac0e28021124a0c54034406b802a00f4150829f003601240e8842508e2092c17f803f01d6))) (q (q (ReplayFast.packedGroup 4 0x94005800300460a643ea897501be1d8407c821d00f212cc4af848f044a2a0c4ae40258002003400d897907b60212008c0010542004200fc0010021006e416801b12ee007402f401b803e1d7c41688b1034625ec02084050012006c10e83c7032d007e458882d03460104009897a803712e4275825d12a50056093844f003d0026026800100120054008400980b200ac0128029001a006c08483710012198a015c1c300ad004601e8010805300f45464025807a01fc0e1803d00fe029401e807f0e7611040e7854d003a0bdc01e82a10002046429d8050804700f4538401b801a06ba008c3e90021004e1468012802f0da41b68664801b00f4011800d0542005c000823b03a214d409c804d003601fc026870300621f42011c023004a0a8400640258002063a011c001077900863f7812d10550036000803d0019006601e8018803f1144093401d8a9e066417b401b86fe0e5c4bc80751055003612983e90019006600a807e802f0edc0c74013868a28ea008c2530015003e0ce870a801b0134005c00b027625a414388a9104a067421280491285002e006813b12d20a34137800b08ce003a005c00b104900360ea801112c2209413a800c80230044040803908cd0046412800f068a22a40ce8a3b1285003e4a688a9104a06744a184050092) (ReplayFast.packedGroup 3 0x844010801e800f0044011800d000e022c00a835f036a05a4013847e802b022c0128215005202a400c81a3002900a6137846f04ed009615480250152005409081a30e0d0096137846f0d39008e0268384803f0c8c3cd40198ffa203408f871a802f0044026860500460fc2008c05b0022003402d801b002e0e842ef814102d603cc033801f03420a64504809b0849005e0a08019002d007e02d88a102aa1f3200bc05b003d000600b80010cc5008e0008146801700041cb40038346000a003c00106fe0e1408382150421000e02c8003014e03e4006801b1166255419180090fa9000e0028001001a006c4598979000e)) (q (ReplayFast.packedGroup 2 0x6003801d000204a409580028003001c00e8001000a02fc096800e800f00040708129060d001600080e1003a0c0a001c7270003000c0098011000600140268211020e04b410e84b9093e01dc000804b034d000e00480030516007420284ed01d6003406980168007002402c8023001a001c026801b0006) (ReplayFast.packedGroup 0 0x59009a002c4578001002218a40e781c306f5)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14859 : (runProg 6 (evenMask 217) (s14859,get4 s14859 0) p14859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h76 h82 h88 h90 h92 h94 h96 h100 h102 h103 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u92 (R u76 Z601 76) 92) 108)
  have u74 := (R u108 (R u92 (R u76 Z607 76) 92) 108)
  have u80 := (R u108 (R u92 (R u76 Z610 76) 92) 108)
  have u68 := (R u108 (R u92 (R u76 Z611 76) 92) 108)
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u84 := (R u96 (R u92 (R u76 Z1437 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u128 := (R u96 (R u94 (R u92 Z1645 92) 94) 96)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u111 := (R u127 (R u103 (R u79 Z2447 79) 103) 127)
  have good : Claims4 f s14859 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z7052 u74 74) u82 82),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u103 Z1808 103),(R u113 Z2943 113),(R Z5075 u91 91)⟩,⟨⟨(R Z298 u102 102),(R Z7175 u82 82),(R Z298 u102 102),(R Z298 u102 102)⟩,Z2155,(R u63 Z3265 63),(R (R (R Z5343 u38 38) u91 91) u102 102)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z7319 u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R (R (R Z2504 u80 80) u111 111) u128 128),Z3701,(R Z6727 u68 68)⟩,⟨⟨Z1192,Z7611,Z1192,Z1192⟩,(R (R (R Z2699 u84 84) u100 100) u124 124),(R (R (R Z4436 u38 38) u91 91) u102 102),(R Z6865 u68 68)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z7086 u74 74) u88 88),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1896 u38 38),(R Z3012 u124 124),(R (R Z5164 u38 38) u102 102)⟩,⟨⟨Z372,(R (R Z7202 u82 82) u88 88),Z372,Z372⟩,(R u108 (R u76 Z2281 76) 108),Z3359,(R (R Z5474 u38 38) u102 102)⟩,⟨⟨Z974,(R Z7404 u88 88),Z974,Z974⟩,(R u113 Z2537 113),Z3769,(R (R Z6748 u68 68) u82 82)⟩,⟨⟨(R u26 Z1298 26),Z7764,(R u26 Z1298 26),(R u26 Z1298 26)⟩,Z2768,(R Z4768 u84 84),(R Z6893 u74 74)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7131 u74 74),(R u65 Z130 65),(R u65 Z130 65)⟩,Z2047,(R (R Z3095 u28 28) u44 44),(R Z5221 u84 84)⟩,⟨⟨Z618,(R Z7226 u82 82),Z618,Z618⟩,(R Z2347 u111 111),Z3515,(R (R (R Z5755 u38 38) u100 100) u102 102)⟩,⟨⟨Z1076,Z7488,Z1076,Z1076⟩,(R u113 Z2572 113),Z3859,(R Z6777 u68 68)⟩,⟨⟨(R Z1499 u95 95),Z7816,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R Z2805 u102 102),(R Z4797 u124 124),(R Z6916 u82 82)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z7152 u74 74),(R u65 Z237 65),(R u65 Z237 65)⟩,Z2108,(R Z3203 u30 30),(R (R (R Z5281 u38 38) u84 84) u102 102)⟩,⟨⟨(R Z694 u30 30),(R Z7274 u82 82),(R Z694 u30 30),(R Z694 u30 30)⟩,Z2381,Z3613,(R (R (R Z5800 u38 38) u102 102) u124 124)⟩,⟨⟨Z1129,(R Z7546 u88 88),Z1129,Z1129⟩,Z2647,Z4032,(R (R Z6805 u68 68) u88 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z2878,(R (R Z4873 u38 38) u102 102),Z7021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z7062 u74 74),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1822,(R u113 Z2953 113),(R Z5086 u124 124)⟩,⟨⟨(R u79 Z328 79),(R Z7185 u82 82),(R u79 Z328 79),(R u79 Z328 79)⟩,(R u108 Z2173 108),(R u63 Z3270 63),(R Z5379 u100 100)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z7361,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u49 Z2524 49),Z3739,(R (R Z6733 u68 68) u74 74)⟩,⟨⟨Z1201,Z7629,Z1201,Z1201⟩,(R u49 Z2707 49),(R Z4576 u100 100),(R Z6871 u68 68)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7091 u74 74) u88 88),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u103 Z2007 103),(R (R Z3017 u90 90) u124 124),(R (R (R Z5199 u38 38) u84 84) u102 102)⟩,⟨⟨(R (R Z401 u68 68) u80 80),(R (R Z7208 u82 82) u88 88),(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,Z2318,Z3380,Z5507⟩,⟨⟨Z982,Z7422,Z982,Z982⟩,(R u49 Z2543 49),Z3799,(R (R Z6754 u68 68) u82 82)⟩,⟨⟨(R Z1366 u28 28),Z7768,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R Z2777 u38 38),(R Z4777 u84 84),(R Z6899 u74 74)⟩⟩,⟨⟨⟨Z164,(R Z7137 u74 74),Z164,Z164⟩,(R (R Z2053 u38 38) u39 39),(R u63 Z3128 63),(R (R Z5243 u84 84) u91 91)⟩,⟨⟨(R u79 Z645 79),(R Z7254 u82 82),(R u79 Z645 79),(R u79 Z645 79)⟩,Z2352,Z3525,(R (R (R (R Z5759 u38 38) u100 100) u102 102) u124 124)⟩,⟨⟨Z1082,(R Z7500 u88 88),Z1082,Z1082⟩,(R u49 Z2597 49),Z3866,(R Z6784 u68 68)⟩,⟨⟨(R u94 Z1534 94),Z7827,(R u94 Z1534 94),(R u94 Z1534 94)⟩,(R u127 Z2837 127),(R Z4811 u124 124),Z6944⟩⟩,⟨⟨⟨Z261,(R Z7159 u74 74),Z261,Z261⟩,Z2130,(R u94 Z3221 94),(R Z5294 u84 84)⟩,⟨⟨(R u94 Z717 94),(R Z7279 u82 82),(R u94 Z717 94),(R u94 Z717 94)⟩,(R Z2398 u102 102),Z3635,(R (R Z5811 u38 38) u102 102)⟩,⟨⟨Z1168,(R Z7551 u88 88),Z1168,Z1168⟩,Z2664,(R (R Z4156 u38 38) u102 102),(R Z6841 u68 68)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z2886,Z4888,Z7036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7067 u74 74),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1830,Z2965,(R (R (R Z5148 u38 38) u100 100) u102 102)⟩,⟨⟨(R u79 Z340 79),(R Z7189 u82 82),(R u79 Z340 79),(R u79 Z340 79)⟩,(R Z2214 u44 44),Z3320,(R (R Z5385 u38 38) u102 102)⟩,⟨⟨Z922,Z7392,Z922,Z922⟩,(R u113 Z2528 113),Z3756,(R (R Z6739 u68 68) u74 74)⟩,⟨⟨(R Z1208 u32 32),Z7738,(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R u113 Z2732 113),(R (R Z4601 u38 38) u102 102),(R Z6881 u68 68)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7097 u74 74),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u103 Z2015 103),(R u63 Z3037 63),(R (R Z5206 u84 84) u124 124)⟩,⟨⟨(R u1 Z421 1),(R (R Z7213 u82 82) u88 88),(R u1 Z421 1),(R u1 Z421 1)⟩,Z2330,Z3460,(R (R (R Z5622 u38 38) u91 91) u102 102)⟩,⟨⟨(R Z995 u28 28),Z7453,(R Z995 u28 28),(R Z995 u28 28)⟩,(R u49 Z2547 49),Z3817,(R (R Z6760 u68 68) u82 82)⟩,⟨⟨(R u94 Z1478 94),Z7779,(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2783,(R Z4786 u91 91),(R Z6904 u82 82)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7143 u74 74),(R u1 Z200 1),(R u1 Z200 1)⟩,Z2076,(R u127 Z3162 127),(R (R (R (R Z5268 u38 38) u84 84) u100 100) u102 102)⟩,⟨⟨(R u79 Z657 79),(R Z7263 u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,Z2367,Z3563,(R Z5773 u100 100)⟩,⟨⟨Z1089,(R Z7528 u88 88),Z1089,Z1089⟩,(R u113 Z2622 113),Z3879,(R Z6792 u68 68)⟩,⟨⟨(R u96 (R u94 Z1542 94) 96),Z7837,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,(R u127 Z2847 127),(R (R Z4840 u38 38) u102 102),(R Z6956 u88 88)⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z7167 u74 74),(R Z271 u38 38),(R Z271 u38 38)⟩,Z2141,(R u63 Z3232 63),(R (R Z5310 u84 84) u124 124)⟩,⟨⟨(R u15 Z732 15),(R Z7287 u82 82),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u63 (R u15 Z2420 15) 63),Z3651,(R (R Z5815 u38 38) u102 102)⟩,⟨⟨(R (R Z1177 u88 88) u95 95),(R Z7561 u88 88),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,Z2669,(R (R (R Z4218 u38 38) u84 84) u102 102),(R Z6847 u68 68)⟩,⟨Z1758,(R (R Z2907 u88 88) u128 128),(R Z5058 u84 84),(R (R Z7043 u74 74) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7080 u74 74),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1871,(R u26 Z2984 26),(R (R Z5160 u38 38) u102 102)⟩,⟨⟨Z365,(R Z7198 u82 82),Z365,Z365⟩,(R (R Z2241 u75 75) u111 111),Z3326,(R Z5415 u124 124)⟩,⟨⟨(R Z966 u84 84),(R Z7398 u88 88),(R Z966 u84 84),(R Z966 u84 84)⟩,(R u113 Z2532 113),Z3761,(R (R Z6744 u68 68) u74 74)⟩,⟨⟨(R (R Z1285 u90 90) u91 91),Z7753,(R (R Z1285 u90 90) u91 91),(R (R Z1285 u90 90) u91 91)⟩,(R u113 Z2743 113),(R (R (R Z4616 u38 38) u102 102) u124 124),(R Z6886 u74 74)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7104 u74 74),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R u103 Z2027 103) u111 111),Z3082,(R (R (R Z5213 u38 38) u84 84) u102 102)⟩,⟨⟨(R u65 Z452 65),(R Z7219 u82 82),(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z2342 u111 111),Z3495,(R (R Z5673 u38 38) u102 102)⟩,⟨⟨Z1071,Z7465,Z1071,Z1071⟩,(R u49 Z2551 49),Z3830,(R (R Z6765 u68 68) u88 88)⟩,⟨⟨(R u94 Z1482 94),Z7796,(R u94 Z1482 94),(R u94 Z1482 94)⟩,(R Z2800 u102 102),Z4792,(R Z6911 u82 82)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z7148 u74 74),(R u65 Z225 65),(R u65 Z225 65)⟩,Z2102,Z3177,(R (R (R Z5275 u84 84) u100 100) u124 124)⟩,⟨⟨Z669,(R Z7269 u82 82),Z669,Z669⟩,(R Z2374 u38 38),Z3589,(R (R Z5788 u100 100) u124 124)⟩,⟨⟨(R u94 Z1111 94),(R Z7536 u88 88),(R u94 Z1111 94),(R u94 Z1111 94)⟩,(R u113 Z2633 113),Z3885,(R (R Z6799 u68 68) u88 88)⟩,⟨⟨(R u63 (R u15 Z1573 15) 63),Z7850,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2859,(R (R Z4866 u100 100) u124 124),Z7007⟩⟩,⟨⟨⟨Z294,(R Z7171 u74 74),Z294,Z294⟩,Z2145,(R u127 Z3253 127),(R Z5317 u100 100)⟩,⟨⟨(R u15 Z760 15),(R Z7292 u82 82),(R u15 Z760 15),(R u15 Z760 15)⟩,(R Z2477 u44 44),Z3668,(R (R Z6713 u68 68) u74 74)⟩,⟨⟨Z1185,(R Z7565 u88 88),Z1185,Z1185⟩,(R (R Z2695 u84 84) u124 124),Z4300,(R Z6854 u68 68)⟩,⟨Z1765,Z2912,(R (R (R Z5064 u38 38) u84 84) u102 102),(R (R Z7047 u74 74) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z7054 u74 74) u88 88),(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1815 u100 100),(R u113 Z2946 113),(R Z5078 u100 100)⟩,⟨⟨(R Z299 u102 102),(R Z7180 u82 82),(R Z299 u102 102),(R Z299 u102 102)⟩,Z2156,(R u63 Z3266 63),(R Z5349 u91 91)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z7329,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u49 Z2510 49),Z3703,(R Z6729 u68 68)⟩,⟨⟨Z1194,Z7617,Z1194,Z1194⟩,Z2700,(R (R Z4480 u38 38) u102 102),(R Z6866 u68 68)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z7087 u74 74) u88 88),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1922 u102 102),(R (R Z3013 u90 90) u124 124),(R Z5193 u84 84)⟩,⟨⟨Z377,(R (R Z7205 u82 82) u88 88),Z377,Z377⟩,(R (R u108 (R Z2289 u100 100) 108) u124 124),Z3372,(R (R Z5477 u38 38) u102 102)⟩,⟨⟨Z976,(R Z7407 u88 88),Z976,Z976⟩,(R u113 Z2540 113),Z3773,(R (R Z6749 u68 68) u82 82)⟩,⟨⟨(R u26 Z1308 26),Z7765,(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R Z2774 u38 38),(R Z4769 u84 84),(R Z6894 u74 74)⟩⟩,⟨⟨⟨Z148,(R Z7133 u74 74),Z148,Z148⟩,Z2048,(R (R Z3096 u28 28) u44 44),(R (R (R Z5237 u84 84) u91 91) u100 100)⟩,⟨⟨(R u15 Z621 15),(R Z7248 u82 82),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2348,Z3517,(R (R (R Z5756 u38 38) u100 100) u102 102)⟩,⟨⟨Z1077,(R Z7494 u88 88),Z1077,Z1077⟩,(R u113 Z2573 113),Z3860,(R Z6778 u68 68)⟩,⟨⟨(R u96 (R u94 Z1528 94) 96),Z7817,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,Z2806,(R Z4803 u100 100),(R Z6932 u88 88)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z7154 u74 74),(R u65 Z238 65),(R u65 Z238 65)⟩,Z2109,(R u94 Z3210 94),(R (R (R Z5282 u38 38) u84 84) u102 102)⟩,⟨⟨(R Z695 u30 30),(R Z7275 u82 82),(R Z695 u30 30),(R Z695 u30 30)⟩,Z2384,Z3620,(R (R Z5801 u38 38) u102 102)⟩,⟨⟨Z1130,(R Z7548 u88 88),Z1130,Z1130⟩,Z2653,Z4128,(R Z6815 u68 68)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z2880,(R (R (R Z4874 u38 38) u102 102) u124 124),Z7026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7064 u74 74),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1824,(R u113 Z2955 113),(R (R Z5117 u91 91) u100 100)⟩,⟨⟨(R u79 Z331 79),(R Z7186 u82 82),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u108 Z2174 108),(R u63 Z3272 63),(R (R Z5380 u100 100) u124 124)⟩,⟨⟨(R u26 Z875 26),Z7376,(R u26 Z875 26),(R u26 Z875 26)⟩,(R u113 Z2525 113),Z3745,(R (R (R Z6734 u68 68) u74 74) u88 88)⟩,⟨⟨(R Z1203 u32 32),Z7631,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u49 Z2719 49),(R (R Z4593 u38 38) u102 102),(R Z6873 u68 68)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z7092 u74 74) u88 88),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u103 Z2009 103),Z3018,(R Z5201 u84 84)⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),(R (R Z7209 u82 82) u88 88),(R (R (R Z404 u68 68) u80 80) u88 88),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,Z2319,Z3395,(R (R Z5610 u91 91) u100 100)⟩,⟨⟨Z983,Z7444,Z983,Z983⟩,(R u49 Z2544 49),Z3810,(R (R Z6755 u68 68) u82 82)⟩,⟨⟨Z1447,Z7775,Z1447,Z1447⟩,(R Z2778 u38 38),(R (R Z4782 u84 84) u124 124),(R Z6900 u74 74)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z7138 u74 74),(R Z165 u12 12),(R Z165 u12 12)⟩,(R u103 Z2064 103),(R u63 Z3140 63),(R (R Z5248 u84 84) u100 100)⟩,⟨⟨(R u79 Z646 79),(R Z7255 u82 82),(R u79 Z646 79),(R u79 Z646 79)⟩,Z2358,Z3536,(R (R (R Z5760 u38 38) u100 100) u102 102)⟩,⟨⟨Z1083,(R Z7522 u88 88),Z1083,Z1083⟩,(R u49 Z2598 49),Z3868,(R Z6785 u68 68)⟩,⟨⟨(R u94 Z1536 94),Z7829,(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u127 (R u103 Z2840 103) 127),Z4812,Z6945⟩⟩,⟨⟨⟨Z268,(R Z7160 u74 74),Z268,Z268⟩,Z2131,(R u94 Z3222 94),(R (R Z5296 u84 84) u124 124)⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z7280 u82 82),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,(R Z2400 u102 102),Z3639,(R (R (R Z5812 u38 38) u102 102) u124 124)⟩,⟨⟨Z1171,(R Z7553 u88 88),Z1171,Z1171⟩,Z2665,Z4172,(R Z6842 u68 68)⟩,⟨(R Z1735 u38 38),Z2888,(R Z4901 u124 124),(R (R Z7037 u74 74) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7069 u74 74),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1831,Z2977,(R (R Z5155 u100 100) u124 124)⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R Z7193 u82 82),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,(R u108 Z2217 108),Z3321,(R (R Z5386 u38 38) u102 102)⟩,⟨⟨Z940,Z7395,Z940,Z940⟩,(R u113 Z2529 113),Z3758,(R (R Z6740 u68 68) u74 74)⟩,⟨⟨(R u26 Z1236 26),Z7739,(R u26 Z1236 26),(R u26 Z1236 26)⟩,(R u113 Z2733 113),(R (R Z4604 u38 38) u102 102),(R Z6882 u68 68)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7098 u74 74),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u103 Z2016 103),(R u127 Z3056 127),(R Z5207 u84 84)⟩,⟨⟨(R u1 Z426 1),(R (R Z7214 u82 82) u88 88),(R u1 Z426 1),(R u1 Z426 1)⟩,Z2331,Z3488,(R Z5665 u100 100)⟩,⟨⟨Z1025,Z7458,Z1025,Z1025⟩,(R u49 Z2548 49),Z3823,(R (R Z6761 u68 68) u82 82)⟩,⟨⟨(R u94 Z1479 94),Z7784,(R u94 Z1479 94),(R u94 Z1479 94)⟩,Z2790,Z4787,(R Z6908 u82 82)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z7144 u74 74),(R u1 Z201 1),(R u1 Z201 1)⟩,(R (R Z2082 u100 100) u102 102),(R u127 Z3164 127),(R (R Z5270 u84 84) u100 100)⟩,⟨⟨(R u79 Z658 79),(R Z7264 u82 82),(R u79 Z658 79),(R u79 Z658 79)⟩,(R Z2369 u38 38),Z3564,(R (R Z5784 u100 100) u124 124)⟩,⟨⟨Z1092,(R Z7529 u88 88),Z1092,Z1092⟩,(R u113 Z2623 113),Z3880,(R (R Z6793 u68 68) u88 88)⟩,⟨⟨(R u94 (R Z1551 u90 90) 94),Z7839,(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,(R u127 (R u103 Z2849 103) 127),Z4842,(R Z6957 u88 88)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z7168 u74 74),(R Z272 u38 38),(R Z272 u38 38)⟩,Z2142,(R u63 Z3233 63),(R Z5311 u84 84)⟩,⟨⟨(R u15 Z741 15),(R Z7289 u82 82),(R u15 Z741 15),(R u15 Z741 15)⟩,Z2454,Z3661,(R (R (R Z5816 u38 38) u102 102) u124 124)⟩,⟨⟨(R (R Z1179 u88 88) u95 95),(R Z7562 u88 88),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,Z2670,(R Z4240 u84 84),(R Z6849 u68 68)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z2909 u88 88) u128 128),(R (R Z5060 u84 84) u91 91),(R (R Z7044 u74 74) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7081 u74 74),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1892 u38 38) u39 39),Z2986,(R (R Z5161 u38 38) u102 102)⟩,⟨⟨Z366,(R Z7199 u82 82),Z366,Z366⟩,(R u108 Z2269 108),Z3351,(R Z5466 u100 100)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z7401 u88 88),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,(R u113 Z2533 113),Z3763,(R (R Z6745 u68 68) u74 74)⟩,⟨⟨(R Z1286 u90 90),Z7755,(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u113 Z2744 113),(R (R Z4620 u38 38) u102 102),(R (R Z6887 u74 74) u88 88)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z7105 u74 74),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R u103 Z2028 103) u111 111),(R Z3092 u44 44),(R Z5215 u84 84)⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R Z7220 u82 82),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,(R Z2343 u111 111),Z3496,(R (R Z5677 u38 38) u102 102)⟩,⟨⟨Z1072,Z7467,Z1072,Z1072⟩,(R u113 Z2568 113),Z3847,(R Z6772 u68 68)⟩,⟨⟨(R u94 Z1483 94),Z7802,(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R Z2802 u102 102),Z4794,(R Z6913 u82 82)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7149 u74 74),(R u65 Z226 65),(R u65 Z226 65)⟩,Z2104,Z3194,(R (R Z5276 u84 84) u100 100)⟩,⟨⟨Z671,(R Z7270 u82 82),Z671,Z671⟩,Z2377,Z3591,(R (R Z5796 u38 38) u102 102)⟩,⟨⟨Z1112,(R Z7537 u88 88),Z1112,Z1112⟩,(R u113 Z2634 113),Z3980,(R (R Z6800 u68 68) u88 88)⟩,⟨⟨(R u49 (R u1 Z1669 1) 49),Z7851,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2871,(R Z4867 u100 100),Z7008⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z7172 u74 74),(R Z295 u102 102),(R Z295 u102 102)⟩,Z2146,(R u127 Z3254 127),(R (R Z5318 u38 38) u102 102)⟩,⟨⟨(R u15 Z762 15),Z7299,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2478,Z3670,(R (R Z6714 u68 68) u82 82)⟩,⟨⟨Z1186,(R Z7566 u88 88),Z1186,Z1186⟩,(R (R Z2696 u84 84) u100 100),Z4324,(R Z6855 u68 68)⟩,⟨Z1773,(R u49 Z2920 49),(R Z5066 u84 84),(R (R Z7049 u74 74) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7055 u74 74),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1819,(R u113 Z2947 113),(R (R Z5079 u38 38) u102 102)⟩,⟨⟨Z300,(R Z7181 u82 82),Z300,Z300⟩,(R u108 Z2164 108),(R u63 Z3267 63),(R (R (R Z5373 u38 38) u100 100) u102 102)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z7331,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u49 Z2514 49),Z3706,(R (R (R Z6731 u68 68) u74 74) u82 82)⟩,⟨⟨Z1195,Z7622,Z1195,Z1195⟩,(R u49 Z2701 49),Z4500,(R Z6868 u68 68)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z7088 u74 74) u88 88),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u103 Z2004 103),(R (R Z3014 u90 90) u124 124),(R (R Z5195 u84 84) u91 91)⟩,⟨⟨Z383,(R (R Z7206 u82 82) u88 88),Z383,Z383⟩,Z2295,Z3375,(R (R Z5478 u38 38) u102 102)⟩,⟨⟨Z977,(R Z7409 u88 88),Z977,Z977⟩,Z2541,Z3793,(R (R (R Z6750 u68 68) u82 82) u88 88)⟩,⟨⟨(R (R (R u26 Z1310 26) u28 28) u30 30),Z7766,(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R (R u26 Z1310 26) u28 28) u30 30)⟩,Z2775,(R (R Z4774 u84 84) u100 100),(R Z6895 u74 74)⟩⟩,⟨⟨⟨Z160,(R Z7134 u74 74),Z160,Z160⟩,Z2049,(R (R Z3097 u28 28) u44 44),(R (R (R (R Z5238 u38 38) u84 84) u91 91) u102 102)⟩,⟨⟨(R u15 Z622 15),(R Z7251 u82 82),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2349,Z3521,(R (R (R Z5757 u38 38) u100 100) u102 102)⟩,⟨⟨Z1079,(R Z7498 u88 88),Z1079,Z1079⟩,(R u113 Z2575 113),Z3861,(R (R Z6779 u68 68) u88 88)⟩,⟨⟨(R u96 (R u94 Z1529 94) 96),Z7820,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,(R u63 Z2815 63),(R (R Z4804 u38 38) u102 102),Z6937⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z7156 u74 74),(R u65 Z239 65),(R u65 Z239 65)⟩,Z2115,(R u94 Z3212 94),(R (R (R (R Z5283 u38 38) u84 84) u102 102) u124 124)⟩,⟨⟨(R u94 Z705 94),(R Z7276 u82 82),(R u94 Z705 94),(R u94 Z705 94)⟩,(R Z2395 u102 102),Z3632,(R (R Z5807 u38 38) u102 102)⟩,⟨⟨Z1153,(R Z7549 u88 88),Z1153,Z1153⟩,Z2655,Z4132,(R Z6817 u68 68)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z2883,(R (R Z4875 u38 38) u102 102),Z7033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z7065 u74 74),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1825,(R u113 Z2956 113),(R (R (R Z5118 u38 38) u91 91) u102 102)⟩,⟨⟨(R u79 Z334 79),(R Z7187 u82 82),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u108 Z2176 108),Z3317,(R (R Z5383 u38 38) u102 102)⟩,⟨⟨Z887,Z7384,Z887,Z887⟩,(R u113 Z2526 113),Z3746,(R (R Z6735 u68 68) u74 74)⟩,⟨⟨(R Z1204 u32 32),Z7632,(R Z1204 u32 32),(R Z1204 u32 32)⟩,(R u113 Z2727 113),(R (R Z4596 u38 38) u102 102),(R Z6878 u68 68)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z7093 u74 74) u88 88),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u103 Z2010 103),(R u63 Z3024 63),(R Z5204 u84 84)⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),(R (R Z7211 u82 82) u88 88),(R (R (R Z405 u68 68) u80 80) u88 88),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,Z2327,Z3452,(R (R Z5613 u91 91) u100 100)⟩,⟨⟨Z986,Z7445,Z986,Z986⟩,(R u49 Z2545 49),Z3813,(R (R Z6756 u68 68) u82 82)⟩,⟨⟨(R Z1470 u30 30),Z7776,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R Z2779 u38 38),(R Z4783 u84 84),(R Z6902 u82 82)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z7141 u74 74),(R Z167 u12 12),(R Z167 u12 12)⟩,(R u103 Z2065 103),(R u127 Z3153 127),(R (R (R Z5249 u38 38) u84 84) u102 102)⟩,⟨⟨(R u79 Z647 79),(R Z7256 u82 82),(R u79 Z647 79),(R u79 Z647 79)⟩,Z2361,Z3547,(R Z5771 u100 100)⟩,⟨⟨Z1086,(R Z7524 u88 88),Z1086,Z1086⟩,(R u49 Z2610 49),Z3874,(R Z6790 u68 68)⟩,⟨⟨(R u96 (R u94 Z1540 94) 96),Z7831,(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,(R u127 Z2841 127),(R (R (R Z4829 u38 38) u91 91) u102 102),(R Z6946 u88 88)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z7161 u74 74),(R Z269 u38 38),(R Z269 u38 38)⟩,Z2133,(R u94 Z3223 94),(R Z5297 u84 84)⟩,⟨⟨(R u15 Z727 15),(R Z7281 u82 82),(R u15 Z727 15),(R u15 Z727 15)⟩,(R u63 (R u15 Z2411 15) 63),Z3641,(R (R Z5813 u38 38) u102 102)⟩,⟨⟨Z1174,(R Z7554 u88 88),Z1174,Z1174⟩,Z2666,Z4176,(R Z6845 u68 68)⟩,⟨Z1736,Z2891,Z4902,(R (R Z7038 u74 74) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7074 u74 74),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1834,(R u26 Z2978 26),(R Z5156 u100 100)⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R Z7194 u82 82),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,(R u108 Z2218 108),Z3324,(R (R Z5387 u38 38) u102 102)⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z7396,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,(R u113 Z2530 113),Z3759,(R (R Z6741 u68 68) u74 74)⟩,⟨⟨(R (R Z1282 u90 90) u91 91),Z7740,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R u113 Z2738 113),(R (R Z4608 u38 38) u102 102),(R Z6883 u68 68)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7100 u74 74),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u103 Z2024 103) u111 111),(R (R Z3068 u91 91) u124 124),(R (R Z5209 u84 84) u91 91)⟩,⟨⟨(R u65 Z449 65),(R Z7217 u82 82),(R u65 Z449 65),(R u65 Z449 65)⟩,Z2339,Z3489,(R Z5668 u100 100)⟩,⟨⟨Z1046,Z7459,Z1046,Z1046⟩,(R u49 Z2549 49),Z3826,(R (R Z6762 u68 68) u82 82)⟩,⟨⟨(R u94 Z1480 94),Z7794,(R u94 Z1480 94),(R u94 Z1480 94)⟩,Z2792,(R Z4789 u100 100),(R Z6909 u82 82)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z7145 u74 74),(R u1 Z213 1),(R u1 Z213 1)⟩,Z2083,(R u127 Z3166 127),(R (R Z5273 u84 84) u100 100)⟩,⟨⟨(R u79 Z659 79),(R Z7266 u82 82),(R u79 Z659 79),(R u79 Z659 79)⟩,(R Z2370 u38 38),Z3572,(R Z5785 u100 100)⟩,⟨⟨Z1095,(R Z7530 u88 88),Z1095,Z1095⟩,(R u113 Z2624 113),Z3881,(R (R Z6796 u68 68) u88 88)⟩,⟨⟨(R u63 (R u15 Z1569 15) 63),Z7841,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z2850 127),(R (R (R Z4859 u38 38) u100 100) u102 102),(R Z6958 u88 88)⟩⟩,⟨⟨⟨(R Z273 u38 38),(R Z7169 u74 74),(R Z273 u38 38),(R Z273 u38 38)⟩,Z2143,(R u63 Z3237 63),(R (R Z5312 u84 84) u124 124)⟩,⟨⟨(R u79 Z748 79),(R Z7290 u82 82),(R u79 Z748 79),(R u79 Z748 79)⟩,(R Z2475 u44 44),Z3665,(R Z6137 u74 74)⟩,⟨⟨(R (R Z1180 u88 88) u95 95),(R Z7563 u88 88),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,Z2673,(R (R Z4280 u38 38) u102 102),(R Z6850 u68 68)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z2910 u88 88) u128 128),(R Z5061 u84 84),(R (R Z7045 u74 74) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z7082 u74 74) u88 88),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R Z1893 u38 38) u39 39),Z2997,(R (R Z5162 u38 38) u102 102)⟩,⟨⟨Z369,(R Z7200 u82 82),Z369,Z369⟩,(R u108 (R u76 Z2272 76) 108),Z3352,(R Z5470 u100 100)⟩,⟨⟨Z971,(R Z7402 u88 88),Z971,Z971⟩,(R u113 Z2534 113),Z3764,(R (R Z6746 u68 68) u74 74)⟩,⟨⟨(R u26 Z1296 26),Z7756,(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u113 Z2745 113),Z4696,(R Z6888 u74 74)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7106 u74 74),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R u103 Z2029 103) u111 111),(R Z3093 u28 28),(R Z5218 u84 84)⟩,⟨⟨(R u26 Z478 26),(R Z7224 u82 82),(R u26 Z478 26),(R u26 Z478 26)⟩,(R Z2344 u111 111),Z3498,(R (R (R Z5678 u38 38) u102 102) u124 124)⟩,⟨⟨Z1074,Z7475,Z1074,Z1074⟩,(R u113 Z2569 113),Z3854,(R Z6775 u68 68)⟩,⟨⟨Z1492,Z7807,Z1492,Z1492⟩,(R Z2803 u102 102),Z4795,(R Z6914 u82 82)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7150 u74 74),(R u65 Z227 65),(R u65 Z227 65)⟩,Z2105,(R Z3200 u30 30),(R (R (R Z5278 u38 38) u84 84) u102 102)⟩,⟨⟨Z684,(R Z7271 u82 82),Z684,Z684⟩,Z2378,Z3593,(R (R Z5797 u38 38) u102 102)⟩,⟨⟨(R u94 Z1122 94),(R Z7538 u88 88),(R u94 Z1122 94),(R u94 Z1122 94)⟩,(R u113 Z2635 113),Z4004,(R (R Z6803 u68 68) u88 88)⟩,⟨⟨(R u49 (R u1 Z1675 1) 49),Z7852,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2872,(R (R Z4869 u38 38) u102 102),Z7015⟩⟩,⟨⟨⟨(R Z296 u102 102),(R Z7173 u82 82),(R Z296 u102 102),(R Z296 u102 102)⟩,Z2153,(R u127 Z3257 127),Z5324⟩,⟨⟨(R u15 Z767 15),(R Z7313 u88 88),(R u15 Z767 15),(R u15 Z767 15)⟩,(R Z2479 u44 44),Z3694,(R Z6716 u68 68)⟩,⟨⟨Z1188,Z7596,Z1188,Z1188⟩,(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R Z4336 u38 38) u102 102),(R Z6862 u68 68)⟩,⟨Z1774,(R u49 Z2932 49),(R (R Z5071 u84 84) u124 124),(R (R Z7050 u74 74) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z7058 u74 74),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1821,(R u113 Z2952 113),Z5084⟩,⟨⟨(R u15 Z308 15),(R Z7184 u82 82),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u108 Z2165 108),(R u63 Z3269 63),(R Z5375 u100 100)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z7356,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u49 Z2518 49),Z3719,(R (R Z6732 u68 68) u74 74)⟩,⟨⟨Z1198,Z7627,Z1198,Z1198⟩,(R u49 Z2706 49),(R (R (R Z4556 u38 38) u100 100) u102 102),(R Z6870 u68 68)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z7089 u74 74) u88 88),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u103 Z2006 103),(R (R Z3015 u90 90) u124 124),(R (R Z5198 u84 84) u100 100)⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R (R Z7207 u82 82) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,Z2300,Z3378,(R Z5506 u124 124)⟩,⟨⟨Z980,Z7421,Z980,Z980⟩,(R u49 Z2542 49),Z3794,(R (R Z6751 u68 68) u82 82)⟩,⟨⟨(R Z1364 u28 28),Z7767,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2776 u38 38),(R (R (R Z4775 u38 38) u84 84) u102 102),(R Z6897 u74 74)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z7136 u74 74),(R Z162 u12 12),(R Z162 u12 12)⟩,Z2050,Z3124,(R (R Z5240 u84 84) u91 91)⟩,⟨⟨(R u15 Z634 15),(R Z7253 u82 82),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2351,Z3524,(R (R (R Z5758 u38 38) u100 100) u102 102)⟩,⟨⟨Z1080,(R Z7499 u88 88),Z1080,Z1080⟩,Z2594,Z3864,(R Z6783 u68 68)⟩,⟨⟨(R u96 (R u94 Z1530 94) 96),Z7822,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,(R u127 Z2834 127),Z4806,Z6943⟩⟩,⟨⟨⟨Z247,(R Z7157 u74 74),Z247,Z247⟩,Z2116,(R u94 Z3213 94),(R (R (R Z5284 u38 38) u84 84) u102 102)⟩,⟨⟨(R u94 Z707 94),(R Z7277 u82 82),(R u94 Z707 94),(R u94 Z707 94)⟩,(R Z2396 u102 102),Z3633,(R (R Z5810 u38 38) u102 102)⟩,⟨⟨Z1167,(R Z7550 u88 88),Z1167,Z1167⟩,Z2658,Z4144,(R Z6839 u68 68)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z2884,(R Z4887 u124 124),Z7034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7066 u74 74),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1828,(R u113 Z2958 113),(R Z5128 u100 100)⟩,⟨⟨(R u103 (R u79 Z335 79) 103),(R (R Z7188 u82 82) u88 88),(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,Z2189,Z3318,(R (R Z5384 u38 38) u102 102)⟩,⟨⟨Z917,Z7387,Z917,Z917⟩,(R u113 Z2527 113),Z3747,(R (R Z6738 u68 68) u74 74)⟩,⟨⟨Z1205,Z7734,Z1205,Z1205⟩,(R u113 Z2731 113),(R (R Z4600 u38 38) u102 102),(R Z6880 u68 68)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z7094 u74 74) u88 88),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u103 Z2013 103),(R u63 Z3025 63),(R Z5205 u84 84)⟩,⟨⟨(R u1 Z415 1),(R (R Z7212 u82 82) u88 88),(R u1 Z415 1),(R u1 Z415 1)⟩,Z2328,Z3458,(R (R (R Z5618 u38 38) u91 91) u102 102)⟩,⟨⟨Z989,Z7450,Z989,Z989⟩,(R u49 Z2546 49),Z3816,(R (R Z6757 u68 68) u82 82)⟩,⟨⟨(R Z1471 u30 30),Z7778,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2781,Z4784,(R (R Z6903 u82 82) u88 88)⟩⟩,⟨⟨⟨Z194,(R Z7142 u74 74),Z194,Z194⟩,(R u103 Z2066 103),(R u127 Z3154 127),(R Z5254 u84 84)⟩,⟨⟨(R u79 Z648 79),(R Z7262 u82 82),(R u79 Z648 79),(R u79 Z648 79)⟩,Z2364,Z3551,(R (R Z5772 u100 100) u124 124)⟩,⟨⟨Z1088,(R Z7525 u88 88),Z1088,Z1088⟩,(R u113 Z2621 113),Z3875,(R Z6791 u68 68)⟩,⟨⟨(R u96 (R u94 Z1541 94) 96),Z7832,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,(R u127 (R u103 Z2846 103) 127),(R Z4831 u91 91),(R Z6952 u88 88)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z7162 u74 74),(R Z270 u38 38),(R Z270 u38 38)⟩,Z2136,(R Z3224 u128 128),(R (R Z5308 u84 84) u124 124)⟩,⟨⟨(R u15 Z731 15),(R Z7282 u82 82),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u63 (R u15 Z2417 15) 63),Z3642,(R (R (R Z5814 u38 38) u102 102) u124 124)⟩,⟨⟨(R (R Z1176 u88 88) u95 95),(R Z7556 u88 88),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,Z2667,(R (R Z4216 u84 84) u100 100),(R Z6846 u68 68)⟩,⟨(R Z1737 u38 38),Z2897,(R Z5057 u84 84),(R (R (R Z7039 u74 74) u82 82) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7078 u74 74),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1837,(R u26 Z2981 26),(R (R Z5158 u38 38) u102 102)⟩,⟨⟨Z353,(R Z7196 u82 82),Z353,Z353⟩,(R u108 Z2223 108),Z3325,(R (R (R Z5388 u38 38) u102 102) u124 124)⟩,⟨⟨(R (R Z965 u84 84) u91 91),Z7397,(R (R Z965 u84 84) u91 91),(R (R Z965 u84 84) u91 91)⟩,(R u113 Z2531 113),Z3760,(R (R Z6742 u68 68) u74 74)⟩,⟨⟨(R (R Z1283 u90 90) u91 91),Z7751,(R (R Z1283 u90 90) u91 91),(R (R Z1283 u90 90) u91 91)⟩,(R u113 Z2739 113),(R (R Z4612 u38 38) u102 102),(R (R Z6884 u74 74) u82 82)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7101 u74 74),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R u103 Z2025 103) u111 111),Z3073,(R (R Z5212 u84 84) u100 100)⟩,⟨⟨(R u65 Z450 65),(R Z7218 u82 82),(R u65 Z450 65),(R u65 Z450 65)⟩,Z2341,Z3491,(R (R Z5670 u100 100) u124 124)⟩,⟨⟨Z1048,Z7462,Z1048,Z1048⟩,(R u49 Z2550 49),Z3828,(R (R Z6763 u68 68) u82 82)⟩,⟨⟨(R u94 Z1481 94),Z7795,(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2794,(R (R Z4790 u38 38) u102 102),(R Z6910 u82 82)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7146 u74 74),(R u65 Z221 65),(R u65 Z221 65)⟩,Z2084,Z3175,(R (R Z5274 u84 84) u100 100)⟩,⟨⟨(R u79 Z660 79),(R Z7268 u82 82),(R u79 Z660 79),(R u79 Z660 79)⟩,(R Z2373 u38 38),Z3575,(R Z5787 u100 100)⟩,⟨⟨(R u94 Z1110 94),(R Z7533 u88 88),(R u94 Z1110 94),(R u94 Z1110 94)⟩,(R u113 Z2632 113),Z3882,(R (R Z6797 u68 68) u88 88)⟩,⟨⟨(R u63 (R u15 Z1572 15) 63),Z7842,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 (R u103 Z2852 103) 127),(R Z4865 u100 100),Z6970⟩⟩,⟨⟨⟨Z284,(R Z7170 u74 74),Z284,Z284⟩,Z2144,(R u63 Z3247 63),(R Z5314 u91 91)⟩,⟨⟨(R (R (R (R u79 (R Z757 u75 75) 79) u80 80) u95 95) u111 111),(R Z7291 u82 82),(R (R (R (R u79 (R Z757 u75 75) 79) u80 80) u95 95) u111 111),(R (R (R (R u79 (R Z757 u75 75) 79) u80 80) u95 95) u111 111)⟩,(R Z2476 u44 44),Z3666,(R Z6139 u74 74)⟩,⟨⟨Z1183,(R Z7564 u88 88),Z1183,Z1183⟩,(R (R Z2694 u100 100) u124 124),Z4298,(R Z6853 u68 68)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z2911 u88 88) u128 128),(R (R Z5063 u84 84) u100 100),(R (R Z7046 u74 74) u82 82)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z7085 u74 74) u88 88),Z35,Z35⟩,(R (R Z1894 u38 38) u39 39),Z3008,(R (R (R Z5163 u38 38) u102 102) u124 124)⟩,⟨⟨Z370,(R Z7201 u82 82),Z370,Z370⟩,(R u108 (R u76 Z2275 76) 108),Z3357,(R (R Z5471 u100 100) u124 124)⟩,⟨⟨Z973,(R Z7403 u88 88),Z973,Z973⟩,(R u113 Z2535 113),Z3765,(R (R Z6747 u68 68) u74 74)⟩,⟨⟨(R u26 Z1297 26),Z7758,(R u26 Z1297 26),(R u26 Z1297 26)⟩,Z2753,(R (R Z4759 u38 38) u102 102),(R Z6892 u74 74)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7128 u74 74),(R u65 Z127 65),(R u65 Z127 65)⟩,Z2030,(R (R Z3094 u28 28) u44 44),(R (R Z5220 u84 84) u124 124)⟩,⟨⟨(R u15 Z531 15),(R Z7225 u82 82),(R u15 Z531 15),(R u15 Z531 15)⟩,(R Z2345 u111 111),Z3501,(R (R (R Z5754 u38 38) u100 100) u102 102)⟩,⟨⟨Z1075,Z7486,Z1075,Z1075⟩,(R u113 Z2570 113),Z3858,(R Z6776 u68 68)⟩,⟨⟨Z1493,Z7814,Z1493,Z1493⟩,(R Z2804 u102 102),Z4796,(R Z6915 u82 82)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7151 u74 74),(R u65 Z232 65),(R u65 Z232 65)⟩,Z2107,(R Z3201 u30 30),(R (R (R Z5280 u38 38) u84 84) u102 102)⟩,⟨⟨Z689,(R Z7272 u82 82),Z689,Z689⟩,Z2380,Z3596,(R (R Z5799 u38 38) u102 102)⟩,⟨⟨(R (R Z1125 u82 82) u88 88),(R Z7545 u88 88),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,(R u113 Z2636 113),(R (R Z4016 u38 38) u102 102),(R (R Z6804 u68 68) u88 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z2875,(R (R Z4872 u38 38) u102 102),Z7020⟩⟩,⟨⟨⟨(R Z297 u102 102),(R (R Z7174 u82 82) u88 88),(R Z297 u102 102),(R Z297 u102 102)⟩,Z2154,(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R Z5325 u124 124)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z7317 u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u108 Z2491 108),Z3697,(R (R Z6717 u68 68) u88 88)⟩,⟨⟨Z1189,Z7604,Z1189,Z1189⟩,(R (R (R Z2698 u84 84) u100 100) u124 124),Z4356,(R Z6863 u68 68)⟩,⟨(R Z1788 u39 39),(R u113 Z2940 113),Z5073,(R (R Z7051 u74 74) u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14859 ok14859)
