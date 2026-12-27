import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s33723 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3522871) (lf 155659) (lf 155659)) (node (lf 12953329809) (lf 927853684363739212) (lf 12953329809) (lf 12953329809)) (node (lf 1044953874094915720) (lf 9150449853951027707962) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16846250155) (lf 7969876236634862157862) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033517067) (lf 3342697) (lf 5033517067) (lf 5033517067)) (node (lf 12953444497) (lf 8855274904083629555728) (lf 12953444497) (lf 12953444497)) (node (lf 102158438020455122562727954) (lf 7305541231908302716936) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329169461) (lf 115460666966066) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161191059) (lf 837759151358033948) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 1116978477548601372) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626206978075) (lf 6789167508031340363788) (lf 67626206978075) (lf 67626206978075)) (node (lf 9187586568371679461560) (lf 884796) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12550643867) (lf 837768497676632116) (lf 12550643867) (lf 12550643867)) (node (lf 8389107765) (lf 7527082325669036064814) (lf 8389107765) (lf 8389107765)) (node (lf 1876163) (lf 8560090972305744085012) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 1098989367538319434) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 872488965) (lf 3195205) (lf 872488965) (lf 872488965)) (node (lf 1035923583015338118) (lf 1135020368882270286) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410282221707) (lf 1135012667535818816) (lf 120410282221707) (lf 120410282221707)) (node (lf 7449960495) (lf 1044926380263669798) (lf 7449960495) (lf 7449960495))) (node (node (lf 5167620109) (lf 3473785) (lf 5167620109) (lf 5167620109)) (node (lf 100617462112403) (lf 9298275985030361579536) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327135158341) (lf 6789167505832317108232) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135041812513980596) (lf 7969876246530466807864) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12147925139) (lf 1134996726765027356) (lf 12147925139) (lf 12147925139)) (node (lf 35737953542185) (lf 927840484519739432) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956382669815962) (lf 882782497342455820) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250203) (lf 7453376426261984362564) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280076) (lf 837769597188259894) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953526433) (lf 837768492375031860) (lf 12953526433) (lf 12953526433)) (node (lf 860261) (lf 81371108704276) (lf 860261) (lf 860261)) (node (lf 3195139) (lf 9002984000946279481426) (lf 3195139) (lf 3195139)))) (node (node (node (lf 882786900221427845) (lf 3408207) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 102816082649227) (lf 1135039058432458864) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132458639373) (lf 1135020364117213262) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657386792662171752) (lf 93465736609834) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1140973575) (lf 89619861667856) (lf 1140973575) (lf 1140973575)) (node (lf 64324987412501) (lf 7084360458003596869660) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 990866690986704904) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 8117513249515194957880) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642899) (lf 10939433000) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487979) (lf 1080966172666970152) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241755165) (lf 9002893890470824935436) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792886373586534460) (lf 8560235113882099269700) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270363) (lf 1135014320695902262) (lf 270363) (lf 270363)) (node (lf 11953868503918561476612) (lf 9150503893848021368884) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040927463) (lf 9932996628) (lf 16040927463) (lf 16040927463)) (lf 3178773))) (node (node (node (lf 22541129293831) (lf 3318163) (lf 22541129293831) (lf 22541129293831)) (node (lf 892989) (lf 1080943082922639376) (lf 892989) (lf 892989)) (node (lf 1504262753983479878) (lf 105014769451050) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 16443662515) (lf 828760191998033970) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224988445433233416) (lf 963877532305375248) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1098979476296319124) (lf 864776895999770652) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798002144061571270) (lf 8117513223126915891208) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775456473) (lf 107759387836476) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12416458889) (lf 864786796906020910) (lf 12416458889) (lf 12416458889)) (node (lf 4362575931) (lf 1117004865827602472) (lf 4362575931) (lf 4362575931)) (node (lf 1827035) (lf 972854492574449676) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 13288439878) (lf 2105591) (lf 2105591))) (node (node (lf 1237135) (lf 1135009371618508858) (lf 1237135) (lf 1237135)) (node (lf 14430036103) (lf 9150566944242804670516) (lf 14430036103) (lf 14430036103)) (node (lf 13282196226605860028456) (lf 801731997163995174) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3162407)))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 1204357) (lf 1204357)) (node (lf 434217) (lf 963882483530252364) (lf 434217) (lf 434217)) (node (lf 50033081294923) (lf 1080966172667183162) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584194661) (lf 891803992932794406) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624254603) (lf 3408241) (lf 13624254603) (lf 13624254603)) (node (lf 12886327440) (lf 7600977371862391160848) (lf 12886327440) (lf 12886327440)) (node (lf 1089990970954113218) (lf 7231790284410349322248) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434676557187076642734132) (lf 8117513246216660074546) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14161240211) (lf 918823944650850332) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 9298239962830412316700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696388745191374874) (lf 93467883945996) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 8389615707) (lf 1044950569250865212) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627467) (lf 918841538447507508) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 9297996778346138517550) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 7231952420594004721684) (lf 1892547) (lf 1892547)) (node (lf 1056881) (lf 134154512400466) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 1409392645) (lf 1409392645)) (node (lf 2751782921) (lf 131954482479188) (lf 2751782921) (lf 2751782921)) (node (lf 8043708269824413548682) (lf 9150512914241415659596) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194343) (lf 9002812842170206535722) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321394720901) (lf 3219847) (lf 86321394720901) (lf 86321394720901)) (node (lf 102816619585683) (lf 864776894657396764) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672078421) (lf 801715507710803976) (lf 64327672078421) (lf 64327672078421)) (node (lf 8121147447) (lf 8117459206319666413624) (lf 8121147447) (lf 8121147447))) (node (node (lf 12147925125) (lf 98966985670696) (lf 12147925125) (lf 12147925125)) (node (lf 106115288719541) (lf 1080962874132037672) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369947) (lf 945832893065166860) (lf 8389369947) (lf 8389369947)) (node (lf 2072701) (lf 111063828348996) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230805) (lf 918841538581725238) (lf 121506572230805) (lf 121506572230805)) (node (lf 565315) (lf 9297996781644673400884) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 7969876226739257507860) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 1098993765584830546) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4765048839) (lf 3539279) (lf 4765048839) (lf 4765048839)) (node (lf 837765199679471754) (lf 6641530507245635469328) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12249124504285601153036) (lf 1117024657037197396) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194345) (lf 891806191956049962) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956875) (lf 878300893047848976) (lf 9731956875) (lf 9731956875)) (node (lf 7852204085) (lf 8043591149838238384156) (lf 7852204085) (lf 7852204085)) (node (lf 12618104419557713788998) (lf 107761266884616) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 66528440295481) (lf 972878681830260792) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10134659209) (lf 119859854393384) (lf 10134659209) (lf 10134659209)) (node (lf 94905178124558541550665754) (lf 927847081589604392) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 111060070252556) (lf 68725718556701) (lf 68725718556701)) (node (lf 140754468946164) (lf 972885278900027460) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 221199) (lf 918841538850160698) (lf 221199) (lf 221199)) (node (lf 15369609413) (lf 8855364995867386429492) (lf 15369609413) (lf 15369609413)) (node (lf 16040911047) (lf 8560235087493820203028) (lf 16040911047) (lf 16040911047)) (lf 3391773))) (node (node (node (lf 9740061023700435124228) (lf 3473761) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11142112669538808283150) (lf 6862999522521609830416) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1071978770998051014) (lf 1826876) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315699) (lf 882803388063383602) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956877) (lf 1116982327450206224) (lf 9731956877) (lf 9731956877)) (node (lf 1499191) (lf 7600977378459460927516) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 8560280116893024223240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283609) (lf 945864778902454332) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 828750302433935496) (lf 95668451049518) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 33539064504349) (lf 117653516222504) (lf 33539064504349) (lf 33539064504349)) (node (lf 193520221224992) (lf 6567788569145960087572) (lf 193520221224992) (lf 193520221224992)) (node (lf 2056439) (lf 9003002008747719229510) (lf 2056439) (lf 2056439))) (node (node (lf 1318945) (lf 927847087293972544) (lf 1318945) (lf 1318945)) (node (lf 15637995717) (lf 9298276004821570879540) (lf 15637995717) (lf 15637995717)) (node (lf 136905372803301) (lf 8117396146029278461990) (lf 136905372803301) (lf 136905372803301)) (lf 3440943)))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (node (lf 56628540137479) (lf 1117004870861127756) (lf 56628540137479) (lf 56628540137479)) (node (lf 99740291233317385855918146) (lf 8043699256020504772672) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8389501005) (lf 127554489745446) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624369291) (lf 3539313) (lf 13624369291) (lf 13624369291)) (node (lf 131954281660560) (lf 9150503874056812068880) (lf 131954281660560) (lf 131954281660560)) (node (lf 8929206034056095482002) (lf 6272640657369000624136) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 12348522552) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 46731190509587) (lf 89620667334684) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653868811560468630) (lf 95663149137960) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139083) (lf 765688909715030028) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255266907) (lf 118754504278076) (lf 8255266907) (lf 8255266907))) (node (node (lf 1286173) (lf 981891933230809140) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 7084369478396991160372) (lf 1564859) (lf 1564859)) (node (lf 1925283) (lf 9002839851673342902292) (lf 1925283) (lf 1925283)) (node (lf 17249050865) (lf 134154915053656) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 4630683653) (lf 4630683653)) (node (lf 3825541129) (lf 1080981571400237142) (lf 3825541129) (lf 3825541129)) (node (lf 1679437) (lf 1117004865827668044) (lf 1679437) (lf 1679437)) (node (lf 16040943791) (lf 8560118005998136262698) (lf 16040943791) (lf 16040943791))) (node (node (lf 702640716170477700) (lf 3441021) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8929043885775664726162) (lf 981870486713860124) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610133) (lf 101164197019656) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130791) (lf 909828287046959160) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838659603) (lf 102265520603176) (lf 5838659603) (lf 5838659603)) (node (lf 136902151184567) (lf 918834384642424872) (lf 136902151184567) (lf 136902151184567)) (node (lf 51133398294557) (lf 76973062193164) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366077) (lf 9002920942854914785348) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506840682637) (lf 963877534855512118) (lf 121506840682637) (lf 121506840682637)) (node (lf 1614019) (lf 8043645206227906461748) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 9002893894868871446548) (lf 15638241477) (lf 15638241477)) (node (lf 3211529) (lf 1044956067077619804) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3408215) (lf 13355786375) (lf 13355786375)) (node (lf 8633913991695749628042) (lf 702640712344371216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121509793849485) (lf 105012488142856) (lf 121509793849485) (lf 121509793849485)) (node (lf 8255348851) (lf 127554758180906) (lf 8255348851) (lf 8255348851))) (node (node (lf 11745222795) (lf 878304191582781456) (lf 11745222795) (lf 11745222795)) (node (lf 7852171285) (lf 7527091322972686172188) (lf 7852171285) (lf 7852171285)) (node (lf 12618104419007622332438) (lf 9002893888271801679880) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 66527500640313) (lf 9003056044246666379320) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563860617) (lf 136352529055784) (lf 14563860617) (lf 14563860617)) (node (lf 138001260109979) (lf 1080969471201902632) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733389981) (lf 9002920912068589207564) (lf 121510733389981) (lf 121510733389981)) (node (lf 140754468896988) (lf 1044942872938086468) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 1319067) (lf 107214866645050) (lf 1319067) (lf 1319067)) (node (lf 56630687948871) (lf 981883680853753908) (lf 56630687948871) (lf 56630687948871)) (node (lf 15503777959) (lf 9002983966861419020308) (lf 15503777959) (lf 15503777959)) (lf 3359007))) (node (node (node (lf 9731907719) (lf 3162467) (lf 9731907719) (lf 9731907719)) (node (lf 11745452175) (lf 8043591143241168617488) (lf 11745452175) (lf 11745452175)) (node (lf 8781650092016033906830) (lf 884799) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867123) (lf 1044932977064640562) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1204243) (lf 89620666974236) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 8855355975473992138780) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901719) (lf 81373255860236) (lf 8120901719) (lf 8120901719)) (node (lf 136905641107641) (lf 1098987168514752572) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 972878685320429704) (lf 1080959579020197934) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 68723570860061) (lf 138546787287080) (lf 68723570860061) (lf 68723570860061)) (node (lf 843877) (lf 9002758786880050085908) (lf 843877) (lf 843877)) (node (lf 2023615) (lf 120959835799626) (lf 2023615) (lf 2023615))) (node (node (lf 4362346513) (lf 963877535526600768) (lf 4362346513) (lf 4362346513)) (node (lf 15637995657) (lf 7600977392753112088630) (lf 15637995657) (lf 15637995657)) (node (lf 1117024664621465828) (lf 11140562982) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3162419)))) (node (node (node (node (lf 1335435) (lf 3506497) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 981897981551394894) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416455883) (lf 963875879145603136) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211047) (lf 9002956955159259398182) (lf 7584211047) (lf 7584211047))) (node (node (lf 1946296333) (lf 3277175) (lf 1946296333) (lf 1946296333)) (node (lf 11289920813158069854226) (lf 9298122862643030704144) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 48933972369429) (lf 7969741112153366380552) (lf 48933972369429) (lf 48933972369429)) (node (lf 1135043461982863588) (lf 1098979471933276216) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10182981046450943836164) (lf 981891931620196380) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524279136309) (lf 819754091852234792) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675210) (lf 101164465455116) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599003) (lf 1098999263142838332) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569869) (lf 1116999922052169780) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601592) (lf 9150404814656219037748) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876069) (lf 945837291111677972) (lf 1876069) (lf 1876069)) (node (lf 17248952513) (lf 134155988795496) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221568645) (lf 3391821) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 1080983770423492698) (lf 1400875) (lf 1400875)) (node (lf 59929625469003) (lf 9298140910026889052236) (lf 59929625469003) (lf 59929625469003)) (node (lf 8855513644349823500462) (lf 11408998442) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 918820095354028164) (lf 3383707) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3825639475) (lf 6641611578635998052380) (lf 3825639475) (lf 3825639475)) (node (lf 64327135043605) (lf 9002839845076273135624) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 127555697705016) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237127) (lf 112161125400616) (lf 1237127) (lf 1237127)) (node (lf 16711622837) (lf 1135007169977434152) (lf 16711622837) (lf 16711622837)) (node (lf 6241820749) (lf 107761535320076) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672658419772) (lf 13154222148) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 990879889489084564) (lf 1080971125167358006) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1613893) (lf 918833285667848244) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 115458653700116) (lf 7986815079) (lf 7986815079)) (lf 3408145))) (node (node (node (lf 13355901063) (lf 3391835) (lf 13355901063) (lf 13355901063)) (node (lf 4093992973) (lf 810727101253877776) (lf 4093992973) (lf 4093992973)) (node (lf 120960038027404) (lf 105012756578316) (lf 120960038027404) (lf 120960038027404)) (node (lf 7718199347) (lf 972870985248866346) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892968591) (lf 927831143100301328) (lf 13892968591) (lf 13892968591)) (node (lf 134702322573461) (lf 8855274910680699322396) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441649815) (lf 118756383326216) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955258445145505848) (lf 13153894460) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14563942549) (lf 878300895061114926) (lf 14563942549) (lf 14563942549)) (node (lf 1126004372998078618) (lf 112155823800360) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 121510666272924) (lf 9396125708) (lf 121510666272924) (lf 121510666272924)) (node (lf 1007727) (lf 909835983628353606) (lf 1007727) (lf 1007727))) (node (node (lf 1269911) (lf 1080966176089964602) (lf 1269911) (lf 1269911)) (node (lf 14430101703) (lf 8855401024664405458996) (lf 14430101703) (lf 14430101703)) (node (lf 66528037642281) (lf 6789167522324991524902) (lf 66528037642281) (lf 66528037642281)) (lf 3195173))) (node (node (node (lf 1187977) (lf 3342691) (lf 1187977) (lf 1187977)) (node (lf 16040452239) (lf 7527091316375616405520) (lf 16040452239) (lf 16040452239)) (node (lf 63228026200147) (lf 5460866824533992112136) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727597867093) (lf 9002893911361545863218) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5570453523) (lf 810737553593761820) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957927) (lf 9298086840443081441308) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885015) (lf 7305658327697637818380) (lf 16711885015) (lf 16711885015)) (node (lf 136904835801273) (lf 14093533244) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6107144219) (lf 1135002774548742190) (lf 6107144219) (lf 6107144219)) (node (lf 4362575901) (lf 1117012562409111592) (lf 4362575901) (lf 4362575901)) (node (lf 13060808272824844976194) (lf 7305712375291212873748) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2105473) (lf 945866979670638666) (lf 2105473) (lf 2105473))) (node (node (lf 10805813393) (lf 1080971125838446656) (lf 10805813393) (lf 10805813393)) (node (lf 15638143113) (lf 9150503894947532996662) (lf 15638143113) (lf 15638143113)) (node (lf 7181262891) (lf 91266713354278) (lf 7181262891) (lf 7181262891)) (lf 3375413))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 3359035) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1368227) (lf 927853686511222860) (lf 1368227) (lf 1368227)) (node (lf 127557845958792) (lf 9298023806540972556346) (lf 127557845958792) (lf 127557845958792)) (node (lf 15772246187) (lf 882796793678037030) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 3244397) (lf 9597722763) (lf 9597722763)) (node (lf 16174817455) (lf 9150422809263519252496) (lf 16174817455) (lf 16174817455)) (node (lf 133605361377491) (lf 76974940848136) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187077582258228) (lf 118759201898546) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 12013723795) (lf 878304192388087836) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 1134992876326518812) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626072694859) (lf 765688906493804556) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445854497302006923448) (lf 16375513148) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14698127515) (lf 878304193998700596) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810909) (lf 810743596075876398) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876131) (lf 801722104780570644) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 118761349382226) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981061849222) (lf 117660831105108) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206375243915) (lf 9150566950839874437184) (lf 129206375243915) (lf 129206375243915)) (node (lf 7449927759) (lf 801734196187250730) (lf 7449927759) (lf 7449927759))) (node (node (lf 86321394720907) (lf 3506553) (lf 86321394720907) (lf 86321394720907)) (node (lf 133602945179827) (lf 810733698323644444) (lf 133602945179827) (lf 133602945179827)) (node (lf 46734814781461) (lf 765686707470549000) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982748852) (lf 8117450199120411656248) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 99516339626131) (lf 1135014318951071772) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524816023605) (lf 98961684070440) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810525) (lf 891789696731414540) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 108864805060676) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663780156267462668) (lf 878304194132918326) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17248559289) (lf 7896044232040197341236) (lf 17248559289) (lf 17248559289)) (node (lf 7852630117) (lf 1098959680723976212) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 990907373990936658) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3440975) (lf 1105927) (lf 1105927)) (node (lf 129205167055019) (lf 1135039060579942512) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928551661581) (lf 1080981565829988436) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657395039200723052) (lf 1098971775351881770) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3154255887) (lf 107212047712272) (lf 3154255887) (lf 3154255887)) (node (lf 4094107701) (lf 7527082315773431414812) (lf 4094107701) (lf 4094107701)) (node (lf 48934106587207) (lf 1044909887320457224) (lf 48934106587207) (lf 48934106587207)) (node (lf 2039929) (lf 945857084065988664) (lf 2039929) (lf 2039929))) (node (node (lf 12282159239) (lf 13086916648) (lf 12282159239) (lf 12282159239)) (node (lf 67624059232307) (lf 1116994970222805032) (lf 67624059232307) (lf 67624059232307)) (node (lf 8389369885) (lf 7453376395475658784780) (lf 8389369885) (lf 8389369885)) (node (lf 139105067245789) (lf 945863681135755332) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270359) (lf 864793393975787578) (lf 270359) (lf 270359)) (node (lf 11953940561512599404548) (lf 9298077846437966217268) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577798375) (lf 134150351650836) (lf 16577798375) (lf 16577798375)) (lf 3277077))) (node (node (node (lf 22541129293829) (lf 3375457) (lf 22541129293829) (lf 22541129293829)) (node (lf 892941) (lf 1116971880478474256) (lf 892941) (lf 892941)) (node (lf 1504245711217672206) (lf 882810541734133802) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16577880275) (lf 101167015591986) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224996691971784716) (lf 981891930814890000) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1098979476296319124) (lf 8043645193033766928412) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8191327264458147414166) (lf 945830695786921992) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775456441) (lf 1098986069003108412) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14563942537) (lf 878307492130979886) (lf 14563942537) (lf 14563942537)) (node (lf 35738222026781) (lf 1135019264605519912) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827031) (lf 990868891083964428) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 134153707094086) (lf 2105583) (lf 2105583))) (node (node (lf 1564823) (lf 1135014320964337722) (lf 1564823) (lf 1564823)) (node (lf 15503777927) (lf 9298140896832749518900) (lf 15503777927) (lf 15503777927)) (node (lf 136905372803303) (lf 801732000385220646) (lf 136905372803303) (lf 136905372803303)) (lf 3211559)))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 1335429) (lf 1335429)) (node (lf 1315106070263562244) (lf 981896882039767116) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 43435877294091) (lf 1135009369000935482) (lf 43435877294091) (lf 43435877294091)) (node (lf 68727060930637) (lf 111061815083046) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476787339) (lf 3457393) (lf 11476787339) (lf 11476787339)) (node (lf 16107700398) (lf 918813494458548240) (lf 16107700398) (lf 16107700398)) (node (lf 981902380672499858) (lf 81372987424776) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104933028083) (lf 9002956961756329164850) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161436819) (lf 918841536836894748) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 9298275991627431346204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765696388745191309338) (lf 7969759128750899150860) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8389615675) (lf 1098993765584617532) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111115) (lf 927848737702264884) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 864786791604420654) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 101165002326036) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 120960775323736) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 106501) (lf 3162439) (lf 106501) (lf 106501)) (node (lf 7046766631) (lf 136352529055828) (lf 7046766631) (lf 7046766631)) (node (lf 8634004080183119200394) (lf 963882476215369804) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194319) (lf 828755793951522858) (lf 16175194319) (lf 16175194319))) (node (node (lf 112709673787525) (lf 3375485) (lf 112709673787525) (lf 112709673787525)) (node (lf 133603213631667) (lf 918820090991149084) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133264076821) (lf 9002812823478508863496) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986667575) (lf 8560181064089500958776) (lf 7986667575) (lf 7986667575))) (node (node (lf 810733704834072708) (lf 107214463729704) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416639157) (lf 1116991671687872552) (lf 12416639157) (lf 12416639157)) (node (lf 6241869853) (lf 972854491232043020) (lf 6241869853) (lf 6241869853)) (node (lf 68727732019261) (lf 7748542345840383574084) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 121506572230797) (lf 927841589735833654) (lf 121506572230797) (lf 121506572230797)) (node (lf 581699) (lf 7527136372163099492404) (lf 581699) (lf 581699)) (node (lf 958565) (lf 8117450179329202356244) (lf 958565) (lf 958565)) (node (lf 3482023) (lf 9003002018643323879512) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 3162451) (lf 9597689991) (lf 9597689991)) (node (lf 1053944579064422562) (lf 6862891436130552741904) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12249124504285601103884) (lf 1135039055815114836) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 17248952553) (lf 111062083518506) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731956871) (lf 819744752043212816) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864341) (lf 8855247889082935050268) (lf 64325255864341) (lf 64325255864341)) (node (lf 12617969311018801217558) (lf 7748515291257270468616) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 66528306077785) (lf 8560280143281303289912) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12416376981) (lf 131952334995496) (lf 12416376981) (lf 12416376981)) (node (lf 94905178124558541550600218) (lf 105558753935400) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718491165) (lf 7748542315054057996300) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153060609606975708) (lf 9002983993249698086980) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 188431) (lf 927843788759089210) (lf 188431) (lf 188431)) (node (lf 13758931077) (lf 9150512901047276126260) (lf 13758931077) (lf 13758931077)) (node (lf 16040911015) (lf 945837292856688660) (lf 16040911015) (lf 16040911015)) (lf 3473693))) (node (node (node (lf 1188972292462395396) (lf 3490145) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11142328850567594852366) (lf 7527082309176361648144) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 999912930287337614) (lf 122610311200828) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16309182643) (lf 11945869362) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731940489) (lf 1116999919636250640) (lf 9731940489) (lf 9731940489)) (node (lf 31339772796967) (lf 918820091528314908) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 990866692060708872) (lf 1777753) (lf 1777753)) (node (lf 141303956283577) (lf 990900775847247932) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 972865490509791368) (lf 107214061338670) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 68723570860085) (lf 119852807913512) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585337443753328672) (lf 7231871355800711905300) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 2056431) (lf 1044943972449714246) (lf 2056431) (lf 2056431))) (node (node (lf 2214830097) (lf 927848738507571264) (lf 2214830097) (lf 2214830097)) (node (lf 13356277897) (lf 7527136373262611120182) (lf 13356277897) (lf 13356277897)) (node (lf 16175145189) (lf 8560118003799113007142) (lf 16175145189) (lf 16175145189)) (lf 3457327)))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1335431) (lf 1335431)) (node (lf 10847144907794660253702) (lf 1135019269370642508) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 99740291179273090748661770) (lf 9150503900445091135552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110016824881924623630630988) (lf 11140956198) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13624500363) (lf 3277173) (lf 13624500363) (lf 13624500363)) (node (lf 16107700368) (lf 981863889644453904) (lf 16107700368) (lf 16107700368)) (node (lf 51133264076883) (lf 6789149491433807593480) (lf 51133264076883) (lf 51133264076883)) (node (lf 139104933028021) (lf 972878680487854136) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 46732801122323) (lf 107212853379100) (lf 46732801122323) (lf 46732801122323)) (node (lf 1515577) (lf 1080959575597105192) (lf 1515577) (lf 1515577)) (node (lf 121510733373595) (lf 801717703512834060) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255135803) (lf 1098997064119550012) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537050976269) (lf 1080962877555081268) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564855) (lf 7527091336166825705524) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 882786895388966932) (lf 1990851) (lf 1990851)) (node (lf 17249050817) (lf 14764834908) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 565253) (lf 3293515) (lf 565253) (lf 565253)) (node (lf 7046897705) (lf 1117010368419266646) (lf 7046897705) (lf 7046897705)) (node (lf 51132458688581) (lf 1135019264605585484) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911055) (lf 828755797172748330) (lf 16040911055) (lf 16040911055))) (node (node (lf 7526974222789667537028) (lf 3506557) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8929061900174174208146) (lf 1080949679992406044) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327672045637) (lf 8117396129536604045320) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130775) (lf 115461069619256) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838659591) (lf 107214866432040) (lf 5838659591) (lf 5838659591)) (node (lf 16711622839) (lf 100061195714600) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605901) (lf 1098955282677465100) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727329235005) (lf 115461874925636) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572181645) (lf 981884785264377910) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630403) (lf 9150449850652492824628) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 8117459186528457113620) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 9003056064037875679324) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 11208351879) (lf 11208351879)) (node (lf 499755) (lf 8855139796094808195088) (lf 499755) (lf 499755)) (node (lf 121509793800333) (lf 860278797688422412) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852679251) (lf 11409391658) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706443) (lf 864780748316999696) (lf 13892706443) (lf 13892706443)) (node (lf 93091568025198314593337364) (lf 819740899725983772) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415315) (lf 891787500258377736) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950943320) (lf 1098979471933669432) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14564139159) (lf 138549404860456) (lf 14564139159) (lf 14564139159)) (node (lf 138001260044443) (lf 1116998268757737512) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103053766813) (lf 118756651761676) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056891) (lf 9003056050843736145988) (lf 1056891) (lf 1056891))) (node (node (lf 1319063) (lf 963877535123947578) (lf 1319063) (lf 1319063)) (node (lf 47834057990151) (lf 1080962874132299828) (lf 47834057990151) (lf 47834057990151)) (node (lf 1908841) (lf 9003001981259928535060) (lf 1908841) (lf 1908841)) (lf 3473695))) (node (node (node (lf 1122439) (lf 3195235) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 8855247882485865283600) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1564780) (lf 1728595) (lf 1728595)) (node (lf 66528306159701) (lf 97863783120946) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1543675923) (lf 107212853018652) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 9150503880653881835548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901717) (lf 6272640659568023879692) (lf 8120901717) (lf 8120901717)) (node (lf 141303956185305) (lf 13556596796) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 972878685320413320) (lf 1080971124630487086) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 4362575925) (lf 1080981565829988392) (lf 4362575925) (lf 4362575925)) (node (lf 942181) (lf 765693304540315668) (lf 942181) (lf 942181)) (node (lf 1958111) (lf 13556875338) (lf 1958111) (lf 1958111))) (node (node (lf 270353) (lf 981890282822516800) (lf 270353) (lf 270353)) (node (lf 15638143173) (lf 918834385179476022) (lf 15638143173) (lf 15638143173)) (node (lf 1925227) (lf 972868784883204134) (lf 1925227) (lf 1925227)) (lf 3195187)))) (node (node (node (node (lf 1597579) (lf 3522881) (lf 1597579) (lf 1597579)) (node (lf 127005338427527) (lf 1080977171206242382) (lf 127005338427527) (lf 127005338427527)) (node (lf 129206509478091) (lf 981890277923520576) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584211023) (lf 8560262118987189125158) (lf 7584211023) (lf 7584211023))) (node (node (lf 42333143965709) (lf 3375481) (lf 42333143965709) (lf 42333143965709)) (node (lf 11289920815357093109778) (lf 9298140877041540218896) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 51132995625029) (lf 8117315064743311228936) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298276040563618513076) (lf 7453367412465659838520) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10182981059645083369476) (lf 1080953531236483100) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35737953558569) (lf 837768490630152232) (lf 35737953558569) (lf 35737953558569)) (node (lf 8191345281055680184474) (lf 7969822179145682452492) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980598971) (lf 127550597431356) (lf 16980598971) (lf 16980598971))) (node (node (lf 85835946946058649289785356) (lf 1135006073083625524) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 96718788228421268288241696) (lf 9297978767246163886132) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315726437) (lf 972858889278554132) (lf 7315726437) (lf 7315726437)) (node (lf 1157563659344281792) (lf 16375513196) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 10000375941) (lf 3457357) (lf 10000375941) (lf 10000375941)) (node (lf 3959808043) (lf 1117012567442522202) (lf 3959808043) (lf 3959808043)) (node (lf 51132458688525) (lf 9150666036628746534988) (lf 51132458688525) (lf 51132458688525)) (node (lf 1974385) (lf 972870983906459690) (lf 1974385) (lf 1974385))) (node (node (lf 918820095555379332) (lf 3506559) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4094074931) (lf 7527055294175667142684) (lf 4094074931) (lf 4094074931)) (node (lf 102762974726248130400632900) (lf 891787497708158984) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781975) (lf 12348915768) (lf 16577781975) (lf 16577781975))) (node (node (lf 1499287) (lf 112163272884264) (lf 1499287) (lf 1499287)) (node (lf 16711688377) (lf 864793387331960872) (lf 16711688377) (lf 16711688377)) (node (lf 8389369941) (lf 7748515293456293724172) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658288700) (lf 134153572876356) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 990879889489084556) (lf 1116992774085738550) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042086981) (lf 7896125296833490157620) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274567) (lf 118757188632596) (lf 7047274567) (lf 7047274567)) (lf 3457297))) (node (node (node (lf 13356032135) (lf 3473755) (lf 13356032135) (lf 13356032135)) (node (lf 7315365931) (lf 819734300642836496) (lf 7315365931) (lf 7315365931)) (node (lf 990904631520952460) (lf 14966489108) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577896691) (lf 990885383758381098) (lf 16577896691) (lf 16577896691))) (node (node (lf 7600842263877932630150) (lf 927848735286345744) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702591025301) (lf 9150422815860589019164) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164807) (lf 120955406614536) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554793) (lf 945863679390810172) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12416360585) (lf 819750800632234030) (lf 12416360585) (lf 12416360585)) (node (lf 1126004372998013082) (lf 963882476215304232) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 138553297944732) (lf 8117513225325939146764) (lf 138553297944732) (lf 138553297944732)) (node (lf 974959) (lf 115462009143366) (lf 974959) (lf 974959))) (node (node (lf 1269903) (lf 1080971125435793466) (lf 1269903) (lf 1269903)) (node (lf 15503843527) (lf 9150548929844295155764) (lf 15503843527) (lf 15503843527)) (node (lf 13282160193960349040680) (lf 765703200144965670) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3260709))) (node (node (node (lf 1138699) (lf 3178857) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 7896026197850478526480) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033483997203) (lf 6272523563778688778248) (lf 50033483997203) (lf 50033483997203)) (node (lf 68727597867061) (lf 7748524321546269409330) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10134659219) (lf 878300893853155356) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 963856087936303132) (lf 101717107957911) (lf 101717107957911)) (node (lf 2040025) (lf 91268860657676) (lf 2040025) (lf 2040025)) (node (lf 9445854497302812360920) (lf 14496235580) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6107389979) (lf 1135014320159031342) (lf 6107389979) (lf 6107389979)) (node (lf 8389140541) (lf 1117024657037197352) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 97866467393556) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 990902975944425546) (lf 8658067577) (lf 8658067577))) (node (node (lf 12953329821) (lf 1116999922857476160) (lf 12953329821) (lf 12953329821)) (node (lf 127557845958852) (lf 1080963973643927606) (lf 127557845958852) (lf 127557845958852)) (node (lf 16040943819) (lf 1098969576328626214) (lf 16040943819) (lf 16040943819)) (lf 3359031))))) (node (node (node (node (node (lf 1106053) (lf 3391803) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 112161125466188) (lf 1400995) (lf 1400995)) (node (lf 127557845942408) (lf 9298077849736501100602) (lf 127557845942408) (lf 127557845942408)) (node (lf 1126030764498567338) (lf 9002893904764476096550) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10403029131) (lf 3285391) (lf 10403029131) (lf 10403029131)) (node (lf 16174669969) (lf 9297996761853464100880) (lf 16174669969) (lf 16174669969)) (node (lf 120410953375891) (lf 630578721870413832) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434528969722038816768052) (lf 11946262578) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161207443) (lf 864780749122306076) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 9298140883638609985564) (lf 135801968418983) (lf 135801968418983)) (node (lf 12765696388745191374922) (lf 7231889365801174908940) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 9445854496202495295672) (lf 972892974139195452) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12550627475) (lf 864790095440904244) (lf 12550627475) (lf 12550627475)) (node (lf 8389107741) (lf 9150395804158429397038) (lf 8389107741) (lf 8389107741)) (node (lf 1925351) (lf 9002812830075578630164) (lf 1925351) (lf 1925351)) (node (lf 1056889) (lf 120960372670546) (lf 1056889) (lf 1056889)))) (node (node (node (lf 73733) (lf 3260741) (lf 73733) (lf 73733)) (node (lf 8486322024707295297670) (lf 119857706909780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 927853679062138956) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 7231925411090868355114) (lf 7449731119) (lf 7449731119))) (node (node (lf 112709673787531) (lf 3539321) (lf 112709673787531) (lf 112709673787531)) (node (lf 102816485367955) (lf 819740897712603164) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327135158293) (lf 8560054936911655288840) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 882806689282687032) (lf 2023543) (lf 2023543))) (node (node (lf 10537312389) (lf 95668450738216) (lf 10537312389) (lf 10537312389)) (node (lf 66524279119913) (lf 963869282075574312) (lf 66524279119913) (lf 66524279119913)) (node (lf 6241869909) (lf 909804095509331980) (lf 6241869909) (lf 6241869909)) (node (lf 16846119099) (lf 891820485607211076) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736230924) (lf 864791194952532022) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1153027620231119008) (lf 8855274923874838855732) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315693637) (lf 107762072190996) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 9003002015344788996178) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3457359) (lf 2617319431) (lf 2617319431)) (node (lf 129204361715851) (lf 1135043458626453624) (lf 129204361715851) (lf 129204361715851)) (node (lf 59929625468941) (lf 1080983764853276756) (lf 59929625468941) (lf 59929625468941)) (node (lf 1657395039200723048) (lf 107763548586026) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5301739535) (lf 783715955024183312) (lf 5301739535) (lf 5301739535)) (node (lf 33538930286613) (lf 7600869292068403839004) (lf 33538930286613) (lf 33538930286613)) (node (lf 65426915254343) (lf 74774038937608) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440393833) (lf 9002956965054864048184) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429642887) (lf 117660831105064) (lf 14429642887) (lf 14429642887)) (node (lf 67624059232299) (lf 1135009369000722472) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725718556749) (lf 8560181039900245147660) (lf 68725718556749) (lf 68725718556749)) (node (lf 141304224719069) (lf 9002956971651933814852) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270351) (lf 878307492936286266) (lf 270351) (lf 270351)) (node (lf 11953940565910645915652) (lf 927840484922605620) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 7969939277134040809492) (lf 15638257863) (lf 15638257863)) (lf 3293461))) (node (node (node (lf 9740061023700435124228) (lf 3408225) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7315365901) (lf 1134986279256391696) (lf 7315365901) (lf 7315365901)) (node (lf 1504262753983479822) (lf 105014769844266) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16577880243) (lf 828760195219259442) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971784712) (lf 1080953530431176720) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 134152566751380) (lf 9150449837458353291292) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798002144061571222) (lf 9002956938666584981512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775325369) (lf 909835981346619452) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14564139169) (lf 918841538044854318) (lf 14564139169) (lf 14564139169)) (node (lf 68723839311931) (lf 1080977167783411752) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827023) (lf 1044912086612508684) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 8117513257211776352326) (lf 2105567) (lf 2105567))) (node (node (lf 1564815) (lf 918839888039215168) (lf 1564815) (lf 1564815)) (node (lf 8486466157489704943750) (lf 9150666023434607001652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145191) (lf 7305739406784581795878) (lf 16175145191) (lf 16175145191)) (lf 3309863)))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 1080976071694614604) (lf 1368103) (lf 1368103)) (node (lf 50032947060747) (lf 9298239979323086733370) (lf 50032947060747) (lf 50032947060747)) (node (lf 8389533805) (lf 118758396592166) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 16107552912) (lf 7896125277042280857616) (lf 16107552912) (lf 16107552912)) (node (lf 1089988771729391762) (lf 7748299118475156291592) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905641320629) (lf 9003001997752602951730) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7748434236364146507923) (lf 927831143905607708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 810743593928343592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439179) (lf 8117333081340843999244) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255332443) (lf 990910671452045372) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698373275) (lf 107214463991860) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 918829987132964910) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 7748461254658811691028) (lf 1990891) (lf 1990891)) (node (lf 1056833) (lf 127557845188696) (lf 1056833) (lf 1056833)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999399) (lf 138551552344148) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634058123378647646346) (lf 981896874993287244) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194287) (lf 7231952432688632627242) (lf 16175194287) (lf 16175194287))) (node (node (lf 112710479126669) (lf 3391869) (lf 112710479126669) (lf 112710479126669)) (node (lf 6863008549520194945170) (lf 85767544438812) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327403610181) (lf 828737102253850632) (lf 64327403610181) (lf 64327403610181)) (node (lf 113038991888536552793096246) (lf 111063023042616) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1237015) (lf 100066497314856) (lf 1237015) (lf 1237015)) (node (lf 136901614297269) (lf 1135006070465789992) (lf 136901614297269) (lf 136901614297269)) (node (lf 51133398294605) (lf 990868890009960460) (lf 51133398294605) (lf 51133398294605)) (node (lf 70926889558125) (lf 8117477227315245695044) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 88521223348365) (lf 927848737836482614) (lf 88521223348365) (lf 88521223348365)) (node (lf 614467) (lf 864790090139303988) (lf 614467) (lf 614467)) (node (lf 827461) (lf 8560172037099036901396) (lf 827461) (lf 827461)) (node (lf 3383707) (lf 1044953868054364248) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134560903) (lf 3424597) (lf 10134560903) (lf 10134560903)) (node (lf 1053937981793255562) (lf 7084252365015470014480) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 121509793849541) (lf 1135043453861691476) (lf 121509793849541) (lf 121509793849541)) (node (lf 140753663541480) (lf 909820590465564714) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745239183) (lf 878301992559493136) (lf 11745239183) (lf 11745239183)) (node (lf 4094074901) (lf 9150395794262824747036) (lf 4094074901) (lf 4094074901)) (node (lf 12618104419557713788950) (lf 7969876220142187741192) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66528306077753) (lf 990893080339775544) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14563860629) (lf 131954482479144) (lf 14563860629) (lf 14563860629)) (node (lf 102816351084699) (lf 963875879145439272) (lf 102816351084699) (lf 102816351084699)) (node (lf 105181121517887267174711324) (lf 8117477196528920117260) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 140754468946140) (lf 990899677409542212) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 516111) (lf 927848738104918074) (lf 516111) (lf 516111)) (node (lf 1026932878448541828) (lf 9298086853637220974644) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781959) (lf 9002956945263654748180) (lf 16577781959) (lf 16577781959)) (lf 3490077))) (node (node (node (lf 1188972292932182020) (lf 3514795) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 11142328850567594819598) (lf 810727103401459728) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978770998050958) (lf 12818677820) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9224480056519836713138) (lf 945853783786094642) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805715085) (lf 1134996725959720976) (lf 10805715085) (lf 10805715085)) (node (lf 65424633258023) (lf 7896125283639350624284) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401685) (lf 1044909887589253128) (lf 5973401685) (lf 5973401685)) (node (lf 136905641238745) (lf 1044943972181000252) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 972878685320429716) (lf 963877534318641198) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 4094124061) (lf 131948912214056) (lf 4094124061) (lf 4094124061)) (node (lf 193522637176864) (lf 91269397528596) (lf 193522637176864) (lf 193522637176864)) (node (lf 2056383) (lf 115462277578826) (lf 2056383) (lf 2056383))) (node (node (lf 4362346525) (lf 105564055699520) (lf 4362346525) (lf 4362346525)) (node (lf 15638143175) (lf 864791189650931766) (lf 15638143175) (lf 15638143175)) (node (lf 16712016101) (lf 828753598149492774) (lf 16712016101) (lf 16712016101)) (lf 3506479)))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 1597575) (lf 1597575)) (node (lf 10847144912192706764806) (lf 113262784577614) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 99740291233316286277107722) (lf 9298077853035035983936) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1957999) (lf 134151559610406) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3309941) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1080943082922999824) (lf 1466419) (lf 1466419)) (node (lf 48933972369477) (lf 747672308961034248) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905641205941) (lf 1044936275599523896) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 46732801187861) (lf 963877533110681628) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558581) (lf 1116988373152940072) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003407855771) (lf 828739301277106188) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599027) (lf 1044956066809086012) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129237020685) (lf 1080971125033140276) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564847) (lf 819754093865517108) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 891794094777925652) (lf 1990819) (lf 1990819)) (node (lf 17249018097) (lf 134155183489116) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9463472261) (lf 3342667) (lf 9463472261) (lf 9463472261)) (node (lf 7046766601) (lf 1135024766928781398) (lf 7046766601) (lf 7046766601)) (node (lf 59928551710789) (lf 8855401037858544992332) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911023) (lf 882798990016872490) (lf 16040911023) (lf 16040911023))) (node (node (lf 918813498284261508) (lf 3539325) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8929061901273685835922) (lf 1116978477548240924) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995510293) (lf 8560117987306438590472) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130743) (lf 118759604551736) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838921751) (lf 105564055535656) (lf 5838921751) (lf 5838921751)) (node (lf 12953526453) (lf 1080963973643681832) (lf 12953526453) (lf 12953526453)) (node (lf 51133398229021) (lf 7305793435686459179020) (lf 51133398229021) (lf 51133398229021)) (node (lf 68726792364093) (lf 118760409858116) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 720662262378037388) (lf 981891933365026870) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1663171) (lf 9298023803242437673012) (lf 1663171) (lf 1663171)) (node (lf 134155989721284) (lf 9002902902068126203924) (lf 134155989721284) (lf 134155989721284)) (node (lf 3326217) (lf 1098999263142969436) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3490135) (lf 13355835527) (lf 13355835527)) (node (lf 352269) (lf 9150287701274697891856) (lf 352269) (lf 352269)) (node (lf 120960038027460) (lf 105012756185100) (lf 120960038027460) (lf 120960038027460)) (node (lf 7852679219) (lf 134151828045866) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222791) (lf 878307490117713936) (lf 11745222791) (lf 11745222791)) (node (lf 101716973740181) (lf 7084387479601361141788) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 111059801817096) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445950943288) (lf 891820483057057852) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10805747849) (lf 138551552344104) (lf 10805747849) (lf 10805747849)) (node (lf 855786745484361882) (lf 1135012667535654952) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 139103053652125) (lf 120955675049996) (lf 139103053652125) (lf 139103053652125)) (node (lf 1056879) (lf 1098986069003436100) (lf 1056879) (lf 1056879))) (node (node (lf 1319055) (lf 981886984287633466) (lf 1319055) (lf 1319055)) (node (lf 12027736546106338197510) (lf 1116991671688134708) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500754985) (lf 9003056024455457079316) (lf 66527500754985) (lf 66527500754985)) (lf 3522847))) (node (node (node (lf 9731907717) (lf 3260771) (lf 9731907717) (lf 9731907717)) (node (lf 11745419407) (lf 9150395787665754980368) (lf 11745419407) (lf 11745419407)) (node (lf 50033618231379) (lf 1826924) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329415253) (lf 1098976173398392882) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3422724115) (lf 783715955829489692) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 9298077833243826683932) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885015) (lf 6789149493632830849036) (lf 16711885015) (lf 16711885015)) (node (lf 141303956185273) (lf 945866977925742652) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1269787) (lf 1116988376039227438) (lf 1269787) (lf 1269787)) (node (lf 35738221977629) (lf 1117010363385823272) (lf 35738221977629) (lf 35738221977629)) (node (lf 876647) (lf 93468420816916) (lf 876647) (lf 876647)) (node (lf 1958079) (lf 134153975529546) (lf 1958079) (lf 1958079))) (node (node (lf 532513) (lf 981891934036115520) (lf 532513) (lf 532513)) (node (lf 14564237449) (lf 7896125297933001785398) (lf 14564237449) (lf 14564237449)) (node (lf 7315742763) (lf 990883183661121574) (lf 7315742763) (lf 7315742763)) (lf 3309875)))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 1080977173353726030) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113813212455051) (lf 1080969471202066496) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584210991) (lf 8560280133385698639910) (lf 7584210991) (lf 7584210991))) (node (node (lf 5167521805) (lf 3424633) (lf 5167521805) (lf 5167521805)) (node (lf 11289920815357227327506) (lf 9150666003643397701648) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 64327672045651) (lf 8560036922513145774088) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982863540) (lf 107764488110136) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 83418980840616371454885892) (lf 1080971123422527516) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524816023607) (lf 864790088797028392) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675162) (lf 8560117989505461846028) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315739) (lf 1099005860212703292) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127537679366701088780) (lf 1135006070465912884) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705601568) (lf 7084387492795500675124) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852597349) (lf 990873288056471572) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 8117540285406610391122) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3490125) (lf 13221601413) (lf 13221601413)) (node (lf 7181033515) (lf 1135026965952036954) (lf 7181033515) (lf 7181033515)) (node (lf 59928551710733) (lf 9298276018015710412876) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129856946281) (lf 990885382684377130) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 3557187605) (lf 9297942725255005323292) (lf 3557187605) (lf 3557187605)) (node (lf 102762089264516544363790356) (lf 9127297032) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577781943) (lf 134152767569976) (lf 16577781943) (lf 16577781943))) (node (node (lf 1761431) (lf 113260637044776) (lf 1761431) (lf 1761431)) (node (lf 1116998273120780468) (lf 918836583665713192) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6241820701) (lf 8117450174931155845132) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672121417788) (lf 7969939303522319876164) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 990878240020267148) (lf 1116999922186387510) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 46734412128261) (lf 8043699249423435006004) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274535) (lf 120956211920916) (lf 7047274535) (lf 7047274535)) (lf 3490065))) (node (node (node (lf 7305658333200028598407) (lf 3490139) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315218445) (lf 864770297587630096) (lf 7315218445) (lf 7315218445)) (node (lf 120960037978252) (lf 860280998456541222) (lf 120960037978252) (lf 120960037978252)) (node (lf 16846332147) (lf 9003001993354556440618) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187857) (lf 89619862028304) (lf 1187857) (lf 1187857)) (node (lf 101167217918100) (lf 9297996768450533867548) (lf 101167217918100) (lf 101167217918100)) (node (lf 135804116164759) (lf 127552476479496) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775554777) (lf 990899676335603772) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14563844233) (lf 878301994572759086) (lf 14563844233) (lf 14563844233)) (node (lf 9224227823600260169882) (lf 981896874993221672) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135028616763637916) (lf 945832894810177548) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 14093889000144529899582) (lf 118760544075846) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1564827) (lf 1116994973108994106) (lf 1564827) (lf 1564827)) (node (lf 13893165191) (lf 9298122882434240004148) (lf 13893165191) (lf 13893165191)) (node (lf 13282196222757368004648) (lf 8560054953404329705510) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3309861))) (node (node (node (lf 2885787659) (lf 3211625) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971407) (lf 9297978747454954586128) (lf 131403384971407) (lf 131403384971407)) (node (lf 63227623530515) (lf 6789032397843495747592) (lf 63227623530515) (lf 63227623530515)) (node (lf 66528306045013) (lf 8117459203021131530290) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10403094675) (lf 819744752848519196) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669491) (lf 981870486714220572) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794139) (lf 8560036924712169029644) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360888) (lf 14764703804) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537361555) (lf 819754099167117364) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311901) (lf 1135039055815114792) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925349) (lf 7748434233061047418900) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 9003002010946742485066) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319057) (lf 1135012670153392192) (lf 1319057) (lf 1319057)) (node (lf 118760544960648) (lf 7527136375461634375738) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040943787) (lf 107763280150566) (lf 16040943787) (lf 16040943787)) (lf 3424567))))) (node (node (node (node (node (lf 1138821) (lf 3440955) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 112163272949836) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 9298086856935755857978) (lf 1663051) (lf 1663051)) (node (lf 7584194667) (lf 108862791794726) (lf 7584194667) (lf 7584194667))) (node (node (lf 11476770955) (lf 3375473) (lf 11476770955) (lf 11476770955)) (node (lf 16174817425) (lf 9150449830861283524624) (lf 16174817425) (lf 16174817425)) (node (lf 133605092909203) (lf 6567707497755597504520) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676543674628493180980) (lf 134152364916786) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013756563) (lf 878307490923020316) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418967) (lf 9150666010240467468316) (lf 135801968418967) (lf 135801968418967)) (node (lf 12765561280206010400794) (lf 7305676342096147333132) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2056315) (lf 990907372917112892) (lf 2056315) (lf 2056315))) (node (node (lf 14698111123) (lf 878307492533633076) (lf 14698111123) (lf 14698111123)) (node (lf 532543) (lf 9297969756748374245422) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 828743699323617300) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 14093746258) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 4630585349) (lf 4630585349)) (node (lf 3825541159) (lf 119859854393428) (lf 3825541159) (lf 3825541159)) (node (lf 8634058124478226456770) (lf 7896134317226884448332) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194347) (lf 7748434245155675324458) (lf 16175194347) (lf 16175194347))) (node (node (lf 112710479093899) (lf 3187075) (lf 112710479093899) (lf 112710479093899)) (node (lf 133603213615283) (lf 837755296490520604) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133264076869) (lf 765686710691774472) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147479) (lf 9002893914660080746552) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147990677) (lf 107214061027368) (lf 12147990677) (lf 12147990677)) (node (lf 66524816023593) (lf 981883680853491752) (lf 66524816023593) (lf 66524816023593)) (node (lf 6241869901) (lf 9395732492) (lf 6241869901) (lf 6241869901)) (node (lf 9298289549712696230074) (lf 9002902928456405270596) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86322065875085) (lf 878307492667850806) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 9150422829054728552500) (lf 1597507) (lf 1597507)) (node (lf 893029) (lf 7748515297854340235284) (lf 893029) (lf 893029)) (node (lf 3318163) (lf 9003056058540317540434) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3490127) (lf 4764803079) (lf 4764803079)) (node (lf 129205167022219) (lf 702640709391581200) (lf 129205167022219) (lf 129205167022219)) (node (lf 12249052438445024641036) (lf 1135026961187029076) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1657395039200706664) (lf 882798992701292586) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5301985295) (lf 878297594512916496) (lf 5301985295) (lf 5301985295)) (node (lf 3825639445) (lf 810733700471226396) (lf 3825639445) (lf 3825639445)) (node (lf 47834326425623) (lf 1098953083654209544) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440295513) (lf 8117540271112959230008) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14429905047) (lf 119857706909736) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665770) (lf 918839882200645672) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51132995575837) (lf 891789699281633292) (lf 51132995575837) (lf 51132995575837)) (node (lf 1153060609606975708) (lf 8117540277710028996676) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 221207) (lf 918836589504331834) (lf 221207) (lf 221207)) (node (lf 97926681115943859833552900) (lf 8043708256622689763380) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 8117513229723985657876) (lf 15638257831) (lf 15638257831)) (lf 3326229))) (node (node (node (lf 1188959098322862084) (lf 3440993) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1433647) (lf 6715425569931664982032) (lf 1433647) (lf 1433647)) (node (lf 1504262753983447054) (lf 105015709368376) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16846315731) (lf 9002839868166017318962) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224996691971768328) (lf 1080971122617221136) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 134152768102548) (lf 9298023790048298139676) (lf 134152768102548) (lf 134152768102548)) (node (lf 9076798002144061472918) (lf 8560262102494514708488) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956283625) (lf 13288128572) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14564139145) (lf 927848737299611694) (lf 14564139145) (lf 14564139145)) (node (lf 4094124085) (lf 1117005965339246632) (lf 4094124085) (lf 4094124085)) (node (lf 193522637176920) (lf 1098955282677858316) (lf 193522637176920) (lf 193522637176920)) (node (lf 2105535) (lf 990900776921169990) (lf 2105535) (lf 2105535))) (node (node (lf 8191210140627507527822) (lf 918841539252813888) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14564253893) (lf 9298239976024551850036) (lf 14564253893) (lf 14564253893)) (node (lf 16712016103) (lf 101166210285606) (lf 16712016103) (lf 16712016103)) (lf 3359023)))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1138823) (lf 1138823)) (node (lf 30239724216359) (lf 1080976073842098252) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979639883) (lf 918839882737614912) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194637) (lf 120957419880486) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476885643) (lf 3506545) (lf 11476885643) (lf 11476885643)) (node (lf 131954281660560) (lf 8855355968876922372112) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089990970752647314) (lf 9002677715489687502856) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104664576181) (lf 882806686598266936) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1220629) (lf 927848736091652124) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 918829986595848232) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439131) (lf 8560054939110678544396) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255332411) (lf 1044953867785797692) (lf 8255332411) (lf 8255332411))) (node (node (lf 8043618171440365453450) (lf 963877534721294388) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581247) (lf 6863008549512073887796) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 828743702544842772) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 14496399448) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 172037) (lf 3293511) (lf 172037) (lf 172037)) (node (lf 57727112241161) (lf 981902379597906006) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478159274122) (lf 1080976068271833164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 101166478721066) (lf 16040943823) (lf 16040943823))) (node (node (lf 112710479093893) (lf 3416479) (lf 112710479093893) (lf 112710479093893)) (node (lf 8929061901273753084066) (lf 963856087935942684) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48933972254741) (lf 7305739390291907379208) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130803) (lf 8117477220718175928376) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691175955) (lf 107214597963816) (lf 3691175955) (lf 3691175955)) (node (lf 12953526455) (lf 864791188308672552) (lf 12953526455) (lf 12953526455)) (node (lf 68725718605909) (lf 1044912086343712780) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366109) (lf 909834884116725828) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506840682645) (lf 107214598209590) (lf 121506840682645) (lf 121506840682645)) (node (lf 680003) (lf 7896071253637961613364) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 882786898073387028) (lf 16443580645) (lf 16443580645)) (node (lf 3178761) (lf 1098997064119713880) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3359063) (lf 11208302727) (lf 11208302727)) (node (lf 1053944578863022218) (lf 7526974222785304559632) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 112713566560397) (lf 9298276037806919712880) (lf 112713566560397) (lf 112713566560397)) (node (lf 1990771) (lf 118758665027626) (lf 1990771) (lf 1990771))) (node (node (lf 13892722831) (lf 837759150552727568) (lf 13892722831) (lf 13892722831)) (node (lf 7852236853) (lf 9297969746852769595420) (lf 7852236853) (lf 7852236853)) (node (lf 12618104419557713690646) (lf 882780301003620360) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 66528305946681) (lf 1044936275868319800) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12416376969) (lf 136350381572136) (lf 12416376969) (lf 12416376969)) (node (lf 138001260109995) (lf 981890277923356712) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766861) (lf 909804097791148044) (lf 139103053766861) (lf 139103053766861)) (node (lf 139105000128732) (lf 9003002007648207601732) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 10551816850932691550222) (lf 102265520816186) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1630279) (lf 963869282075836468) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 972858890620960788) (lf 16577781927) (lf 16577781927)) (lf 3522845))) (node (node (node (lf 9731907719) (lf 3539297) (lf 9731907719) (lf 9731907719)) (node (lf 11745452199) (lf 7896017190651223769104) (lf 11745452199) (lf 11745452199)) (node (lf 1071978770998018190) (lf 107764958199876) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007157) (lf 972875381952970802) (lf 2007157) (lf 2007157))) (node (node (lf 720655664502898824) (lf 1135014318145765392) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 65424633258007) (lf 8043699236229295472668) (lf 65424633258007) (lf 65424633258007)) (node (lf 66526426882133) (lf 666609714691473420) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905641238713) (lf 108858899480636) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 972878684649324680) (lf 981891932828155950) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 8389107771) (lf 136347495596072) (lf 8389107771) (lf 8389107771)) (node (lf 193522637144096) (lf 7748380189865518874644) (lf 193522637144096) (lf 193522637144096)) (node (lf 2023663) (lf 118760812511306) (lf 2023663) (lf 2023663))) (node (node (lf 270365) (lf 107215269298240) (lf 270365) (lf 270365)) (node (lf 14564253833) (lf 9150449851752004452406) (lf 14564253833) (lf 14564253833)) (node (lf 16712081641) (lf 9002839861568947552294) (lf 16712081641) (lf 16712081641)) (lf 3522863)))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 1204363) (lf 1204363)) (node (lf 100617059360903) (lf 963883583041880142) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233317385788735498) (lf 9150512907644345892928) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211051) (lf 945847188461338662) (lf 7584211051) (lf 7584211051))) (node (node (lf 1946263563) (lf 3252619) (lf 1946263563) (lf 1946263563)) (node (lf 32439284441139) (lf 1134986279256752144) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327403610195) (lf 91268592222216) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104664461493) (lf 101162318004280) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10182836931262867980292) (lf 981874339434151964) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 31339772813353) (lf 1135002771930857512) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003407790235) (lf 7231952416195958210572) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599019) (lf 120953527566396) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569877) (lf 1116991674574110772) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581121) (lf 8855256909476329340980) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 9932603412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018049) (lf 15570141288) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10000343173) (lf 3375437) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999369) (lf 1080983768276009050) (lf 57728185999369) (lf 57728185999369)) (node (lf 42336231399437) (lf 9150548943038434689100) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040714415) (lf 891806189405831210) (lf 16040714415) (lf 16040714415))) (node (node (lf 918820095555379338) (lf 3359103) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1482805) (lf 1134992876326158364) (lf 1482805) (lf 1482805)) (node (lf 64327672045589) (lf 828737105475076104) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880279) (lf 120958627840056) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237139) (lf 107215269134376) (lf 1237139) (lf 1237139)) (node (lf 136902151184565) (lf 1116992771199516712) (lf 136902151184565) (lf 136902151184565)) (node (lf 68725718605853) (lf 7453367388276404027404) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419804) (lf 120959433146436) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8117288054694580748428) (lf 1080963977066709046) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1728707) (lf 7600977391653600460852) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 111060607123476) (lf 1892455) (lf 1892455)) (node (lf 3375377) (lf 1099005860212736104) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 11208417415) (lf 11208417415)) (node (lf 892971) (lf 9297861653864642740240) (lf 892971) (lf 892971)) (node (lf 112713499443340) (lf 882810539720867852) (lf 112713499443340) (lf 112713499443340)) (node (lf 7986896947) (lf 8117513241818613563434) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706439) (lf 918841536031588368) (lf 13892706439) (lf 13892706439)) (node (lf 134702591025331) (lf 837755298235498524) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415303) (lf 115457848393736) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950812216) (lf 909834881834975292) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12416458901) (lf 810743601377476654) (lf 12416458901) (lf 12416458901)) (node (lf 1126004372998078634) (lf 927853678659469352) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 138553297944780) (lf 127552744914956) (lf 138553297944780) (lf 138553297944780)) (node (lf 1007735) (lf 111063962566726) (lf 1007735) (lf 1007735))) (node (node (lf 1564833) (lf 981891933633462330) (lf 1564833) (lf 1564833)) (node (lf 12027736550504384708614) (lf 1135006070466052148) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66527500738601) (lf 1098959680724369428) (lf 66527500738601) (lf 66527500738601)) (lf 3178789))) (node (node (node (lf 1122437) (lf 3309923) (lf 1122437) (lf 1122437)) (node (lf 16040452263) (lf 9297969740255699828752) (lf 16040452263) (lf 16040452263)) (node (lf 47834460741651) (lf 122610311331932) (lf 47834460741651) (lf 47834460741651)) (node (lf 68727597867109) (lf 882803390747803698) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5570207763) (lf 878297595318222876) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730988573316399126) (lf 927827290783072284) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777879) (lf 747674507984289804) (lf 1777879) (lf 1777879)) (node (lf 141303956054201) (lf 990902974870536252) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3959660571) (lf 1116999921649516590) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311925) (lf 1080983764853276712) (lf 68723839311925) (lf 68723839311925)) (node (lf 942187) (lf 7231925398996240449556) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 8117513259410799607882) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319069) (lf 1080969474624847936) (lf 1319069) (lf 1319069)) (node (lf 15637979273) (lf 8855355989767643299894) (lf 15637979273) (lf 15637979273)) (node (lf 8255266891) (lf 1044926379994873894) (lf 8255266891) (lf 8255266891)) (lf 3326259)))) (node (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981531652258) (lf 1117005970372755534) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129207314784459) (lf 1116998268757901376) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449960527) (lf 9003001991155533185062) (lf 7449960527) (lf 7449960527))) (node (node (lf 1946263557) (lf 3449251) (lf 1946263557) (lf 1946263557)) (node (lf 102816619602099) (lf 9298239956233342550032) (lf 102816619602099) (lf 102816619602099)) (node (lf 51132995624981) (lf 747672312182259720) (lf 51132995624981) (lf 51132995624981)) (node (lf 1117027414004498612) (lf 7748515317645549535288) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10537312403) (lf 1116999920441557020) (lf 10537312403) (lf 10537312403)) (node (lf 66524279136297) (lf 918833285130780712) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029609626) (lf 828739304498331660) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315707) (lf 134148204101692) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280084) (lf 1135014320561684532) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705568800) (lf 7527109350565335220276) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047258181) (lf 1044916484390223892) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 972892975481421906) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 13221666949) (lf 13221666949)) (node (lf 58827831894059) (lf 1117024662070427760) (lf 58827831894059) (lf 58827831894059)) (node (lf 59929625468997) (lf 1080977167783460942) (lf 59929625468997) (lf 59929625468997)) (node (lf 13577380161132323242088) (lf 1044928579018129450) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140973579) (lf 878287698908119056) (lf 1140973579) (lf 1140973579)) (node (lf 7852171315) (lf 6862999529118679597084) (lf 7852171315) (lf 7852171315)) (node (lf 102762974726248130400632852) (lf 972852292208787464) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577650871) (lf 7969939296925250109496) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 113262784528424) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 102260219002920) (lf 1531963) (lf 1531963)) (node (lf 8389369933) (lf 882782500026875916) (lf 8389369933) (lf 8389369933)) (node (lf 114852565098911132447113276) (lf 8117513256112264724548) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 990879889489035404) (lf 1135007172595253302) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11953940565911115702338) (lf 8855355988668131672116) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 6912794663) (lf 127553281785876) (lf 6912794663) (lf 6912794663)) (lf 3522833))) (node (node (node (lf 1122313) (lf 3293533) (lf 1122313) (lf 1122313)) (node (lf 499725) (lf 918813493921382416) (lf 499725) (lf 499725)) (node (lf 61028197556295) (lf 105014501408806) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662547) (lf 1044928579286925354) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035172900632860393480) (lf 107212048072720) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134152768102578) (lf 7527136358968959959068) (lf 134152768102578) (lf 134152768102578)) (node (lf 135804116066455) (lf 9127690248) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554745) (lf 1044942872669356092) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14564139157) (lf 837765199141748782) (lf 14564139157) (lf 14564139157)) (node (lf 35738222026805) (lf 1080976068271767592) (lf 35738222026805) (lf 35738222026805)) (node (lf 138553297830044) (lf 9002956940865608237068) (lf 138553297830044) (lf 138553297830044)) (node (lf 2105595) (lf 120959567364166) (lf 2105595) (lf 2105595))) (node (node (lf 1826971) (lf 1116999922454822970) (lf 1826971) (lf 1826971)) (node (lf 15503909063) (lf 8855419039062914973748) (lf 15503909063) (lf 15503909063)) (node (lf 13282196226605860044840) (lf 765703203366191142) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3326245))) (node (node (node (lf 5033271307) (lf 3309929) (lf 5033271307) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 837748701165731856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 63228026183699) (lf 630578718649188360) (lf 63228026183699) (lf 63228026183699)) (node (lf 66528305913909) (lf 9002902918560800620594) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013707411) (lf 878301993364799516) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 1080949679992766492) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278219) (lf 747674511205515276) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812229816) (lf 15570108476) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10537361547) (lf 878301994975412276) (lf 10537361547) (lf 10537361547)) (node (lf 4094074909) (lf 1135043453861691432) (lf 4094074909) (lf 4094074909)) (node (lf 1990885) (lf 7969795161945964691476) (lf 1990885) (lf 1990885)) (node (lf 1056893) (lf 9003056054142271029322) (lf 1056893) (lf 1056893))) (node (node (lf 1581217) (lf 1135014321366990912) (lf 1581217) (lf 1581217)) (node (lf 127556637982856) (lf 864793388674187322) (lf 127556637982856) (lf 127556637982856)) (node (lf 16846250187) (lf 7748515307749944885286) (lf 16846250187) (lf 16846250187)) (lf 3506487))))))
set_option maxRecDepth 524288 in
private def p33723 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5ec38990fd88ea142287dc07921f307f40b450f78e360d5a87ac6290c4e165a879c39302760c22878c17d003d43be0f7853d21db1e1484986d321d7219c44ec89f113943a60f7853d0ad5439e2e385f09aa310d42218d50a1cb1fc440f50e39b623d2c24c8f44a1c3374c7a784a31f4921ae1d48031023621ac1e2448d8cd6123285fd0bf15ca0d8456d50df8ac61aec1ef84e69c0b158c7e990c70d76139a6b8cd711c32128c70250dd9b463c2c2518ee2891b042c24650db9a5233bc2518d20a1b31e342b5903d0f59435e4fd836313bd43561da86030b2d434e01d86f2879b00f41e6435987220d62868c1d103b205a2867d0c1219b07dc0ec81b8a197430c86350c98ec61d32863c04f044543162b085630911430e2e785cb0eed43060fb8168a17f0db41bc8c00a17b0edc080848ca1771c6c1ac502b8f2240aa85cc793074942de1db848ca16b01ac859c87f0f6721843d950b183fa05c2857c13b061d42b610185c7043d42ae1c781ff07493fae061838b0c3a1e2482486450fcf3fac3f350a9818609b2853c1f90aaa428a1adc39106b542961c8871b06b5428e0c081baa143180c049824e9a9b1dec33d873a9a7f167c2ee4d3d8c6a18c42cb43c187520f0269bcd371a7e34f421a8d629a7f34dc6a684331a7d353621c8d379a9e353421f8d36a13f1da43af8702a13b1df439d509b827a139221dc43b086e3d3284cc1d103b205aa413c861104d425e0e881d902e11f1643087c49f73192c324877690d720a43e3c80f0f8d1f262c285870e4d0b863c6836303da05ec1c4886310ca21ac45c88af10da200c3e48819205e067c7dc8295021e0c4c1704fd38ba23f4a84ac115033d1db63b6876b043609fa849c4f30ad542463c9874ca11f18741c680c304d542363be87090c1614cc39e8643211722b44578888873b1dfc1c381f506f60e72844c61d0c1a190a1cdc7810735421e3c4856ca10b046c14c87f10f81420e05d878f0eed420637186f50eed1fc645387f0a0ff07f483ec0cf01dd05ce2d585a71ea905be0b781d302e50bce1c582f2a0f7009c1e1806720f31ec44105037870e40da83bc027078541d61d9805501b20f92839c089085141c60c1817f085141be2b18fdd003e05f40f3506d902241ae45c87e6a0d3075c0f280eea0cf15b40ce906590ca418e45787c8a0c307fc82fc13d02e141763c4861b08ce191482dcfeb107d02ee38b87150b2d02de05b8007017508861018220a0b302242154fd384063f4a82bd0571e7234e47945057a0ae10dc21a8d58a0af3dcc2218d48a0ab17fc215842700321c742cb4cc99992335666f843519a9414e2d786ef0be141460e480e2a09f1c642a9874ca09b05e42854d39887a10d469c504b8c3a1912824c61d041e09b2236c56501b211b2823c089085941168228f3908823562822c43f088a34e2821cd551f26110c79b504183ea40dc81fc56d207b206481dc86d10d540e61c5831b206f07d41cf503583fa03bc0b58089206700ec07d801ea06304ec0ff832f02e140be389817b069140b61c887232057189c3bb50298ac20e443928776a04f19ac08582b0837f196c2cb86b10d3d06f60de81d1037d40962d0820aa04716fc02483d6a04307f407748a98fb21ec645487b0a03f011c03547058e361dda380c7050ec21c0280ec72f096e1a1a68dc2631a35406e01a80eb016940660c8811ca02f07dc0b648978162069c0d681e69107225c44150159d92098474950138d7e051c186501182aa05240f343c78b5200c425c83c6a01f164c2bf83cd88a60f32806c6690e4a0aca805c4a501ee0472804c6bf028e1392803c1ef039e15ac3e888b910c5401608e87c38fb622143e150038db61b9c3bb50018db21fec45c889a9fff1c6428e46f3810e02c2370c6e10de61dda7fcc3b51ff13ff62e382ff00ae088a7fdc1570296079a7fcc603012610aa7fbc72306ad3fd6043826f049903ee07e80fb03cd3fa626f86c08fc33fa43f0446d8c6e11b23a8c5650c6e11c23a7c74f0ebe1d427e8c20705b23f427f9c65505313fc609d832b02d13fbe2b2846c905f21844174fed84de0a327f5c8b9110d20c6453883090570ec41e6479f8f3e20aa7f4c8a710f520ee446883a9fcf0ec47f3487d827a079a3d1c7a310f920b63d1882c8fc722a43f14fe78b660f32419c0ff02551e9e3d388329fcb229c3f04fe3820204aa7f0c0e71fbf21a43ddc88d0f753f760a08145003d3f6e0a1813f003d3f6609c8137003d3f5e38c81830a393f56308809d08913f4e02d82229d7f158420c846c839b07340e4870b06961cf4750c803117222aa3d6c38707391eae30e8789018607cc2b6886310d21eb43d588570f76222c28580e3087a190a351c2d501fe0ac234ec6a30afe1a725f7cbef06460c541908b3697df3a845f7831716a53a8618c8325165d124e7508493094e3a7a750cea109363afa7e8c0ff0cc20ac27e7c1d303b206ea7e6c1f7027605c27e4c17f030610b23b2c7650ec60ecc1da84709f8707540ed81ba9ccf399c7e48fc29f833f0416182b91cd53f2e68982bf1a653f2616482b91ce9399e1618e669f8f11d45044fc58ece1d7c0c083589f873f0c733c2cf0576399a7e1ce61057e3a627e0ce6305763a427dfc05300ae079a7dec03b02553eee24a84a71b8d31e6012802f005631e27dcc1f50735) (ReplayFast.packedGroup 6 0x2f4067826b0c4a2f2a8d2c5c72347013c11051a183c205b28cfd13b0ad9414682881a0a33b18b4326519b8b8e08828ccc7810f59465e0c1851ea32b07248c9c61b08c946460ed80eea31f08d466f518d97ca2e9c8bb81f9015a45e28c5d15d22cd462620c851ea2d707bc8b551878c362f2a8c2d09322cd460e20c846ca2fb1df48be912aa2a31c2c456861d0476221c835880322a209aa0e6c70b0e7a0734455906b04d5191e0c687250a3d190632387550c8146060f6917ea2fb21944348885111645f28bfc78b0f5945f639e87590c8545ee32d869ea2f301e40775177817a03345c2861d22eb08ec13551738f7a20628b8d16722df14e45ea516d8f1a1eb28b5d12b22d341940d051678f1a40fc3d65165818a11928b1c7bb01c93afe0678ebea2c3222c322515f82ee06828aec53d17a9456e04480b8a2b30684832856ca2af0a1c5f251558e32147a448c81b1121454e8a5856ea2a307241a550fd82f21c2487e514f8c3619128a6c56d229740ec4475149907e1eda8a3c5c7218d451607291438f7e19128a0c7bb0f9544fe3848508a27b07840b8513b8e7a44e64428864a26f44ac7ef80e4a26b0f0c41387d2a267117422b84190ab5449643a8862a243060c5f050ef8f52218a7f0c1f3013a3f842b650ed809601340f350e38f4a1f4a865cfe1225542be07186430f7f1efc44850a98c5611ba44ac5a91129424e29d8bd4a11318ac326507b87b2139a83bc7092099419e06280e4a0ab1dfc2a1856aa08b042c33582b2a0870014008812aa06b0ed481a48978076225a170c52b05c11eae29387aaa083080c8925039840644820e1c6a7038540ae27990eca03b0e4c8574ff58406432a702c1ef20cd22f61d4907a917713cc87748b98406381245bcd6f21c522be3c29092915b1df484448a78b46407244fc387208122668229042887710f421d48938e2e40aa446c38d21510e6e1c3839a90db0ea483b48618f1a40e242ec3b520a920761028ff4873f0e1c1cf426b871a09aa20bc3ad082d0f5e1d583d685eb0e2c17a426d871a09b2134c38d04d1104e1d6841285ef0e2c17b42f187160bc21a3c389068d0e661c3839887870ea41e143bf87520efa1eac3ab07a91f4640e87d09037207440d480d903a2032400c81d10011fbe40e87ee8f7f20743df47cd90da1f3241ec86d1079211e4368846901f21b442e47bd90da1ef2001c80f00051f7e40787de8f6b203c3da47f7901e1fda3d2c8610f49217e430885e911722344454845911a21123f5c88d0fd5213644f884c90a7227c4294885915e22b242cc8af10b120e64578838900b22bc4024875917221d23d4c8b90f51215e45c8856909f22e4427483f917220fa401c8b910051fee45c87fa8d5b22143564879910a224a438c8a710e11e76453879c9097229c425475d917a1d7243bc8bb0eb921d645b875c8d5b2264356457990ea15e2439c8730af121c643885788fab21e42bc47d390ee15e20e7c7d3039d1f463ea81ce8f531f440e740038f52000a3d2c7a500051e863d080028f3b1e740015131807e20aa1a4c38906910d2e1c4834a882b0eb420a4411875a1042240c3af09013eee2578fbaa233081488c4dff83ea37fa87bc39121ed3ffe2b08ffea1730e3c85c512f8ed64322863c203218d0f361d883cca137158c84d50d5840a435285dc3912175429e05690a6a25b0cd4855512b83e6421a894c78d206d1db606a876ca0e30ed48385073876a41ca823c3b5208d0f1e1d483c6a01b081c806502f871240ba82cc3b520b1408e1d59022a01f00f48074ff787223fda7ebc5531fad09fe1ca827e88e315942384249840a0922126c2050499092e102824a8a33158428c442f876a10ba214c3b50851109e1da84268d47081c351446b8aca11aa234c56508d111be2b2846e86170e4c185430f87260c3a188c393062112261db848886bb0e441ae435787220d5a1aac39106a9088e1018222843f080c10f422584060892127c205049d0ab610382ac8563081c1584491876e1242245c3b709150876101821c89d3158c27444e78ac6139a272c56309c90c261c98308861b0e4c18642b5840e0ad2157c207055d0ace10382b284a3081412843e587660f92215c3b5085510b61da842c891f0edc24744e18ac61382271c56309c50e961c783a49d7f18ac75f45218ac2148228ec5610a39146e2b0851a8a3f158428f4fc9876a3f22889c3b322253cf61998f3ca21313dc88450c5876e4312850c205214140262b19008a04f081c81350138726404a7fec2031ff9449e01f8fe6a24b3f4c11185c70801448e2d785f10b0e1a6a890c13d1c0a05aa42ac86d10a91ff644f87fca23f06040da511d82b6057c20248958d0a0f144138894a23703d44354d719ad635c288cc2710116093288bc7c5112944562e785c70df9444e02d85d107c9444606a80d1003d0f161d483c4a21f162400a82209e7b0e4c35a813b061937fe3c6856a9adf35bc24b84b1095a369a6e2c363221535be6b784a5094236a26b7cdc509723cf2246c3b7091935ae6b58d6f097237fa6b5c4a5094235aa886c379221714f486c5109827a437a883c177033d44162528f3e9e8312e42528f4083871e1487f847510ae216445c88af10c6214484981c30999440e3c284f30a7a43a4880c1ef10de067c3e7c81d0f9d43660fa90d8a1ff)) (q (ReplayFast.packedGroup 6 0x149c1b0916680c7461c8f684d117b62ecc03191d122e20d845d3871b06b6021c05a803b23af07dc0dc518990a6219a8b8ca7503e62f6c5d9918722e22f028c3cbdb176629d48f684d103e6461c1b08ba70e36485c5f2818123b246245f0806323ae3e4a8ecc261230d46262688bdb1766461c1b08ba70e36018c8e8809514ea47b40f991890a3e2f2c203861b018a47ec2325187a3da13445ed8bb30f1a018c8e8809514ea07cc8b391bb018a476a5edc06323a2025453a921d05062f945958bdb23ba29d48f691d1012a018c90e828317ca2cac5ed91d9132e26648f681fb243a474405780a71fb20a0c5f28789071e018c04a8a7503e606e491e8261230e31d40f3523d932e26648f6921d23a202bc0538fd905062f943c4838f012a29d40f98c69112e09c48c3922784ae38e25edc7891dfa09845ed521da3da474404a8a75170a489c8ee91d1170a018c26891ed014e424438b871b049a2e9c11d8e39241709847294063a3a2025453a91ed09a207cc29185552416489c5e08bb3170a0a0c5f28b2b00c6432a8e8d1d1176648746938361174e134438d920b0526488e3c8874ca43b474453a809d17820a4c8f691d11766482c53a84d103e61e4490b876b0e2a1d3c22e864d0b621a7a905d1ed09a21e3453a81f30a4615542a991670ada2f041b08869013a2e9c3dd922703021c6c1ad80e3170a090c12080c5085a11b45e551ffa3fe08ec1248d08a3a347448f681fb244647e28ffcba7170a092411d825f1c7147e66aa825f1df9474653a91ed09a2148c2aa8bc1013a489c5c2828317ca183c6ac44d197d213445d98a7503e24612849ccdd0456325a268c4d1012a47b45f48a7523a22f941418b852126489a8e8cbe90efe29d426880950c1a2cac8498bdb83e615b4865924f10d1018e031920a9733094c78044d197d247b40fd8a7503e61dfc8ff856d10c62194835888509a22f943cc8283074a2e1459580c3244e0cbc5cc820f111a09a43ac825d04b21cf2268c77f14ea07cc8f681fb23fe15b4434888b10ca20e44338853071e183490e8643170a1d6c3ac86150c3647445e5836f0aca11b406c846f174e101c1e781811faa0f640f38bc117b604b420c84d117c211d45ea51ed94ea2b340f5923f17d248f45f2879123f22ecc1bc91eca4ab16bc34f5253a14211528f6d1ed22cd47e691f8be9247a2f9492980b714ea2b340f5809905062e1406180e30f7621a43db883f0f2247e48f686150ed61924315856921222f2c275845308ce0f3c1fd525394ea2b340f58099247a2f941418b850186038c3db906b1a4e494c8fcd23f17d248f45f2879114ea2b3404c91ed23f1494e30a826b24a3096c6ac523d94ea2b3404c863b24a22ecc14783790f16349c91e80b6a4a32cac91f8be90f2629d456691ed013207ac8b5912b219621a4130924f846a222c320523f94ea2b3404c81eb247e2ecc9258be505062e14061924d81c61eec43491f0a4970e143068f00a4933f7c8fa524790b22192922d1ed0ad9490e3d681a10f9a206291eca7503d646ec8b380c50a5648f45e55241818a038a91fca7503d6466440c87cd0f7a0df48fa80e320a22e14062854b0a6e2f2c5e0923da3062f8291dd1cf078948e630d80c5215d48de02f83fe80eb07e403a801f02fa047c0da51e982ee47a291ac61d20921f9c321523382fa05fc00f51218a46149c89052318c1e190a8f4c37123d148be28484970e6d48b630d84092459073e3dd81cea45b190c82d8464a45721644205229910e190a913c1f30186038c3db87bb20d621a42b687550efe09ac5f4823904762e9c912c1812149488e29181bb23b3060c8ec52218b661a7a90fc3cf08cd48763c481f3240e424c89552078c3a030c431886920d61eec445908f240e038a3d5c17b0e261eaa90dc7610ed21d328f7d1ef2255478e3c0837b23c5461e05e80d9230e42ba90cc71b0e99485e3c8874d0a4615548b3837b17d1485635b8776a4271024908c62508c9483e38f83590ccb19943bb520d8c4a09aa905c60f0f1244ac865886510d220e4445844b0c86190411a85ad0c32082c9018d3ea41307ec851520784ba190a8c2c37b230948162ee92038f461f62900c819207615ba8ffc5230a52448689081baa3fb030c30e90aea3330df48cc51fba292038a8fcc1eb071e0a0c5c28b2b0186038c3db87bb20d621a48f8856d17d21d54135888d047208ec1078ba717321c6c852835703a2077c85c82fd0eed47de1978b98a3eb030c07151f38ede09fa8f8c5430efe15b28f7c86911161eec431906b01861874825888d045e03928f6c5230a561d3438c8be0a3d705dc8f4c70b069521f62b1887ca3cf1e048f2c7ad0e7a221440951e383e202748dd51ab824a46aa8f0c23b0695477e42984cea3bb45bc5e051db979646248eccbe123af14945ea51898e32060c8c451d583ea459a8e9d1530c8547463c4913b2255473e3ef8828a39b3f7c2b751cba0d61eda8e4c1e102d1471e38984090a1547167ed830ea387150c8b551c18e4a14828b5c1ef013244ac8b5886903921eec07151bf8d5604d426751bd82760c328b2c61b22c946ee3d6917301c546e60c6851ea36f1cf48dac7cf116946ce72991b184c634228d7c17b0e260d2a685cd0b04c639628a0c1a12282038a8d6c17b0a1546ae08f801ea35307540f0816aa34f) (ReplayFast.packedGroup 6 0xa6c3fb87d4a5ab229440d839ea5a71e1c1cf52d18afa163434c411b90521f1c08d52cf8012005c05a52cd801e02d262fc395071e0a42629c7750ece314c62f52cb80d24b2685985da98c7318c12b8c6ea58f16ec2ed52c58cbe42da957d2af04154b0e32f8596a583163412852bfa0f20f1295ec027078a41e403452bb905e1f4a95cc8290f6a01aa95bc7b3203d4ad607f82b4a23712e488d52b3805e08c493f523b8b1a1a6a902d23b041522a602388a8914f4a644535203a406176a629d2b318a540962d09205204922a6454806aa5670e4c1ca90aca56317bc37d52af8fba209c1e152978b660f3262fc395071e4a5a62ec1e303ae05a2629cc5318ba095c62f4c53a10a314a956c3f302d54aae32f8698a553042c33582b4a54f16c4952c03d105542161c8839525391a1632a80f5210a0c7408d91170d094a8e33082aea54306cc7de529f95822afc1b28acea53b021c124529b8b76011c1eb47c3805e046c3e1820aa53321e43ed4c5398be098c62952978c9a0a2a94acb2306362eb2949c393072a4a46027821ca51f1874321528d86ee0e6a945c3890e1621d28ddc1f123754a2624384e88ccb19a433252878e161cf26c5cd8b05a23af23e0c7c10235455e2e99157080148460639210a50b04f40b5517d8a521c243bf81ef23e20e0c8be5283811a020c22b51b983e603148dc856ea50302b40fc81baa4ff01ac93ec8a9041549ee2e983fea4f30634392851ca30b1dfc8c252778192032c00f5173a2e60e7a93ac1770e160d22939c6bd062149c63bf85290ad949be293926d88123dc2920c1f3248149ae355813505e947ae1c2823b23d549a62a181a0a4cf19bc17252658a862dc262dc37118b5498e7ed801f05420c32819c087040a40ca930c1ef02f214ac8b4d1690ad5485e0f792169f6f498476786cf1f6d498636586d11da5497e85082050a42023c0c3824f0b1e007a8a7c5d9229d49760a384e8a4b71c248bc52598d4e1b5a7bdc17d03693cb669b843b1e5a110c7bd5257821204140f3524f8a7e15042938b04a48b14fc2a08539160548fe19a8168a47b0e440c081e6a47306041ad51df826a1aac8ef881484b309343178258a2db18dc06c846e900b07d411d83610e2605ec8b6834b100a204a836d06d04d548d60fa916ca35b1c4c8d6522d830242ea914c6610d3d48760bc85312129485e0bb87130a56336e1a58cdb0341483e43a9228a0a307ac3de87cd20a147ee04d91faa3df07ac3c4853d23dd47fe06291fb83d649328fbcfdf01c547b63c481f32471073e0e780e2a3bb00d405851d1a3a2061c15651db808a08528e8d02723a20aba8ecc7090e794746334851ca01b1da4806830ca37311948dbc84510d1469e14b902ea33f03fc156518d828e139a8c5c13d09cd461e29d8be8a30b15ac8bed1390e75073611d81cca2f31dfc8cf5177876e0ed428d5171830206e28b7c4210316147a8aec77d03d6183404c90aea2af017c07251218a3e076c7f750f1a36a068266dc7cd1015316e0bb870b236e06825f4c60d22f92f9601d80b097c304f483d4bd582f214225e5c1db0a3d2f06327887090431e8c4104bb38aca11bc0f383dd21e12e9e1c8920e970b00dc876801e96570f642344999a27215aa4cbc0c704724832443ccc1045237d241ec25d1e2d13461bc924284b3180c7f740759fa6100a031c06309a209645d98075015a03ac5e08b2b107a45bc3c68cdb0462227a41ec06304b22ecc268878d00ea03ac05480a31332265c29181b3113e0c4c7ec90c080eb09645d9806309a207e403a8be5050a2e1441e90a303762e9c0bf83610476092471c483d80c601d45f28285170a09645d984d1107a07e429185550aa647545e08be106c22e9c38d807922ad01d612c8bb309a207d403181f90c7601d48518ba706c247548b6912110222f04835918c80eb20f45e58259176613443c681f500c626644cb85230aaa47542b68bc106c221a43078ba71116060485286430c3a2e14037824100e920f65f48259176607d48c2425980c613440fc8999132e0e3c143828117ca2e1430e8259015a028c05480e91782183c7ec87890c86223c443903b107a41ac5ea8c5b0a4e2f842b0818303cd316e2b68efd038a094c1354bd589a2018c0568bc1012a07e429181b30356159c2258bd503ce12bc62d425980c60a1c5f28281170a18741c68b2b09a207e412c90b90f1245745e091210c1e190c447903b0ada071491a91f6a2bb2e1403184d103f2155485381bb174e05fc8ff4bcb89a21e2403181f901de41f405e8fc3179615542a98bc117c2183c916425997d2018c26881f904b245e2456c13b02d90966031828717ca0a045c288ad11122214443906b0c1a1df426881db1f8645dc8d38523174e08e41ad87070e7a0964928515780c603bc83e80bd03b62f2c1ad9213047221243f791a6959b15f42c6869e89a3018c56684d106f22ecc1438be505022e1430e878903de0984321888f207645742b644d1959a07bc268918b17652f6e12682490c0646e2268cacd00c613440f78793050e0a045f28b2b170a1e245ed80eb197a08d4825888f207649125edcd2704c63c02268c4d117d129d63088f0089a32b340f78acd23e2018c434886f1116206c8cc8bb305022e14456915680c729d48f681f317b62ecc8c38bc100c6060c0c08be1174e))) (q (q (ReplayFast.packedGroup 6 0x36c0f34a4d83de293297dc7850cfe14e497d54178a9e147aa0ac53f0acd504e33f867b16e150460f79410a69f4d3c2b454118ad22194050906326ad4fce27393f309c1503e045824ca81b42dc2904c3d987a19fc5e1522ba38e48ac90951b58e7646d40cf540b8d02018a4ccc999250d0bce3fe82f2a5f74bec2b3540988ea3e22a03c553232d50163c2856ea807005c00880daa8030a7c8094147828e0c429ffc99926094ff62a0809b1aa94fee09a84cca20344042b65065a0ca15aa9fcc78516f54d3e832934e8fcb1f9497a53f78efe14ec2b553f58a860df49db53f38282123a9f8c29f21754fbe050854122bd4fb60ec83108f4301a43d887a0a2bf07bc1b6915ea07f1e3481f938ca7d71e242b753e98f12159a93ec7fd05e9019693e8064a7cf16ec81250b3808e42cc96353e5869a079a9f1c10703cd4f861ba93b6a7bf06340c2848ea7bb051c18753db8066082a9ecc0250056321206fcfdf01bd4bd62df92f4a003400493553d7852e39aa9eac12717c94bc699b932ea1e307b41be839a995705e487891d8834b4bc464782bd1955068e0d181c1034931b63b5876318d94f4e08a9102a7a32d4418e8b34a79f015c11153cd88aa02d29e5cc2f0c1a30ca9e4c54f0e8d4f1e61d84f118694f160c6835ca787016c1105079a0f201b29dec05727794f06306860f16c54efe02293a68fc316f499787e10bb54cc633d9330a5671aa495953138ef619ec36b5023800a4c4a417c43510d91f963f2882f20454ef617f8222a40307d490053bb8d521b5a9dcc0ff05614ede6ff903d271948063c69201271942ce8598068a76b05dc80353b38d9a3eba9d8c71322494ebe00b80b08923495c24853ada63a15ba9d5c6a90db14ea616a81b4a74f009c034907910d94e96875856ea74706041ac53a188a241629cfc087016931660d98c58a73b3d547c084371acd4e6e01a80b4a73307e40da539796be18445be482190420f0a9cacb55070a2aa29c2c00f04994c7e08a8e04a5ef15fc2bd82f925ae004415a50c5894a4c7a342d0c525ed0b2e1658684a6ab1adc9c252fd8a4a4d52959c77b25f9496e294925aa5270b1c959526983de49a28a8c36f22a1070e27881c29feb4a4c7fa537183de4dc29b5c1f326d54d5e2959356a677168499d539381d647729a1c02f26851c161c88704a47f07fc91f5213818e484a8e3c17b238d4e460f891f4a3870e148e1516783e6459a87ec53121f941261c69048a71316b49c4538f86f246028edc22f23b54a2635b9288a4eb0dc493a519983da46628f8c1ef23e14e363c68398a717033c854512d8f2644b27ebc5611fad4e2601983c2a70f00f4227915aa70b16542c98fdd003e0f84273538381f604aa9c0c41d01a611aa8c6c6bf23194dfe2e085c30eed4df633082d70d3d4b8e2e392e2a5fb13cc97e537b8d520bca9bcc56d236e119a9bbc1830a394b662fd842e80ab01540f34463818a118a6bfc2cd057635fa73fc1f90196079a6dacdb5057a0b447434db5a5b2370a6bccd79057e0af46da4d799af20b4473f5375a1863efc11153738cca0aca9b8c52b0ad54d36278934c9def4dc421f84351ded4dc676e84391dad0b4e14b82d2a6df18bc2cb536d8ed63fba9b5c0c323ee44aa268c1ef0f1a134244fc78d113d4da6306877d0c854d9e062861b08cd4d963308698a6c70244289842ca6c3021c127535f8f1e1bea9aec1f9015a41f29adc1fb07494d6630d930aa6af05e49a7535589da43fc9238568a6a707bc0cf535183e649c29a7c1ef03414d363c29258a69721bc40d9128a6930b5c1585347865e05b25b4c4f116d140160179005041531d62d085da98d331d41308c68a68b213c44d5343858e082a9a0c78524c14cfe043826f04914a5694a8b94a67b0be419e41178fba1f1408b533b846a082a94cd29904154ce641188830c254cde7f287aea40b00cc9025335810e093293fc04524fd4cce0ae83fea19707cc86553318cfe312a997c5bd008a08bc109532d8d5221d2995c1f50f1a0e7c81e8dfea6530f9c0b5447f8f3a11fc43851cd818a07cc8e680e4a64f03fc1595325a296190a991c4fb0d394c8633080ff05b20aca98fc653222e402a98ed0eb0db14c6e40f83bea633099c06e8288a62f024c301842ea62b19841595313801e02c2988c7550ad9445e88b8686a41b031c906506d83de4c242b650378f1a40dc063862520d94c3e3c5861b03e24c3640b839ea6171e248959309a29619128b0c0451179205e8b08816a18b197c862530785a2082a982c77f0e814c0e03c8292a6032c0c2948afca5ff1c940c6835aa3cb1e0438491e4a5fb14ec33c88af25f743ac36b52f98f2a1c0a382c7910e09208641085daa5ef495c85b519183a2464297ac04904254bce12a8ca6a5e30afc1688c86a5df163412752ed8f2a1bec975c76f0c994ba638c8518a5cf161411052e58c0610b2971c26f04414b860b2815303cd4b7e2ab81830abd4b762ab855f25b7060c29052d9857e35ea96bc2f90445497638d8748a3b716f48ed5243827a138a914c7690ec231b634b874898cb0244049835a98c71afc92e405187ca01442024c6185b248a262cc03b0256315e00b80b898ab315c8428c62914b07b492147f78fee3154452908518c1229612b8c6c8fef1fdc1308c588fef094c130908518c91f5640d88a48537) (ReplayFast.packedGroup 6 0x148c86c54f9a9f253ee6738ceca9f34cac55453b5863a2cca992c135276938763c4932527d1326e64d8235045238722e5c5cb043d53b66f98229197d45363c4914d0c85539e14f90f6a9c3095c71851b184ae46c2673cce718f552e62d0804700c92cc65b08b47063a2cc264fd4b90462089c64f54b9996e08a46f64e339a3e09547194ce784c652e264ccce70456326263dc26318f552e611494e0a74b384c1148cdea2ff396412a8d6099db45fc710822919d945fe11a822b193d41bea5690b0912322448bf4deb83ea07bc5544891912252e2674c25f04a633ca64dcc9b045633a2665d12d199533f61148cfc9b2314945584ccb98da332c1454d8d845235c2665c0cd204132767ec90f898db31b43b5876319963274a184d89992653b2665c76b0ede1dd43b98fb90c5618a41ff83b32862332ca774cd19b1236442508d8c90d703dc251886a996b1d2464ed2970e9931b63b5876319a231b4229874c992737ac6498233044e3272649cc93196937ae1188dea98db31b4a18869326de539c1ff85c9076618dc66593a49bd708d41148dea99a331b49529431225e53e40d58cd092a32544497831d126d334605180a918da1a4c9b7868f0eea1dcc1ff83b320de004c8968cd0a0df18cc837947d1fb239fa837c3b3014602a40fc83e101d241baa7ccc6d28625304a14868f0c66514c349936f07fe1724a3054f78b42169c2d68f5099cb172c1104cd187fe1724a3086370515332e0099460992708ac6494c8f991e12e42518ec4991f3a9c2528e9e8103012404090e2991b37b412b8dd89913332c6448c8d0942323a665cccb0972128c6724ccb99a2129466554dd84525372a7ac6550d0d315e0048c56a9e732941158c909bef194c3434cc39bee330c1158c949bef08a411a8df6a9b708a4a6d534f83de4d3aa78c76b0ec61d24a77cc6d0d1e43d2a63c363298d4f469e88b7aa9db25044a784f3128224d44788dc5126153ae66c82291c1953a6a748c978462325aa74cde7045232c2a71ceb91bce08bc6585093a9c6424a64bc227192d539e896828aa9cb08d41148ddca9c708d41148e1098f7095c63d54e184ae33caa6fc2551cbd4bce9798c84a9bb01140324d0b84ae342aa6dc04529b3169c032c02500c9535e7ec8170a0f312542568ce490db21b401390789f5f094c7884fa99f523d247aa84971e853ea67d78495095a3ea27d7cfaf09423e7a9f1c20727c5535602380451c11225601884b91129524e3359492a9a700bc64454d18b4e082a036c02500d9328612b8ca09c5b095c7164e07808e011470354cf863a227a9d2c76b0ec61d2463693a4a3031e2498448178f16205c8c0505f89ee417aa66c52b185951060fe80ef295a5102a65c76b01de4644064946506b553262798aeaa98f05dc45251d38f12474a697c2631a5d531669882551c81530e92b848aa983002c00c80b8a3a7183c8e954bf84764832a5ecdc7094236aa9dfc5ad277d52ee3c5839ea9731e2c32154b7a7d2452e8a58640a96b1e248e954b383ea52c63c6856f207a48d2a57c6930dfd50e687b9439217552b60e981e101dd52ae35384c8a9530ecc1d88400a94f0ecc1d883fca94b1c240bc85370a114e963478d3ca2b314fc2b64f2f8f0a13c49d2934c9e5b0ac42c98fd890030e243548319052e1d74400880d06934dec0e383489a6f07cc8ac44458cf213cc29d9184887734dc796843b088a11047975159813615048ac42158092085286fd0df0b2d528e34782e4a9430da41b58ae68f8f1f1c440549f806a02caa4ec2cd1b85526e75c86cb1d79526675a8f910d9a3e32730cd87057a3982a4bc1f50add52564428736a7c74f8c00f40df81be15b29d6c7850d4e13c49d64be189ee2f82a49c10b091d524609390c0a91f156c22a548d824e0b9aa2ac29f28aa0d62a45c2a705b929ee3538a7aa9133cd47c784351edd521e1ee805ca90b0d3416f548382ee4d3a4ccc54313314ea60c093a906b14f8e3ba877302064f8a743c2bb1d0d520673582bf1e0551fe34f8746a8fb17241f2547b8c16496aa3cc661056151de067846aa8eb032c02e54738b4e4a4aa38c5fd04a136de6db8dc1086a3692a37c35f06ea0ddc56e546d8b4a4e9aa35c5fb085551a6042808303cd519e01e80b0a8cb17f412654638a822d62a30c3ff080a13dc1f2545f811e079aa2ec4f7231550fe7ec943f003d4bee27992faa8b713c409a944ea8b3069c05c5457853e42eca2ac1d90619514e002800f01714ec69d89370a8a314fc2948bbca89f14ac0bc9006a0cb150c8329268a89b07cc959544b8bfa092aa24c4091ee5511e306860f1785511615393a2a887081c188521d86ea4872028c05107f551060b48121025249daa1fc12102d10a8e19582a2a87b07cc2b753e1a5fe15623eac32327c10e6e0f6837d07361f54a15543b8b0e163431c4143861a0c2c0a18220a873062412651b58a9246d284ac17706d242523fac0690f661fd2a1bc181053e0d62a1ac203040e0c2aa19c5fd266950c63b587630e9150be945870b06e222ac39d536f8b8217c2319c63326dd50b61538358a8571dec33c86d69b97372c24a8daea853003400d80b8a84f0edc1d984e0a84b06ac05c5423863a4eaaa10c13b066642c2151c2a323791bf619686fca83f197c34f54158efe5052a0ec183036d506e33c873aa833)) (q (ReplayFast.packedGroup 6 0x18ac890545b8f0a516aa16c71f2859561638d9090ab0715ec2c386a0a70b087c10e8585270956061c08be8a297452c895557f86d60462abac7972ae955f63c2856ca8bf0924045945eaaf70c9c894553d8c3a54ce3c49309209554363c49207209533466c784a31d49323e6478cd0987b54cca058c3ca7ff279c4f2801e9def3bdc780537b8762415a14cc0f9053113fe2c08593127628445038a0f1426282c2ec86790d3213fa989d56f05bd30161bd836118094a66a1384e503ce040493b4e79aa7a39e415e8db09abf12542568d5ea07b183c3088c4a9f3f16142be85f09d1716242c085f09bef162c2c185f09b9f0814a864dcba0123f4a6bed18d25124f0a63bc2a1061131be91981b498ab31541318c6e98d716f42ed480187220e4c16a82ac8ff300dc9c181a920211f1e3e38dcf1e92128c7cf47c79b9612bc24c8f428c7b2bac2a18c32890316ac94c8df6869331ac1308c76868f1dfc9ff42f181ee1294329848085a70b4c6c284a11af90b4e25c84a31d1504be227803d0165046618c82970e161dec33d834911561ce408c880704ae0d1a08cc67b0e161dec14b8319069222ac39c873b0d52226c36a859b0ff20b4c989802f0ffa0bc49bd822b0b7a04bc400863d0956150c08c87c70bb50d263fd880306912f56825903d297514be29790fe8a6314c45ea485190b221428b4c1ef22d1559e27b909a8317062cab3545d8d665172abcc13d2aef07dc0b5557586624d6a1cdc31d073555c60c691c1091a55c2ab9c18d2ae31c941ac556b867642aa83dc6b309ea41ea595d56b08322caaab7c5830b2a1a62ab6c5af0d3155ae3b78be0aad30f645f0876f08d1559e0c3801eaacb0ce40b7555d883e55729b6c1d903c24db4290556388d251dc315828caac311a4235876f03c213a2aafc1db0a4155762a78454aab71c642904bcb88d211ac3b58bcaa38306348e0471d8e3a1c842cb55598c563fbaaabc0cf08dd55562e186b70b2d554e1379288aaa31e54326554f8f2a1acc37d554d8f6601b2aa5c08901695526133828caa8f020c0448feea68708cc9a155458202007a86fc3b10792437a95cc0270a1f4ae41e142998cb20a62245c50f091e122c35b918a80df01bc85855438c3614f48365541a7d64624267503f83ea40fa972c3930d6a1dda2f4c09325c9178e2f485e30b2d54fe005801901693efe7df8224aa7b0b4415f8d76aa771aec27355398cca0abaa9bd537145a291433f899eaa6f502c515867b1319502e33c940a8cc7199c3318776aa6b1adc3bb866709d154ce6198bb90cf630c2750c5c704450d2e750834a8cbb1dec38591e91d421cea32dc65d0cb61ddaa98c1eb070a02640d0552f8e360d72a96c7090a5e1cdaa95c1f106f61eb2a94c5ef0c99549e0f8952586c21eb2a91c359021a1c9438f8488aa431894107888caa3f1ac43578596aa3b1e5c19b935aaa37186c321517383e245ca9f9c1f1018a1e2c30d9144a6bf0ccc80e535d8bde4be28b9d17301c947ce06c863723e611b27e4c5e71f914b5638c87150ed213d49af869127e60f7c05d504b8f1250f2824c78506464b549a64fc98bda02ea5d9c3d922d91f9e2ec87830186412c3f390488fef1e0ca1e886710d2227444586d30eb619122b2c0cf27160ecc3158fef0aca1e440fc83d907b619341f885ef01de4d7405180a90fee546c7e4858d0b221b047ed8bb29f933f2482381e71fae198c09d86c0aa371e4444987770e32411a3fbc0950fed5466345935eaa2f1acc27355118b9a1ddaa87c57d0b1a5442a09d4132a1d545684c81b6aa27049408f83952222079c0bf91aaaa231c5ca3f550f80c62dbc3408b7eaa1b080c13f51f3a14209fa7d9d1f306213e9e1b5837717fd3dfe0f887ac89ff3dfc7d984ff1f4d082e09d8168822f00bc08b820a9ea70ed41d884549a17342c7a9550b8cc20ad2796c207026e04ec7965501a6c254041275509866a4d6aa83c76b0ebe1932a82c5e50bd602ea908c5e90bc602ea423d20d2422211c3f655038b5a128c07b87c2aa03023c0dd506d8f1241b2a22c365154d2cee5548b5506e22cea571c53d0a4a2b8a6c8c53d1b21070e29281c2a677009499d42a38d720a8aa03c71f28894f7638c9406a7871afc9ee52898ba24f0a5fcc141251111fe1d7847e97d718dc315828a96632cc45fc8beb18252fe618d832717f12fae18f8beaa30346049f554ff9d7208ac6f354fd9d7634642218e9ca9f71e142b5528183064a02a7cc2271c2111062208d18a9bf46c4a6251b3a36246cc12a8d58a2b711448ad54cba9be35927c6ce0d04563e32597c14f03cd18e603c8b2e8b83170431c544187b246329ccc8b71ade12bc24a8dcc9be73c3c1158df2a64b2b842958c1aa55f12a42538f3aa2ff37c41158efe9bab013c6724d898b5a00cc9574d0b9f4e128c6ea4c6d86f227ba5a6cf1d045637ea597cb2f18da52b45a690b09997342c8bf4b4d98da52b45978b4d03fa05aa5a6c76b0ec60b6c3a44b2f999618b4315862918da1dd43b587730ede52b47dc828703fa13ec07794cb01963394a3083b1165e5104a488d88965f332c636876b0ede1dd43b98fb903fa03bc065862d19ca189c88c80bd299613dc27d8287232213ac189912f0656057c2918b2f273253e2597c523165e0de4a7e4b2fa9f62cbc5a98b3b169a0e2c3c29324a9fb) (q (ReplayFast.packedGroup 6 0x16249ad87610ebe1e5c34c8b4d04de088c91c91bd291a0aca5a6c761203a586c74581270b26160434c801d2a6e0ac47e28e671256260c4cf836f169957de0c082b4a79b07ec85c44ff85060e8c27f833b002a1624745961903f6006c2c793cd0372076c0c0824f04fe57dca1853cd87620ecc0af815b080113fe14183b50762003400d81fb09fe4f340dd44ffa2ee0ec41da83b72c36069c22d843b06763a2c27f561b80360ec400683b5279a06f2b0cc32f0445585e7c98f371ee310d47b84f278ac2006c00680b11e4d583651f8f2f146157ee47f8c63122952d604c91fea7fb0ed41db92e8a2bb186ca5a4f279f560ec41da845b087624ec501890b018a0a0c507861b22ba284c89682091311353e062861b22b934962a1853b122515862b0862d2bf51bf600d800d0169158646a8fab13d658344f385930b020ec41d983b5076e07cc9fe85231a4a27d48e089c51a9e15844ff877f0e1615b443288850dfa117cb0b89fb13de1a6433c8737086a3c9ab0bd5fb0bde5544afd46fda7fa148c46a960d13ce07cc2b089ff0efe15b4432888510c60edc1da8d2513ea47044e295fb25161a9487789fb2c2e27c435589a70bde1e54308870b0e7a1cdc1b5866f0dfa261ab0bd0ef13f658561db95a2a1df0ecc1db86a90d4e269c63189f08ac30edc1da8d2513ea47044e283890ac24ff429188d503e63eac4f5960d13ce57ec06283950f223f5c38c89070eee27bc0bb90ef13f61e1427995d4a1df4b9435989a713e213b409a90ef0ad1353e69289f527fa148c46a81f31f5627acb0689e7018a006c00683b5076e20dc6a784472c2a1d543bf846513fe20fc7eb8863016627bc2b484951a95585646a8fab13d64ff429181f31a9e584c2b64d4f91aa583404e89e6906f20dc41d883f10d24c442324d259f5627acb0689e70812235400d800d076a02d404e8d4f04c234929fecfab13d6583446a89e7003600341da926f13ea45dc48380b327f958361da83b12c1a1152b09c8690f764902b08d17713e9583e2a889f513de19e4a96560dac1a57ecb0795298f2a54a2b07c55513fe15444fa89ef0b2616044fd86990cf2583a132c2652481583e1db9609281227c2b06c01b076200341da80b108ad46d608a86812369582e27189f0ac130ecc1db9605827a13dc27155fbabf65812b03c5d926b158161d883b3294e0ffc27d8e8aabf727e446a8fab13d6031402f95fb13fe58144fa81f301ca1eec434912b0a4a27bab02c3b5076e4f7438c89070a32148c2a789e70136432ab01c55122ed57ee02f89f91f5657ec4f556018c16190a7d5c6371f5557fe4e287092bfb47044fa55fb818a07cc07287bb10d244ac9a891f10a4627d48bb89069f570ecc1da80d908e13e761d883b71f3a3d1c2508faaabf3396c78b82571c79396e12982611cb557de2c985812ad6542434f5177830645daafac5450a5a28f2af9d5ed122557c61d983b50c2a186c2388a14abdf18ac23451cba482472c90655edabca076c0c18a2707620ecc1da846b142a49bc22a8a06abcf0ecc1da80c3018a579aaf2d5e52bd626323a8c0d90ea157ae0fb8127037157a64d78c631445579e50a875112d557961048942a22b1ad418591150285048e0be81230371553e2f784f52a9d578e0fd81b8abc30ccc45655df83ee48f2a0ec1f7283957761b28444abb736841688f1eabb31a5438055d7865e43caaeac1770a820db40509168836f40440db55d3865e4f0aae8c53d22d1573e79a8f91097236eaae6c1ef0a564402ae5c365250d2bf629385410a722bf2ae4c091085d56a629f853916e14b0e1d983df258656a2ae3c53b16c55066a349418a7cb13cc591430386064f92ae2caff183a4fd462555c38f1e1c0aae0c50d0ab556fe34a85b488ef11b423b523b8afa48eaadec10b20113ab621a8eaca08b41140c49010ab771e3c35055b98cbe123aadbc08b011a1812adac76f0ec61c0a9d9c68b0d22165a7d6d3b31f5956ce0fb951302d92dd627984ed16e949763c9925cab633a7c24b8ea6ab5f36c42548daaab5b093412495ab8c020d62ad4c6b309c9569e9b282dc890f0ecc1ef814109ca121c2cb402d805a29762cf85bd1041296e52e831d14b548162d69204ab4b18aca3e40cf819e5562ad1c13d0d6613e427255a183de14ac2b654058b8e1e9294dc60f0a824532845c55508b9372e18f8b90905b07cca02463fa11618fa3d2c13b279d051e35f81468beb07fc10544779b96444a1d7c0470b760ebc010859b00fa17d443987d3105a1e9423b929a8a2317fc288842cab3f024c301824cab3b198c2474e758b661a826c2cd85057a0b3473a4d859b460aec6c25413856e504aacdcf1909723b729afc6b526bd566627786d8ab2f05dc1b881a0995714dc655556b8f2e55aaacac0b1236552862be858d0d4151be0dc929703694a7e94f946f29422b52ac9cba906c22ed27f9cfe705c903c6078848e84231fc432a80f510e21e741088ff2a42b00c408d45638ac64852ac8c665056955167338062aa03151c84a485b81422292422c4090e2605ec8e3958710b607144228464a5cf09d411044df89be0f927e7cfcf1f8607dc91e9500903b00dcaa240e784de4b9c40e40e181c20714073558f83ae078c0b5558d83b20d62ac5c78102f214dc45255898a4e1024ac3c56d248e142a890c4190a9e) (ReplayFast.packedGroup 6 0xedc04e91f523961edc11d883f138a484cafe432d8a5a484c2048841107e20dc42c8863088e15b42b484950ea614120e6c9db120e073421d87370aa20cb2407c1f301c51cde39b89f5132a1dfc19b8963003a005400d800d11aa07cc2b6886310d220fc3dd89e713d6484c9ff880f1a9d279e2b081cd0c1a27e2407c0c3101d10ee21d899593b6241c29185292c2122262b089ea901f025407147378e6e07341d883b508ae0cb221dc77f066e258c21d80950e6e423446a4737839a276c48380ad065b18444f341cd93de276c48381cd22ee27d42948e9f0efe35ac19b8963071a0cb443b88752076203c455856d0ace1cdc0e084970a110cb64ed8907039a45dc4fa8529111227e43bf8d6b0d4a43bc87e89fb0ace218c4328857110a1cdc3378681130e0cb4aa789f0839b073474f888913f21dfc4ed89071ad60cdc4b1838d076e148c2a889f513de46d4b07873713f619bc340898723ee218c42b8875132a0cb63ca83370d5614bc4d389c5065a0a7c88a51f78a4635ac3bf91b50e6e27bc1d883b70ace12b424b8f32a36b27bc2918e9f0efe35ac19b8963071a22cc455903b10ea159c35290fd89d613b4a1389f0839b279c44489f913b6241c0e6917713ea0ed42b0926f13d5073639481cd09fa155a846c0c31c3b07cc8fb856c839b27d419b896313b6241c1da83b725b61dac1d9846913d618948e089c5066e279c29f877f12c60dbc0e64889866e258c1d983b5076e43f4291908d28ee27ac44489e7289227d48e091511389222687e8523066e258c30e877f13b6241c6b5855113ea27bc321914d1c3a223c44481c1101e221491750fd93b6241c8bb89f50a523e4a846c33712c6187467e88d49ad70ed41db870b2bfd276e74f89db13f61dec877833712c60e341da83b703de150c6b5856b10c640ec43b928b2bfd3a7e19b896307660ed430a862508d227aa6b5c4f118b758244f849db8a8607bc3bf8337002a0ec42c483b5076e27bc4ed91c1138a05dc1b8870b236a261cb0a89f109da15ac8c2886310ca200c831927526a60a5408784a509723cf419c8e9f044a269c1758d6a93b727bc1db89f5129a2656ad189f0929b150c0f7877f09da43f4923856a91930ec41da942920ad15861d983b52bdd0cde19b828113de23244838fab13d60cdc1d883b3050a15844fc927b2a85232619b8285066e0a0446489ff13f23eac4f583b5076e25348e089f5127e279c30683b5289125364ff89f90efa186c4e2836f127e279c9b4908d111227d444291770a4641b249fc3b1076a02b422b48c9866e0a041da93dd13ea3eac4f5828513f213fc4f3860f289115861d883b501d6115c82b89e689ff0ec41da80ad0aaa116a21dc3b1076a116c21d89e6866f3eac2c9801d0ac213fc4648337127e0ba462d82b10506276c4a689952752223c4ca898b0c36006c2c7800d26d257dc4cf53a98a464ea24a6c2090b260ba400e82b1001a006c2c7894d2bef48b42aa824f016a46ca4a6c8c9129a148cac08954a28b006c05a4d4f87620ed422b49db93b6316e14182e9225a23242918d4f2a3a07ec2c9801d066a049c62d82dd2bee06d26a7cfab121e581c49149bd8f06031430d85d9228924fe2b084ff066e24fc46485231f5658346a788ff135a547414189bd1372186c49785d926155836896893e9a9f158419b84ff1192148c7d58d4f121e248c1419607923a186c9b4888f275340ec8954d4f8ac20ca4a8e85930b021a64a464c5b8b2616040d9869905cd24fe49f89db18b60cbc4bf8209125d316e46485231f560a0c9ad879718b60ecc1db8a43132a28fc4a689b903e619ec1928c632c19316e62d860d17d20e044c5861b19fb07cc8a64c5b94422914b038954927f24fc4edc8fb041223ca49fc01b076200341da8555279a02d482b832f13510cde2b084ff066e0a0c46480990322006c00680b103d6148c7d583b5076e24fc50e8a43018a038c3dc90632a62565c0bc89db238228e249fc8c9013207ac2918fab127e316c51089e3018a05dc1b6914098b702640f5877d0c1a316c6a789cc927f0edc1da91c103220ec41da84570ab90cde2b084ff1192148c141937b0322006c00680b103d63eac1da83b7013224fc50e92410f721eec831886922be15b44ed961923820cdc51c899506fe4d5a49fc0991f5633f49d4893e99fb026400a858906760cbc7458223219608d467e53a9a4823f7c895537b8f2642aa98ec3b526f52326464828311cd2326464956b11d541b63069286919b233463188e09193148c46488bf1f56236c30d88c30bb241b2793c1d1074923267d588db0a46164c00e801b001a0ed41db81fb1e4e23341c588c911d61e14354828311ce186caba886310ea1c1c98e92db11a2238c0c0870906b223bc1588555279a02d49d455758f0a159c278960911c14c761da83b70e0e1c4c96d88e29193230ca8e820911913c9e793957511d53c9e1d983b718c623840fd8fab11b613c479388c9065242e414188ef11ce186c3068e1c9e4f0ecc1db8c6311c21a9c278878511860c9414188e70bb24c742b344ff8ac213fc141956b11d6239c79385d911853c9e4738fab11b6237c47587830c3613cc7939309a612159a793c53d0a4a22fc8bb88e289ff158427f8f26ac331e143c48a3e969b33b464d8735198513fe27f93cd0506164c00e80150b02))))) (q (q (q (ReplayFast.packedGroup 6 0x13b423080950a4613ac1d883b307fa017c03c90cb11bd271627583b1076627146e88a331a51352e1be958a9a5334a40e6956b1b2534a66c98d29131e118429184eb0b2600746a78d4b056226c46af835f06ea274c91689149a971b0c23084eb1a963b9448a4d4f931e148c2c9801d076a0edc51a83771abe26c479e82b32382156c6a5c1b303625782694c46109d60ec41db8d9314460ce44a28d2911aa1a4c35a8d4b063626c2694c0950a4628d46948915036606c4af089b106f6357a694c37d1a52529c50b807923fe23826a5d5b1095a12547624d4383ee06d469dc1d902d928ce27690a693d71854234446188c227ac5194d3586fa39b2691c0bd2bcd28ce6a7846109da281a4f5c3b107660edc51989eb1a8610f469a8d3a94670ecc1db8a331a4610dc6ae84c31a8d34d62618d349a870ec41d983b5076e3a7a4f5c443086a27aa519c3b107660edc7a184c31e4927ae1d983b5076e350c2618d4a88c313ac4ff8a2308c20a5429184eb09e628cc79e89b113d624540f78c6d1abe0cdc0e68d950e6e01e41438a17295228c42e995429b2b25b429188e11b2a52a42f7828c9b2b030c02f80e5128a1edc3dd820f20d621a4988826c9abf251418d903e98db55ac0e6837d06ea28d44c7869306720b7a230cdd118da118448a89eb93d628d42c985811446357c6c98d950d4254747ac4d95946a0ec41db84472ad6049c0e68377131d364e51184f31465357e51189eb146a164c2c083b1076e357c51986990cf23c2c24a8ee29abf55ac0e683b1076a357c22b8a089abf10c40fb8a2313d628d429185930b020ed41db855725be07d496d81b50e0e049c8bc86a104c6357a4f5c52307620ed41db855527ba288c5048a2f09e628ccab581cd13d634a450b84091dea125476b49eb89e628ccab581cd13d6049c1b9898e93d713cc519956b039a07dc1d883b7088e06d43498181131e0d7c4e9446198da118429185930b020edc4f5850b1ef2386c8268d931daa12b424a8d951e16049c350504d89e241324f5c4ed13d6244a7bcc4ed1ef2429e2788a2a8a1713b4516446189da118428584f1145a3de4515446189e20ed463690a727ba148c2768460a1df0ec41d989c488c313ac1d883b31456289cab589c5039a1e340fa84eb1452421c4318869107e215c3dd888b21de43f450a919508c143f60e681f51452421c43487bb07620ecc7d5873712d6237c30e80c322ae4c2a877c409142a3eac39b896b11be4a3c21e9390a14f13b4489508d824e502a7bcd56b1eb30dec0e64d2387660ed41db8f7909863d62636cc6d09e24232285c50b1a4610dc70d508d98da37442798a229cdb55ac0e64d93803a0ec400683b71daa39b476d8e691b26125c09582d91dc541de7d5896a9abf0ec41db8d5f1a76125c6a04d99865e0ac26cac3b3076e36542618d989cdb007400683b71cd931b60c88dd10a46007400683b71dca31b470d904d1cdb3b5424a84ad1cda366478582d90255413627583b1076628acab581cd07fa01e48b388de98db13b4515956b18d93e861bc81cc9dcb148c5118a332ad607341bc956b039a1e3476a8ee5145e05e4ae64ee583de0ed41db91c113a605dc8804ed587620edc24c84af1db53a7e79584c31e41386e1d883b3076e3b6c2618ed49a530ecc1da916728ee2382691c3b3076e348c2618d288a170ecc1da83b71dca130c77a44618a16141c3ac84c308c1374627589fe9ad7102483b4c5b865e0e5c19b910f21e5280e4e991c1145d0e663c0839893ff0ecc1db924293f7026445241df83be1dda4fcc97f18c6263a4fac31321e51f8e2d693da85d70bac3f182988fe70cdc4b547e38fe61f8c10a42cb80520b2a4f8c18106a927beb09904a822f03dc08b4003800620d420b49eb8aaa281a4f3ca2727fa45dc6928a2c93b700342189144938b17bc1fd49a78efe41924cac29f06160c243b4958c930f08a470d482f8b4a20ba4b1c61d0c3625947d58a02926f187430d8a1f1f5625da483c7690ebe1bfa46ac78f295d08562df821491130e5c14948599ba2128c7d048478ed21d22420c9c118c628d22d1c38b071a2572263c01b0b1e0934912443b8a4e48aa0e6c43b039a27fc00e80150036003439b84c727fe13fc48381ef18b607344ff8015001a007400d843b0e6e131c9ff875313ea0cdc4b189eb018e03741c683b10b1201e4a3094a70ba613ac27d89ef13f643bc3c28475038614944e2902b214e241ca2783b1076e04cc7c385a3106f335c45e8f328ea7153c9fe473787660ed4a3b44c7887607344ff833712c60e341da83b713d61894063873713ea47047eb93fd0a0a2714483852313de05d40e881ef0ea615a4433886310ca213441f87a920c6119c2329501130e58244f884c7026a269c03c8ff1021e067421b84bc8ea707344ff850503b227bc1d983b709d613b4b05473793d607344ff833712c6149c20492132456210441f89c510b2218c39b8907244a08e44234737a09a1d4cad0443b866e0a4400e801500360ec400683b508764ffc22b88d5039a27fc00a800d003a006c21d93ff0e6e155448381eb0a4627bc19b8963018602542b089eb126e038c3db87bb20d621a4a908569115e269c87e86b513f51cde00a800d003a006c21d8f5327fd10ee21d88888a0b0ed41db955a888f13ac9cc443b91aa07cc19b8963076a) (ReplayFast.packedGroup 6 0x10f4221826b0e1e039479083af1e5515a6b0c82f3076215a419b89370c362114513896f11c614e40f991b926d6453404a8d388ad358641798569108a289c51c88e30a72159c0fa91b910d245343dd864293bf37140e64937947210ec4b948eb8e6e0b8449b88eb13be186c312897293bf58641798845144e28e429c93e910d2222c918450b87660edc35386a90a1524deb0c8389038a0bcc1d983b7140e283c4b18a0b038614943898a09123e4fa2475d619071207141d983b7066e23ac5038a0f12c6282c0e181f50a4a1c4c50488af123f318c431932d135123ae19b873705c258641798569108a28e40fa91d2908b149c42245698eb2186c51c81f502f65622170d619071207141798a15143a28640e185250e2627fc2b386a9207621dc30e8967299e0cda0e2c1c50ad2277a0e2c91f05c20ed41db91c1038a155c74f41c5876e0ed48e08a3b05e60b84508891f147e28ac29c93e910c620fc49b88eb12ee287c2049193038a474a4bbcfab098d15a617982e11422247c51f8a2b0a724fa4431885711d615a41da8977148a4f7451d91c71dad25de17982e11422247c51f8a2b0a724fa4434888b126e5864b00491f91d615a451582e1142214e417983b5076e247c51d91c11fae277c522877f282a219444289772b9634a24bbc8eb076e247c51d8fd7148a0b843088a10923f0b8450883b30ad24e2c50f8a2b0a720bcc14381cd1bfe218c41f92131cf923ae2b482e114220ecc1da8d6b0ab228ec475938b24de287a475c91f1ad628ec0bc897711d607bc51582e1142214e451f9619210e381443781151036018c896938f039935ae48f82e114220bcc1da83b72382277c6b596192ba935ae4ef8977123e07bc2b48a2b05c2284429c82f329060a1c86b4977923e0b840508a1091d7247c0f7856914560b84508853905e60ecc1da83b7148a157c3bf93f71d3e218c9c58857143e35ac51d91c12baa277a2b4c8eb05c22844515853905e607cc2b488690f7602748fa89771f56490450f4675876a0edc29092df0a31190e21e924085c328ac1d883b505c228fc33a8a3b0a4a3c1c4bb864311d624fc9b546439e0e25dc77288691116218c835867514760b8451f89372c320bcc39b8a1f0c864834306825b04ba291493084ff123d3c1e77282e12c3228fc49b88691116190c1708a3f1dca21bc40d83370c1a291477a938f123d3bd62aa8f529dcb28ac33a8a3b0a4a0b84b0c82f30acd3b5e39b8a1e8ceb19d4b01891e8ceb1d4c52283b7076a47044ef82e12c320bcc1d8867485c30bcc1d883b5076e0b848e0875313be29143bf8f530aa2247c33ac1ef06e205dc49f906485c33d4c51d85930b0219d42aa891f05c21a7c76b912d03993b5e1bc8a2b0a4a0bcc86c42e1923e05e40f78a2b0a4a0bcc1708063022a3b5c83188650ad10b860f78a2b0a4a0bcc2b48791225a07343a482e10e36277a76bc3b1076a067449fc09508ad19d651d85930b021a64522855b127e19d2762c1271d5122561d883b71e6612e47c44675876e28ac29288eb26a2219c4268ec51dae3e2451586750d020ec41db8db9112a3cca76bca2b05e6043c84684be9d8b0ec41da8ec51dab06cc22b4ec594560ec476284a509463cea762ca2b076236966e184a11b493aa61db8db89d3f164c2c08699142228fc51583b1076e29142a2860b1d133e8c7a684a11f6939f614289769cdb4d2ca4b4d998b2600742c794391b3242e270dc379282137463c293709b671e149b8886520c607bc295817926820b140ce484187660edc35388409b5707cca864d95865e443c80e4d9386ee0c8c9c64d5f876a0edc3858709130647044c849f987660edc35386a913f135763b0901c9a9f55ec0e64d35864e4fd2694c287039931b63cc935a919310c44644a3386e2441a4ffc3b3076e26b46318a16919b0ecc1db88cc93cf1e1417983b3076e1b5c9a688418d5221024e2c3b3076e2574631896c925f0ecc1db894518c624ba46ac3b3076e1a9c35495fa900f1d7c1d2450b945e318c4da4461a92a2192179c4eb13fe31b427684f1145631b427689c5122631b4276846105e634d4ab581cd06ea0d8c285878f131a2744349871b0e95142e2858c6c85e7201c29582f303de31b427684610a1628cc514947b1ea6281a179cc6d09da118427583b3076e250c179833911aa44b435a81cd135e0c6c76084c31d510bce63684ed09d6250c3c78461069227142c9801d00360034095898d05e61c6c69489e705623cb419986b525ca43ec9ae87030c2a237c51485d3261534a623083b3076e34a426182bd1b8d34a615e8db293cf11841d983b71d12130c73e42f3931a164c00e82b313a23cf44d781350d56469c14b82f2900f31b4276846113ce4132179c31705e6201a636ca23138a2454230801d076200341db8d930a7a34a40958d4f1e7e12b47d282d918da3c1a6a7c00d138a007448a853d1a5204ac6c984610762125424b8f4f05b231b476e4d2988c20ec41db8d4e938b11841d883b722ee34a45178a230a4a27146a7cfbb1b56126479f49c589d627142308d2922ee28bc51185251a9e26c44a28127131e0c5c6ae815b294d357623083b1076e3b0424a8ea29a9f25140fb935f2bc2443c0938337131e0c8444f4d2989da1184af64a3389d643ba4e2ca331b2511864e28dd11a5213b45148dd11a52)) (q (ReplayFast.packedGroup 6 0x1c1c38992db147900a62c9858105c21a6419f81c505e6007400a801b0b1e0ec42c483b702ee00a4516853d0f0a07bc2b5886310ca21bc831881b00fa03cc19b825112f6046415a89c1044a08440cf810f1ae2083c4aa421187620edc1a283431c4a38a42508e26823300a417080f3066e25ec0e681c503de0bcc3c28a2d0a7a15ac431886f103601f438383b5076e1c4c51e852103b607444329063212a267c835832902320d141d28765241a288208cc0f3039a00a417081c5145a14f40f782f30f0a15ac4329063212a267c19483b710c621bc40d807d0e0e0ed43898a3d0a4207640bb81a1033e043c87d809911dd03ce0e282e1005207bc1798785145a14f42b5886f10360d8c9c6832712a901f60f7878510820e2443a807d12f60cdc1b187ac80fb189430e8a210ac2290a014c1911a4a0dc40e2877b0e160b8419f82f30b2600742a383af005254dc159898d0e76046445889af113a1b5c1918c5b039900a615b81ef0052151c50a83af038a1dec274807d12d60cdc079861b0a8e28a419b8371038a1dec0bb828513f6237a079c3710ef61c2c0bb83890eba50bc3e7881b101a19dc0d08a3321e20b2c93a407d86e21c2c0bb838907620ed4312875d0f9e24fc0d040298a8e0ebc1b881c50ef61c2c0bb8389074e3eac39b856112d6237c51481eb018618742a5875d285e1f3c3f7880d0cee0684519908f04da49d403e802901e608fc10887c08a970bcc80345478b2616041708699038a0dc433c83b1076e437438581c50ef60dc433c865d0e7622cc3e6810f04aa068a274c2e10a8e1c2c2748a128a8f0b8442288c30a96151c51648c394261524503484585c207142748a13140e1dec1b886790e7622ac45a88031036466419b91eb12c913a60c888c885c313a41708505076e3f5c3a9870f8036003403c80b9232113a617093fd0a460edc7eb8753038a0bcc274890b122622fc3c281f30ad621bc40d88d50e1e23ec97d832511e51c3e89681cd2af623ca274c2e10ea64ff429181c505e613a4387878503de43a44329063212a262489689de8e1f07143c282f32ba9190e4ac897f041e24aa274c2e127fa148c28281db03b205d43a981c5140e237caf3878503de34dc04d80df06c60da4702805f039a2634087923e875f07141d983b70c850b860e282e1075e289c3c282f307620ed42748a0b0ac2286438788e308ae13fc22a80951232148c0bb836d22d11c3e179943d10c621bc835881b2a4e0cdca5f896e89d31e14179853909d2238c0f987d10ade25bc43783371036549a274c287039a0d848ea43af85c20ebc27481cd050e071417083af0f0a1b242748337039a1c3c0e1801b001a02d4887801b067e163c12883b3076e230c4b28a09127608ec63188451351230e887801b067e163c12888c32c1225b2461c2f304761f4446188cd108b083c6748dda8fa307cc416809d24911c3e00d833f0b1e09440068a0712d608ec14388df016a250c8878fe1013a08a467944e98d920bcc6ff886310ae1c3c8e3856109d11eaeabd89428e1f1b240e282f307660edc50381c31412318c2b489a88d9314942938a0689d307141798a1503861b221d7c2e1038a0bcc1d883b5075e3bd44898dd10a5621948318457012a457a1d7c3b1076a0ebc2aa8454875f07140e183af2c1224521d7c2f3075e371419b43af8a4a07bc17981c51ba221948319095038615844ef83af225a25621d7c1c50f0a0e2417983af13fe18949d8912d13f10ebe179878507121aa49d88625225a262a170c1c507660ed41db961905c20ebc5148a39038614945188c63137213a4387833712e61894ab08a1c8e1f0bcc18e8361276d13a61d983b7038628c463189b90d521c4c292838905e64ec443a891d10c622bc0f984ff11cd0ebe170961905e60ebc51384e914323eac39b896f1b56238a274c4e920d6186c38782f3292e21bc40d81f52a491c3e19b896f018e45d2274c2f310c643a4825891909fe238a221c47527f50ebeb0c81c505e60ebc221873709d2186c30e8a1512ce070c29283370d9327fc2b4c31d265513a6b0c81c507660edc27485690c871a9c35495e88ad30e2417993b112261554af644e9ac321c4c1c481c505e6070c292856710c621d435484e90bb224ba274c2f32611110e3898389038a237c0e18525119a1aa4221887510c655d2221c61b0c3a236c7d588c6875f05ec3898389038a0bcc0f9904b10c60ebc35392fd08850ebe179904b10c607141d983b7075e288c63189af0d52110e43a861b0c3a41dc50a43af85e6412c4318525075e110c35488750c36187450b8fab12d9110e179904b10c607cc2b4887526161b245ea8dab066e27121d7c2f3209621bc43181f307660edc1d7856910ea1a94274812d0fa2030c06284428ad3186c30e844393fe3eac4e243af85e6412c43181f30d5221d430d861d075e0cdc18e8bd4875f0ecc1da83b72ac2259a170d619071207141d983b711d60b845038a0f12c6282c46b81c30a4a1c4c895891f14110b860e283b3076a0edc2b482e1075e28a451c81c32ac228c21d7c56905c23eacb0c83af0e263eacb0c8389038a0bcc1d983b50a4e159c81d844313d621da221c6a70d5227143d588cc875f0e240e282f307620ecc1da83b7144e25bc28588e30a72159c061953d0c3a07cc9b5886310d2453483588750f76) (q (ReplayFast.packedGroup 6 0x71417983b5076e03cc8e087850ace21a43dd8119044a3f5c28289cd04da10dc387825084db0edc1da91c100523f5c48181ef0a0a05d438c81c50f0a0bcc2b388651072418c1db83b52382240c21880150762003492f942901423414225825b034104660e28029076e0ed407991c10f0a0bcc03e84310b2616041d886990cea278c383867902323cea128d24111a103ce128856101e508962b0825081e701f42188029038a0bcc2c985810f0a159c4338853113a03cc4e68a19044a15642ab80810e3609b4337869f286e26b4354831d0dad09b638d922503ee06041c8843105e6006c2c7800d049a09b433f898b024e50dc0da89ad016a1aa422180cd10fa285a136c3b72c12502450b4225838a1e1403e82f30b2616041d882250d32288433c870902323d3a112c029139a09442c985810e361e44a3f82f3225a073470d890f030257aa079c1c50f0a0bcc2b38867113a094401485930b02102428589d7044a26d413680f312320b2c38d87910e9619bc34f86d7225a0c740e642cb838a142c179825100fa28f41cd81cd050e0b2a079c02913ae01f42c9858105c21a6451e861101e50b860c08593003a48b4af582b084db26d401489d7038a10c417985590aae15a40404225881209b411282cb838a1e14179856710d21eec16588e2844b00a44eb807d086207142c9858105c2089434c8557147a19e47ca42e1838a142c03e843107620ecc2ac891900f20ffc79b85d3094222ea112c71b0a1650dc0408225132109b620483b3076e0714285878505e6159c433889d04a210c41d882e111c601e47c283ff0ab2174c143826d0db10b8617981c50f0a159c43487bb05970274920426d839a07141898323064e2544495813b2921094698e89db01d60ecc1d88e8b07fd089619192fa81e70ec41db8e8880fb07140798a290f0601f4516802913a20bcc4649225044a25ac19b827103ea57c48e94225832257cc17985230ace218c41f83b7076a4704513921312ee2852079c1c501e61e1c1db83b5005227448e08a2705e6067c48981812bca148c4a183272655067e0bc853506f2216a079c07d145a00a44e883b7076a47045138431039a0a1c46f86fd0102244c04d8561142a10246a44081866e131a03ec3b7076a00a44e891c1144e0ebc21881c500360ec4006877b0c2201f404081cd050e02d482b4081876e0ed401489d12382289c1d781c50ef6184403e8561142a020446f80c523c502061c38561142a0edc1da91c1144e14cc384828512d6189443a88ab06f6476203ec07d06f63c0203eca290e120cdc4b5838d0c3a483a014c0810052244c0798431038a01f43bd85930b020b8434c82f30a7e067ca9b8611044a0734af985570cea1d7ca844225ab9644e46ff419f8762067c3088f54833f1c2c17981190c220ed47c041198a7e10d42309414810303cc03e85930b020b8434c833f038a007400a801b0b1e0e9c1d8858907660ed41db86790a8a067c15a8119066e09441128081038a01f4079819f02320cdc19f801d0b260ad433c84310b020b8434c855f04da0ec41da82cb03660b92136c0f305c2067c03e81c50cf2164c2c0869904d90b2e9ce8d511e6210f46a040819efa3e947a78f691d1a397470f865901f20eec1de85bf0bf20202136c3b1076a415c00a8589044a00741d883b7254243746b8836b0c85067e165826d22ee067a136c2cb01e601f40e2843105c200742af867504da04640e6426d8ebe09b2165c0f300fa15140e286790b261604170869907620ed41658f7d1e9e10d47da42cb81e610c41708556847f0c9c4a440f381e6067e01481c500fa244c33c8d250ef61c2c0cf836f088a1cec0e0c1c10695067e01481c500fa244c08c8337047623da079c0f3005257cc8bb81c500fa164c2c082e10d320cfc00e801b0b1e19e429d8119033e0cdc15a82511d1a39741a08f1881e70ed41db82e101e6155c96d875f038a01f45038119039a007411f826d82765424197900c847f0ed41db82e101e6155c96d875f038a01f45038119039a26a4abf9509131103ce291855101e5046638581f52bb903ceb04807d038a067c07986790b261604170869907620edc08c89b106de55fc4c7812721b903ce0e2807d0ef61c2c1c482f3075e26bc0e18a150422206443b862512d60cdc1b280f2833f071403e877b0e160e24179819f075e070c50a821110ee18944b5833706ca4362108d03b0acd070e1798fab0e6e15844b588df1452412c30e9124833f01f40e2867907660edc63182e90ef61c2c08c8a2f02f60dbc222873b03ea22ac19b880323c2271208cc07d038a0dbc0e186a70cf21dec38584450e7607cc0fa88ab11c60cdc945873712de189450c407d80520b840e283b3076e28b4491811918c628d403e8a130386580c51e407d85c20ecc1db811918c628d40e28a2d00fa070c51e407d85c228b40148923042201f40e2884107120bcc0cf8a210f0a159c431886f10ea206c312897b066e55ec4aa42118a4645dcafa411985c207145168211023228f2108c1c50f0a0b844e08029124601f44208a2d07120bcc1d39177033e148c510856710ce218c437889d10ea206c312861b0c3e188c4bd8337063a508c4f3867d0ce621cc3d1957b0bb5067e170802912460ed41db92db0ed60ecc23441198386582451a40f3863a4e3203ec3b5076e) (ReplayFast.packedGroup 6 0x45414d419d83e621948318099033908b607980810ea600a44e889d708ea58244e9400d90de206c431885710ce214c07980810ea600a40e282f3001a274448189d70f0a14c4b0487570e1a1c444e984c9026219fc4c1912d039a55ec4994131913a213403e81c505e60e9c098400d838a00343c2886f1036218c42b886701e600a4b048a230232245429887570e1a1c44116867f0537263c89681cd2af62512116ca23113a2134079807d0052071417983a707660edc36986d7097e12ec2cf8111022a00c44c783c3225a207c0e687f110e20c7414e85bb13620a7c73d41318da612fc25d85bb02610036179886710a6071435384cd026a03cc38d80810ea600345138919136a08b4337867f13220caca2b87610e9108b607980810ea6289c0e2886f1036219c42682f3097e045403fc991003b44b46a78948801b08b403f886705e6214c0e286a7099a0b1425c867d0f0a04cc44e83b10766007400695990ba64ccc14d400d838a1b34006401d85e60edc7c1400d876e00341fc815d1b910036079807d038a007400683b71d5204ac89681cd064e4ae466b42c58cde0bcc426889509790a6e33783b107660edc2e986cd07fe059c647407f90c6215c179886710a6071435384cd038e142438685070bee132444e83b1076e244c79981c50f0a1a9c079872900fa0bcc1d385a9077e207c412883110e221e42dd83d10d0e1b64209807f1b6508b6431885705e6219c42981c50d4e13340e385090e1a141c2fb87850992227403e83a70da616ec11689130536167c165429b81e6164c2c083b1076e3d1434f912d1f423b6a116c2f3038a1a9c433889d0f0a214c26486d30b76218c42b84cd038e142438685070bee213403e83a7097e12ec098c0310b3e44d2040c07d0052071400d800d076a0edc4e48a07067e47043649609141204c404088d703e622bc433829b1216156405980991ab5020603e96090262282419f86c90052272407982f3045a0a6c4338dff01010a6e03e80291392060407981c50d4e0cfc3648785140e0bcc2c98581076e214c426889d088626a49f8869f131219fc78586d7058a12fa116c07d00f203740e2960914121a9c098833f0d921e141db83b5005227248e082f307620ecc48585591ba23d9479f8ce110ce011c45e889d0b52167c36941c3a25a3662098c07d140e3f1c19f4119876a0edc50140f383860cdc17981c501e604c429d822510ca221408c8785045a0dec3a0422d826208b40e1833705e603cc29d872b21b108b60e281c3066e0bcc09880f30a7608943c2811910ca22141bd873a83870d0c14d82f3038a03cc098853b044a218c3c281c3045a0e1c1a58313068a0e6c6af89590c4a21d21cdc1c506860d2c11683270052443c499829f13e90d2e11682f301e604c429d932a845b0d0c14d82f3038a03cc098853b044a219c44e81cd045a50ac4fc8329068908b61a1829b05e6071407981310a760894433889d02321e142c985810d3200a418983450da6443c1a5822d1c290d2e499899512550d161d983b718c600a40e286a50d4e27e44e9829f23790d0e17981c501e604c429d822510ce2274014834313461aa4a15831f12650d0e17981c501e604c429d822510ce227481d878503860ed41db91c106860e2c354942b063a0c7c19b834510ee1c244a443458c4a249a1a1c3b7076a470417981c501e604c429d822510ca221408c8785136a1c2439d834306f60cda1a1c1c50f0a04c407982f30a760894384903b0386168c4ae862510ee1a9cb0489b085370bcc0e280f3026214ec112886f1036218c8358867113a04640e180290b2600741da83b7056e364c19b829b05620d0c4ae89a3238226d48be88ff132e27c21a1c6a9063250aa14dc2f3038a03cc098853b044a21bc40d8d93039a0cdc19781ff074a1d846ca41318232071417980f3076e0ed401489e3238228f4292822510ce22744f385930b021a641d981311382318ca048a3482630c7c4aa4119838a1e140e180f300520bcc1d883b3076a0edc33c867f0cfa19cca9b89e31082470451e8525044a219c81d88530232103c09889c107160a6c25085031e46117c43b429b876e0ed401489e3238203cc2c985810d323e1444a8ec50ab504c61db83b513c6470451e82f3074e0ecc631829f146a11d47ad84cd1d020f44098829a867f01f401483b5076e27248e08a0a84db13340e3913e838703cc2c985810d3200a41d883b5076e070c1368f3b1f12126c2518f951b4a0d0c4e691c1067d0d0e0e183b107660ed41db846b08d2076c3b58521067f3b542ad426d81e60714179867914423eac39b856112f623bc6d58a42838703cc2c985810d3201f401481c5076a0edc4e48a13238219e429d85571f2903ce01481c5076a0edc1d789d1145a47043bd8a270e12094407981c3142903ce1da83b104da3ca413682f3038a28b41db83b5005227448e08a270a52089443187090ef60ebc12888750c46187c03e83a7067e164c2c0869901e509b617981c5145a0edc1da802913a247045138529044a1dec4318709075e094443a86230c3e164c2c086990766117c1368f63038a01f41d3833f8cee19c4165c871263509b61d883b31e4509461c3838d0fe508963c2856680fb01f41da8ef304c23dca08cc3b1076a0edc79484a11ed903ce1da8f7480fb01f429c84310052)))) (q (q (ReplayFast.packedGroup 6 0x38e412b8f0089ff06dc14943bd8a7627b214ec36b0826080c4728a1b13ee276452080c506ca37c41148227053906de1b58395050203346e787730a0609ec28284ff0a1606dc4fb878d14822764102891b29be150c1de450b86d60a0427f850b0a660dac0668dcf0c2a0a0410182052362183407589fd1242330c2e988168a670dac0668dcf0ee60e540db450b8502142c27fc4ff0aa24a020dbc0ad03f215440db45319bda08ac767450b840608146fc8229198a03aca6245058a06153c1b580cd225e373a0dbc183036e03ba281c36b0502104c1018503012a03ac05684ff0a0a141c64d91d50ba627a44fb89052a8627b2283c507122e149448845078a5614f4512450586d613fc0668dcf0a46156c31c91d513ee24144f989ed130a05e43c4931e8a070dac066902106d60a0498144ff888e13a4482836d138513a61b083791201131e0f894ba897b27f41b789c288bf27dc1b089d8888f081c102835506ae076c3b58dce887b0fcc22b441381b218dc6e7440f90a243fa204c20523650eee13191e486d70dac14482030776103c12b8df9040a537c07584091989103e10283bb29be0dac14483bb040a080c6ed80eb19461026114892487770dac4b0836106f6257c1dd8978877b0254a6343b78032002c82780b086d7081c101836b2bae256a1b5c36b08260ef44af840f067610244ab912d088625e447a870b02ee111c8f4845f118a10f43e688b304ae0edc39f445f8812255c8968979081e0cec1018287124a25c43068079193d111e1de895f081e0cec2048957088623d40bb912d12f21c2c1b584131016200c3e688ab087a231414389710efa183439c443d813249a2207c1ff081e10f44924443840e049c16e443d92ea081418f843712e237dc2ec8e3104ae3b3a21bc7990749103e19a840e86d70ef44af836b06ce255a1b5c335077a257c103836b12ae0b7c896897906e223d4a8e956e86d70ef44af836906d623d49e689788827103c3378207066a0b7a207c9570813082449243d38efa41b21dec207040a0ef41aa81d106ae1d7c19a83a4877b081c10289f10b2a160c4ab90f706aa0d5c4bc81d10ebe0e941de83d30d42081c6c243d392f20ef447a8957070616542c1820302b655ac34d892507a337ec1148cc6877b255c33d833b12e909ee0c6827a8777081c10290f6876f15244b443b58c6209fa1d9c33b066a1a721d8c78722e50ebe2ec81c4874f0ca49ad439b8ed21d847938358870f00348c880a924650dde3c293aa869718dca3543498b5a53721a2c35906aa0d0e3009334838b07d430d81c4867f09bc14543378dba1ba43bb42f38aea4ce2170c4f316d10b2e2de85a104561772162cd6f116e111c42c429d8f1a45ca14dc00d0e3e1c8c2f141959a4e3bf40ca8d9684f7081c102872506b9037e0f785410136037a128c5430e7908fe290851b0e32157a116c22d06ee0dd4581422d97ae0df456341cd955a2d2c9fa8b70838b1e2c98641c386760a2a0cec1f323f905ce6c68c8882670cec14941318a72227a08cc795256103ce3c68e6c8103328465b407f8d56110a03ec53d212900a62d68172801b00a4006807d09f643bc006407d801a13eca53828d066e0e5c9814029801a01e427d94a6803731ec979401586fa4362006c1c50f0a006c006808101e613fc3a982f307620ecc03c83ff0ba604c400a83af00fe219c44e86d9064e250a00ac0f3001a006c09881f501020ecc1d8807907fe174cb0481c50f0a13fc3a9802905e600540ce8dff10ce219444e9063284601f408c89151362487409d898f053e539c19592e3061101f607980810ea6003427f819d003604c40fa83b3076201e41ff85d3038a1a9c03e902a826307f419b81c3039901f60e286a701e602043a9800d09fe06741d983b100f20ffc2e9878505e619fc098886700fa22744c886d9225a08fc0e6413185e637fc87481cd225a23ea03ec475038a19f435380f301021d4c00684ff033a0ecc1d8807907fe174c06e807d05e60edc4338853109a227426686d9025a04cc18990fb021e12f445e8cd68037003404080f30e6e13fc06e807d0052071417983b107660edc4e88903045a27343c290e92c1201e443389d307fe214c35385d3099222ec1e9867d106d003607980810ea600a40e282f30036163c1d883b3076a0edc00685552bda09444eb88d1045a093c3c2852503e658247bb8f651e7e395c45789d30bf2219c43186a710a6215c26681c70a121c34098867f0972260c0938dc684a303cc040800d0aaa09441a4801b0b1e03cc912824d03021c6c1c895ed05e6164c2c081f705c257ac7e781b902761a7c44b8f9d0e9609ec0af8d5c84a303cc040800d0aaa006c2c79225049a0cdc0fa81812bda1d4c01481c50a4a5824af58119132219fc824400d81e602043a9800d033a289c2958912833b149429e8918801b03cc0408753038a003403f82f30f0a22bc87481f3117d01fe0e282f3144e3744489400d81e602043a981c510de206c0ce800d04a2289c46f89131a46516c4d7801d0f56073200ec1ff065e42e2006c19d001a21bc40d80f301021d4c0e284751232007433f807e803b071407980810ea6219c44e82f3269a0c4c00e89910faa4dec0e6401d838a03cc040875310de206c00e419d8052582408c8a23038a21bc40d80f32c12238448a8179033a) (ReplayFast.packedGroup 6 0x7b425e8560873312f4102800b019e456ca6f427b83da12f406f82051c7a48344e58e4103da163c00c8205001618348d889d90162456c0674251a41a27a20f6c4bd0b1e081c102827b06aa16240c0858104a226cc47e81ed0a6e0eecac54251840e08141aa818104f6163c12885430b250946103820506aa0604128809501be16042c7878102ea0d5c38384bd040622941cc88f1041e15aa1ccc1f523cd09462c0858f0f02081c102835506ae1c1c0c0827b097a46c412891e70e7a07b445a88f110360c6c1cc42518f0248d4409888504a2164e29489168b030bb41028589134a12f4101858105da037c1078934897b163c1768207040a0dec1c284bd13e224122c7c2ed040e08144fe858f06c20de44f089f11241163e2c788ed01be08144a98593041e26fc2c489e10476168e2a38ca301d6537a2c9c203040a16022c7c0df05da4c6222fc20703464c1408792668827037c1dec26705110e361f8938a86d704ec18842ed877a104c1b580df04060814176858f0c1a158422f820f0719163e17683bd01be080c102895313c2083c11d8ddb0ad309846ef42ed877a104c06f8203040a0bb44a9820f0ad216022b5c2571bb515a606f83bd06d60a1c20982ed12a6083c102820319d203acab585691bee33b42a5c25b29c90bb6103820506ae1c1c4f8827b05d2037c30e82030efa1834176854b071b094c6ef42ed81be0e3410382031bf239cc10782ed128e23c443a8537115647621dec0df082618741038203040a15ac13d89f10b1226cc47e892d137e14dc1c2877d0c1a37e411583bc8ad7104c1b58575137e15ac3068560888f160c101858b040a376c11582271c7e111c715456181be080c10294df1bf23904075823b198a08a4498441386d60a1c06f8205129629042b0820f136e16244ec823b06de151ca6f822701d6104a2c4c207040608141ab83550ed24fb22b0c207040608142b089d913e2246c1c285819bb6095c6fc456181be080c102823b06de376a29ac1d307490ef631f91d886d7081c00c820500160dac29a956b077a15842a289f1088515d610382032bad158606f8203040a08ec6ed8227041e0824ab583bd1c560cbc4be4535840e080c460895303e61dfc2b089310a6a575c49645619182081c00c8205001609ec4f88947016223c48d88099195514d606f8207040a08ec71182972ad60ef4494436b8ac214d41b5456b937e0dbc4d04569840608141298c908ac3037c10380190406081400589f106ae0d54058876903b233a4188854b12a6083c4df454b81be117c1c2820f11f9151e10182050452376a2a2c209130114d6ab583bc8a17240404c88ce8a0b037c102836f0476328a27fc20529bd117e1038205070a0dbc49889f111e1104e2c1858b082632b4223c3310be1110e05894de8827080c66143bd840e0cd48969312876f0edc1b3837f12010ede4c0836d11f10dae1b5898106de266a1b5c38106ce27821a0c7890c36450c92040df81be0dac1a083b711820a140668dcf126a252c30a87630ed607d4223893106c2475444885230c1a1d344a943b7850223021a0c0df06d60d041de8413127a24d414183b712950ef61a080df06d6104c102893d126a0a0c4a58e3904aa095c8f64341877a0dac06f8443018a1e341028361068246ea1dec36b01be0ef2221c41312790ef62238930876f097c13091ec868302548d940df8682080c102836b01be18b413f80bd03e60edc3c683bd113e15b464b886900be458a1dec285040a006400595950a46080c102862d04fe02f43c681db03aa111c10291b3012a46ec1b083730372049c4c043b786d6037c142820505060d040f984130032002c4f491b3012a54fc05892410f7621a41de864b088627f42aa89ed08be14941db89f288bf0814afc444383e6110a1dec2830c5a19340db8779077a27f2221c77f077b0ef42b64341840608141b580df0c5a09fc0ed8283050a081c46981f5068223b4a9788cf06c252c43c8864d0bde23a427988dc86830a1414188d306f6475429d88dc853b174c0db41c58f0254aa0dbc7910c99037e10180df036e0a7484941b7836e0dac20980df06820c4c0668dcf0ed61d8c14084470b16174c8298749053a117c2218a01038a2832221c60f0885117e10193a48887117c53a8a408683080ca74829d81d6102206fc1b7040e080c27f8fc129d2017c221829d068237dcab580df13ed0d062218203068253fa06fc36b0826081cab588d313d227944c280c50f124d6416e80df0a72049c4884341840653e214ec4ff08860d0414e44438406174c11994fe853b13fc101820721e626dc18d829c8683080c10394e921e6017c1b5841306820c6c46593f313550d061cb836b088e104c10382051d22398c717844306824c3c4e544ff86260a741b5844709fd140e062917289ff142c149429d86d6140c0db8a0d06d6111c2c88413003210ac14e89f7113e1504293891b27ba28da0e2c1c513c9110e1b5841311b2071446941b786d606dc27f8505088e110c285c50b2ad637da285c205066a0cec197850b0a67176477f82531ca1142e10389bb00c627741b393d68887081c2c180190406162c102800b1f8207fcab590f3217217c4a7f850b00c646cc22180b08a170c7c2ec89bf13420dbc77f450586d613fc281c44713b2140c1b3836f132644b45204503840a)) (q (ReplayFast.packedGroup 6 0x42ba455c073003d229643487bb101d2256549853b15352246448853b0a4a30e2439c87315ea14a45774891986614a461648738a56150c61c4871a8a22f0a42dc85b0a7a533242dcaef0a4a2baa42cc0052599214627990e8908b0ccc35a935f0e06171c8d1822102de3f3482148418d02152439d45358d564fea1cdc32907365154186875f0a6908463bf909d042222ca41bc08f02c22cba412c6950d1a15d239fd2ff0569050639f814109c520760c6872525fe0d64acf90272381205e135875923c1204e04c924c902314fc8ea480d8e324f22404c7890c8920168319530900316240b547f38b5e1a8202ac05900a91fbe04d90508fd706343929279091a0d623e7c4fb26b91f3621685ff0e991f060fb90d103691eb61598e6683cf31a40f347ab98d2430a3c0ce2304ae39ca06bc0d7003d1dce19588ac8ecb060c2a995ea8ebb0de48ea444583e611123a9c1f703b206d43a5c0a3015216223a0c1f3226d1cfe270918d0d6e0ac239ed2bb07a9162e2c585c70b8a017400f47398dfa0d4c0c74737810a5162395d279274247022f0c1ef2535177e05280ee8ae317842b885de8e47008c035471d8b925442207c40f00fd1c461c08d4c801b0034ad9470f801a4eca386c00d10391bf6006871c8da70034aaa418b801a062a364c00d18dd1a6e00692328d0b00347e4467d801a4b5233dc00d242119de006951e8ceb0034a894673801a4712338c00d2a09178e00685e28cbb0034a6b4659801a3272321c00d27c518fe00694ee8c670034a784623801a50fa30fc00d0c65184e00692768bf3003493145f7801a46aa2fac00d206517760068d3c8b4700345c24597801a43d22c9c00d210506fe00681be8177003405d458f801a3f6a2c4c00d1fb116060068fdc803f003400f4575801a165a2b4d5b52a51159631595288ac308ac7cb45478d0214ec39d44d18a5613422a2cddf04aa33fa285d4e529e514162f786b309ea4be227fcdd9045638c20efc1dd03bd0ede0f783b689d307bc4d3407d83de01f21d7c327075d137e0fa8bd4897b173426f445f8e32505a223c32f0be9110e2d0934280df04e4037412f811204ba209c13f18ed1026357951887a703fc40043bd801a099c06f9110876f1dfc4cc43998cbe1a12196c2352971094606b948683831e1ca1140c78b4a184a005c0df001608ec10280c71c71002e005832d04a1002e1038205038243dc005839912621e44a8485448733104c196c00b065a02b4204432d840e08140e090f7065a27644e380c70c1e1582196c207040a070487b89c7018e002c00c85910aca0a1c21589c327ba275429391d4818f037c102832d0732002c06380ad076d031e0638207040a070487b89c70c1e08141ddc2531ca5031e1cc800b040e08140e090f70032164420480ad077a159414380c708564f741dd81f513850ef606f820513b20cb611d920a818f002c0e08399081202b404a8207040a43dc06f80190b221594143842b27ba0eec4e589c713aa031c19689ce8777037c1b089e513d210ec4f943b7840a097c9288d088733037c1de81c1001609443c88399076e0d9ca848928876f002c0e082510f220e6406f8203040a0edc107823b0ad10ede1b395090aea25f21ccc413038209443c8800b040e081487b95090a8a24c20cec78903390e36896829085db0aec6b44251aa92037a005c251040a006400582ed04ae110c1038205038243dc2b042ed840e08140e090f701be08ec4808379076e44b44e1427b8e324242128c207040a070487b827b05da270c2748251040a081c0e090f707a624c2176c207040a070487b801900160bb4058850b23623442176c207040a070487b828712620bb406f8203040a376c10783ba84f70e341b6827b01be099c102839905160f4c49a9235100a20444a3906b241a24f475f94c11272028468143d3840a168a1ccc38d06da09ec1438399077708141018ddb0b06162c1dd822b1c7e55ac2f843bb8aea24b21ccc20506da081c71182031bb6070406f820f052e44b4494438d84f6081c10281c121ee0e341b083b7225a24121c6c0df071a099c10182051bb60a2c478820f088e23f21c6c207040a070487b80df04060a1c48284e9246a376c408906b11e248341158547121a38fc1c68ca284f7081c10281c121ee006400580b104a209ec48284ff05db44b41db427b840a0db4a6f4251801600640588207040a070487b84e929bd070606f8205097a07040f6c23b1c7107060f6858f038214ec4e741c183da163c17680df04ce08140e0825104f646c430889c7015a0a2213dc1ed04a2070425e82070032080c102800b04f6537c7398df91e2e06cca9f901b1b42037466282bd069226047f98ee084f70bb40f682511386070425e858f1e2e15444ea81f523c909460e084bd01be081411d8e4101be0bb41338289040a12f406f823b0b1e18448d880eb015a14142a38938838307b425e858f05da037c00c8205001609444828901047607048d880b101d614142a388f083831c2c3c095cb0382479a128c1ed097a163c17680df040a09ec4e1823b02ee47ac71e880b1012200c3e687eb115654c41e988d313ee0e64128427b8b1e037c8cc881120d6200c8f5827b04ae037c2c791991022204c40191eb110a20643e681ed097a081c00c800b260a19bc1dd80b10a16117c7e589808777) (q (ReplayFast.packedGroup 6 0x2da6102814b01f600fc0f3805d1673023c00f42c19e3e3b846d082c11ce52cbe48a8063064e372a581cb3916aa0c745bf4b019c66098c12b8d0095bb346c7644a9b84c233b2549c24b0b0a18043bb824b1206163409e86c094eb52445004a4594764a7a521c5c30d8129060fe8a1121f128fe1b0837b15b928f66028bfd06de305251dc379070a0db46014a398f221d2251bc65b0cca0b9251ac37306fe0e045734a338cd20b7a518d2c900d928be44f8c0e945b0b1c1648dc2945727248de4a2983c2075449f83f902d9289e7fe816a944b27241884a1383fe0e3c818909714250f1e25c83c6944718142ba4a21811e093a243d355090e2fe250fc3e9270e51da50ec03b02dd286e3c186d8943302ac0528658942f196c34f4a159396374a509c5c711e9284609486228e6f00ec39b495d92ba1dda507c0890c0928363b787630dfd282eade90128d770e443bb88d30d7528263b486051391281e081896094071c949e249178f2e245a500c8f7017127fe02a83e493fb198c85b441d883a3fba4fdc207003d27e604c8aca93ef005c06d48cf8cb61a7c2bd86c085c30b8446749f58f6208724f9c9c90eed27c627b957893db13dc0b549e993d20ffa4f5c587216d27a620284f528f9279e3d5822293cb0c043bb4141a04e05024f1cc1b0a4e303a4f0c4b50935277e24d84b921c11aee38f85748ac7158c35d857493bb150c561406ba66e01aa44ac8950a4a14a454b49db96024fd462649d983fe23ba4e1c5851385275e7db8fac93ab143498b49d38cc6274647090b6939f45b498b49cd8abe570422b49cb895e12c42558f4e93931af435c8574938f095c652451f8316147a4e2c24f0b1a0ad22ffc5ff0eed270e2c686c08dbf1b7c375877693831b043bb49bf922604324ddc6650d4526e637286f70eed26de1ca8589126926d60ea81e1126e05a24d9c6310bba501c12749b18116036a4d5c9ab13623c743678f0e93631b343688f12935f07dc0da411da22e0472038c0711d2d26b60a6815903cd26ae74c8e950d963a4a26cc3ff09b210124d4cff920ad269e04383450491269604280b09347002c3c886710e91267e044842b01721614838899e93430214a12407180e23c6a4cfc20d18a6079c2c788f493371e3c3a4499983b607540dc4997836206ac0f3499589f61b024c9c99306f60de4581499398420e145704991810e180c850872b085d263e9ca837906f62ada4c6c4b905a248124c5c1f710f926262dd882092c7258c78149858b12242a4c1c0330b424b1c95b887e9043167c410498182c2053c47b497f82c2053c0f3497d85a234ca4bdc8e328a525e602285bd2595058e0a8816303cd25de47b80b492eb1a6c0f3497381fe007a3abc0ed01d2079a265c86710c6214c42b84c909961d5c0e3850892e316842d38d6492df076c0f0810c92db1bf44af42a98b12405a123c2a9048e007a4b5c18b0a3925a637e85188e671cd43998f9a92cf16ac017930692cb1dc43b386fe811b024404688ec928f1aa44a3496385a2365a4b0c665056109564b08d4704aa39224b0c25704c6341a4afc5ff085d145628a81de92bb1bf4248495b87220a6c3bb495984c2255e12f8d6092ab0cec3cb86fe831306244a9c185003d254637f86af056124b601d814902aa23dc49680b3034e237209fc13f02192526591944d1631251e107831f200125161b094b29287184c077493f83aa472249dc3930276079a422c3330d6a13ec3c795c30dfe179c2f6870f0b2618c44224939a5fe524a49bc12102520ef249ac1fd019a079a499c18d214111c621287212abe11c2498c32b29210e6e14f839a925f435422b492d801623dc01d85f7016523362a488cc92570ef413f492984de567a3d8c05700a6079a391c235240901c66d08cc51dde01c43d887d9088501c602382370e45013602680710096225a493c4af1dc1249687993c30919248e4778921834e079a48fc4e72a2e45ea259c6b309f21bfa24dc91f093637342598da68937126c24e8db0923f52f46e9491d811e079a48dc1fb223d246621584290bfe147248bc6b309ea1c0a48acbef1632018c18e8b1c80ab31a402a471d98d21c7241bcc69106d0cde6348336922731a4a9c491198d24112487cc6928312436634959c921731a4aef400d98d20032181cc6906051b8663486e0920b31a4970490398d2517a480cc69253123fe63495908ff331a43fc48fd98d2530a47dcc692a6923e663493728ceb31a433a48f798d251a2331cc690cc5196e634865a91eb31a47df48f398d24b92477cc69270523b6634901091d731a49ba48e998d239fa473cc6926fd23966348fb88e0b31a4382466598d21992471cc69247917d663485f491c331a492b45a398d2168a46fcc69174d237663490ec912f31a444b489398d2224a46dcc691fe9236663490808b2731a42c948d798d2400a46acc692069234e634902c91a331a47fd40fb98d203ea3bbcc690eed233e5ba8b6e919b1deca0d449198d2198c248487388da09621e0d24f10e5046e08d83c0919713c45e748c98afe17c2463c025204916a6012822924fd0b062d482c0918b161c34f48c3802e093a460c03702550b06160911a917f1fc414c48bb8462362245bc5c507c922d62d582bf29e90f1e90a83c6877f1f8c2d691cf077d22c657d84f1160122b6062861b0c1a) (ReplayFast.packedGroup 6 0x3a421485bf06264cd42c6857d253a021c10280ed01d2098465d8eed046a0ffc201803d09d616243ab88e31402114c775869927be0734778849d1dd116fe06e85a704c2164477f8349804a0d222c8c261197910a699a8585253a021c10280dd0286324c1ff803d0b2216fc2148de51d5632bc311c5a7060700942c04143843e0c0c0a14429a66a161494e808701ba09841ff803d0b22087c6498eff197a009421445bf922a188c2c494748b2308140a183030ce516061178978881707f44fa43d587aa102a25ec121007e184a248c5a127b20d22214c59b21650f5613183d48817356412f8f0087af256469543d584c2349a1ddc57b0b0e1a621a4c23521650a66217851308b904fe50e865c80af10fc8ea40498bde01241f883e907ae037409f8ae700ad04fe1c7839318a631546288349056e2fbc19e8c6680af0f5c09f82850532567c02b82291829015e1eb804907da015c1ec82850532567c1708214827f04fc02483f1050a0a64acf83d718dd015e1dd8431027e0a64044804907da0fc42f585e510ba416421480e911ca16342c884bd00ae076400288d4877703741eb804907d20fc42058cde85330f5c639829907ae08f214cc0cf00920a64325864908620a141f683f10bd6179409f8205253a1aec25e873721310a6602483f107d20f5c06e83bb18a6315414c8c50877703741eb804907d20eec06783d50b0204fc05580a501ba0f5c02483e901da192c32480e9050a0fb42f585e5040a4cd494e858d0d7612f40c2818d069a007c02183e10922290c17485bf1c063d2411482e08b7f16b49c48299274e207c6f18e17041222fa1eac0dd07ae01241f483bb019e0f542c0c58104a6305414c8ee08b03391c14c8dde88173ce49d293bf1c250f5609f80ed0c961924142804907da0fc42f585e5040a4a7435d84bd03b21cdc0b543bb80920fc41eb8cde875306342ac42998b5a458202bc0b90b02060c3ab4049827e03b414280e901d64e2c1eb805708620124101820d12f6466c6298005001e1ec44cf89a10e6e044c1f98800842b3ebc72c411387763bda024c057086204fc2f592a507ae085406e8057086204fc9c580eb02260a14acf85eb0bca2174a6a80251e723d849d28e1318e6394c2d6806911ca01243d74215850a037409f83d701d6015c63b8113842a535401284311e723d849d28f731c260ea42d685bf00d210cca6e92bd0f5e3e4c15b879f18b20f546e0840b02261e7210accd5199d015e09f80ed050a08541f98299041a42b48cd8c5300ae1ec401e80ed01d203ac0b590b10656069c477429987ae04fc07585e50bd6085401e8c39047b2e647294215827e03b43258649050a03a4075938b07ae17ac2f280dd042a080c10690ad2336314c17480050086003c11e899f12da239418083050d7e272420f8491117600943f88ea51cee3d0c11882b90fea0a6245dcccf196e32a462d8ce2847b04fc0768215041a314c142919b0f62004400790ad0406192c324828701d203ac1eb85eb0bca337c11e8a0911ca1aec33886fd031e02b451e8f00847b0834629929d17fa0c0c11e47f18b5a4e249d3881f041208c43f88e6505323b0a11ecf391d763f0445d4215827e03ac1eb80dd18c501267f2879f075601242df92f5042a08f45e04c77ab3e31be6028c6984a63312631cf391ec24e947098cdf0b5a01249d34ae7850a4a221ebc3d704ae09845738e3912f710c409f80e9050a03b4971929d00ae25ea573cae70981316e9c482b921ca0a62573c3d715ce0fcc14292e3215a2ff40374ae787ae04fc5738285215a2ff414290ad01da03a41068c53253a0c0c1308cbd1f823a4445d8ed887af098412b83d707d20fdc09f803d0bd6179471c8c398c9619241428205210a021c99a929d0b1a1aec2c0875728ea254a2c0c58118713136055801e9873163c521456b84c215aa60dc25704c2328a417c0ab183512f607684bc87af0f5c260c25704c238e21ebc13f050a567c99a80eb0c02163484280dd0b4e098461c8cc9004a239462694db04520adc1eb804500d20fb43da88291db220bc95e8f6f095a49547ba43d79c0e01a43d787b50f3e3f9441482151e4620bc7ab42158b7e0f5c10a84c105d2290a626cdfd086a382a61cc26101ba32f46268229008a30e2626c2611be112f63ab8055097930e6a368ed8983702942c44c159bbe094c6fc4c0581d6329a5edc23105925362580ce4504ae3ce2573c0eb027f17bc09f4ad58b12007c07d816c947f18041254a3b947628fc56a836f15cd04fe09f91b295272c04118801a887b52b40fe90b101de05ac19e80c901960484094800b003d04fe142959f019e08e4102864b050e2a4c1c98079295a46440fe80ef1206022c065911911a64b8c2c686010d7e3054275843d07e6415c60d8c05193e0c4c195815f05fa0104309813f09122f6c2918209185b4cac5d54c1b968e2d8458783230626290458f4c15850a01e40fe80ef22322a4c32594ad0726240c4698601232205c417e8358980b098c641822919f52c3e5a38b57206e2c3a5fec5eb0bca0814325864925c60c0400786bb04912fe6300877692af255c7884a9380f2464483485eb0bca08143258649050e0a140fe8a9301de1aec88c87690b1a290c27b905f250a0cf416a835897ab097c68f4ba784c2098c68a4b8584c63aea5bac35b0569)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b0446948bb8c9a422496c46e38f2a1924371895a90bb100c02c816a90b71bf4472483d97fe0db457047f58316146a3daccc1046a3c523d7c25f04a634323ced26515591dd651a8ac106f62b3a1c3c00b070e06e239bc36d15811c3e24682c485d30ba44d646bf86a2041c15a467386c20de455f462386b606144b083568b7f38f441e8d2c8b6f0e4c2c7801f03ce041c18845818a7a14ec55b457195fa216a2a5d32b168e2d249378b4e8a8b13d45558539155913d629e946288831e1ca63443b87fe1c74a3043498cb61a62181cb1f16362c84586843b164d0ba639b9190850f150c1a3428591f654ec2ba414393b6307a08cc4411d6d044e61981cd181e2bac69a8c308103156c22e40498722079a010cbef165d006e00d8049050a02043ca864d286603ac01092890c76037427a801b0c7601241438021050a4a2407580ed085202043ca90890c9a18a4a19876b0c4e0ba4089803d04aa03746768143131e02b41f38fe70231050e42e85a10605044e3b580dd29ee050c1a480ad247241c40d585450606044c51e4349a9ee1514676898f06050ba6005870f0e91050e02a89e881030124214801b01da03ac142802125120a1c31d80dd0016020401e8143069233b4174898f014616243ab81a726510ba66768cc51e3637e42d082e88693012400d80eb050a0084944863b01ba0d2427ac56b1836188c20541438f2219343b58cb48103002c024801b01da03a4075828500424a2431d80dd29ee020405180a90b12238c94e854509e9020602494f7003603ac142802125120a1c31d80dd0102050c2a58ced131e331478d82e91bf1152e02494f7003603ac1428021251218ec06e83490a8b15ac60d85450a96330a2a2c40b05d316f45184143809253dc214801b01d60954142802125120a1c31d80dd0f22224c32693350c720cf4174814309eb33b442e8c150b7a28c43f841438ad6306c114806d0f5e3f948ed840a81030124a7b801b01da03a40758255050a008494482870c76037480e8c9309ea050c4c783030ad6306c0408bef29b90c0e42e8c150606331227ac42901da03a4075879121121934314863900b243e425ec03b11dd124655a8aa5063a2aa221ec58500b10206a7b8081191a38b43ce94e088531d9c3ba864c8693012400d80ed01d203ac12a828500424a2414380dd210a021c99a929d04b216142be858d1126050c02c875712160d340c68311067a0adc123804307c21a642ad82e502be0d24a6c8cc319362d344c9853d07bf14945824349869209846614349931e0b8465f424780b217d44f683e480b3016409e83e482874cd42c6857d0b0a021c12c929d210a081482f83e50d32001402c80550cb2521449140cf9c56095c74b401b80f2012406787950c9a42243618143050a0084944863b01ba52b41238ced2996006c2b8887f0f660d2402285448693009403442478c4e0814a32800f28fa13d44f483492a9d033e06781fd028601241428021251218ec06e94cb00f241a48c88ced003641fc02a806d0f6a220412383e50b6e31d2123c049050a0a1c010928900f241fc0fe919120d2015412a94ad07be13dca30816b087a00fc18882071201033e0fe804904aa008414282052b3e033c03c9069232252b4123805507be13dca30816b007e240212ac76125d5091e8c8906904aa03ba0a1c049050a0084944863b01ba050c03c824719ce31ec21484910d8615c4aa6887e89234644a56862b0c521dd43b78049050a0084944828703fa03bc02a80c928fa518427b909b02d610f4080803f13f6051a1a4c5b32585091e03c82850286189ca079020828746c403c9191295a012432687950ece1d84142802125120a1c102959f019e050c1f3834909220c440fe893b02d601544819119007e091a248d4ad067a07f40b584bd01dd0d260248285050e008432687610ece1e5403c959f019e050c1f3906e8287567c11c9191295a4a24202845720ae050c0fe890509ee095602a91190b0a0f920a1cc93061e2cc4587402180920a140a1864d004209541a4943311750d26024802101d609540a1864d050a50cc31d80dd069231a433987f48693037460286731cbd095602481430c9a0a1401094330d7e012401080eb0286193414294330c76037412a86731835095631d8049050a050c326802101d650cc06e85bf138d008602480790692050c32682850c7603742488f6b1a8e334c12a80210b4251942c0800f19ca3822248c04900f20d2431d80dd1f2e124466f434980f201240a1864d050a18ec06e834904aa51940078ce5117e166c1318cf90606320245fc2631a890d2631d804900f2037413189711aae0d24641479f85c2332a17fc0330b7a0bfa214c25704c6343a17fc22b1041050e0248287050a18ec3b087670f220f5407584290f3e050c6698f6b01da03a406e80250b4208d42c08e0905fe22ec94e88e3131e3bba0a1c79f19a63dac07680e901ba00942d085811c12050c45dce4904a63bba0a1d335253a16140a1485d9cbe1fd61298f1a8fe331a4653479f81ba337c7cb86738b420d22214c04907aa03ac3ca87910ece1d8414382850c7619cc214479d804e1602214c4290d7f095c1308e368ce718ec0248285050e1d843b387910f2a0f54075842901ba306c2dfc2570b4e09841a48e3e8817095c72842ff83b20bfc205442981da) (ReplayFast.packedGroup 6 0x425c7e681f7024e05c44758ca1279d138e8938404819f2824067828b212e138c51885d10805138e50484e3051209bc067828b04ea0a4c60d8219152611de7e6813b02de225c04480b7080a100c12a950708ee0f248de866b15f9306e50480cf00e9282664980cf819e53a42e387a502e207dc84b828b1462408c271828904de2a4a067d4e90b8e425c1458a3109c60a4ca74919b0c5a3a842e387a502e207dc0ea9097051628c4101816f09c64b8c8d9864b0bd6225c0448a0911ca1aec3388a3b019e08c43f8cc1b0fe1216e2e38a0b10b6402269ad0b1027a03340fe8d35027d3506144816f0276407487990b102e21dbc35c80ff052607542f5827f139234e4121801f02524c9a69ec5af0bca192c324865b0aea34e44ad869e941f07844838a0d0dfe19dc69c828d295a17d45074d39848a09fa271cd392062138a69cc1ff02e204e48188ea129d1232e46580629a6b0ff42e283e5194a11b4049827e886f07fc21b4d2f8a2a079a695c8e70ae9291e050809d148d03c627e80f09a5318dc6944215842a098412b8e3a9a53036413f4bfd810e09fa125c26f1a3e0a241cd824b17fa0922486c27f0511216e324864b0016243426d885a90d716944354d258112257a691c55b08aa02da1dac2430769347e13793849a371ddc38e86c09a2b003c0c787b09a230a2414980cd04fd343e8b6828c80cf009c0334d0d8b5e17c266ac289052603a413f4bd58bfa180446b4ba7974e2f5466a4d0983f60a4a683c10305691a2694483fc8d070d340c745738d1215cc3414c399872444a682d51b20b64d9a681c88b19cd340675c8235196133ee9e6829299f3021c679c27328c933a671782571d75138e03a8c9289c31b9c36d8ce885970dcc86c4213a0123f4c27084e30b9e4f3a034c025059601142de887b10fe3f943d982131b5601a2674c5930cb61fca145c38f0515339e306864099cb02649ab4ce38f2e1e541494ce182060aca66bc79726b5335668a82631d2d2f069e093968233046474e461f8c3e11a24a9c35706b209044a943df8a7a14ec1ef422d845a2f045d64395a2da0a42145c39505130a2c14444a7857a39a208dc4a70235334e850846c9997097c6b249579a5e3c6a1ebc95704c60f5a664c00b0482007c2c78c58998f39ac65fc2bd1b2d15862b08e1299770b3ca4e43b5877a0ed265ac5ef0525050e0a195c50bb20732657cd6d045636fa655d5a50c9932a6144919d05250a2e00d828a892f3b8c25684971db5329e5a4827e994b18dca3e4ca38bd211b25a4cbeb28f92ce659c81e6917722ec22b49e187b6106c2ba41d383b2074a23bc4772511277e3b78a088207040c5a447678ee21d9c381449b93be126c25b89e085a70ae41694ca18af6161cadd4c97992e2c6a213c5fb084d23860798b1c8a2b14544704c9da8f21984024c10702060124157497b8bf610b22ffc79312f517ee2fd85fe99334cac5d64c97965a0edc5514c7791e6279a5dac38506f22ed24f9cc772b3d0e4e1c989f2992b3bf46aa81931b7932468b689a8991b4a241fd4c83869a4b0415a4c818c020cda63dc5850afa163449746bd8d7a468a63bd16d1ff131d63b4875f0df519b63b7876b0cda187a4eac45713aa1172464c587119131ce30f846e98df1dac2374c6995e217645794c6798622d642ec8c2e96772cec16682bb1b012cee73882bd1b3d074e0e981b494274694509484587262112026c00f0099231e11a88c690830e0c42045478efe151a364c00b0d9119d60fb86748b9b17347f4467386e619ca503c1e3140d1d4e330873e8d0b002c3a945df8192177a33ec6850cf91c7e38f8b3a8c5f07bc82a44718c5e11c2631c661269124d61ca8934926304ec49848518f0a214235fc6690d7d1eae10687aa98b7173c3bb4003875a000a62cc1852a4531563c1914e891704242454c5183ee54523f0c22f0fc117e6a1a85f88c67002c3194c3988da4a2250ad28301b526a621889a893973ab475d44a7894e285208dcc39139656ba018c031023530e67a38f4b096e36a257ec00b15f920de0458836980b0cac80e4a15895a28525ffca2d1b152eae7818ed90972365a14cc29908ad2dc682b8b30968f2dc42748aac933f002c2fb89ae86472eac5a38323133e2d825a3cb47064a304a5d5cb1f133e2eaa4f0c49f13c23d125fec585001e08822aec55d039a0f044ef4bc198420e0c5704b99a17a14825a6cb6f276a2d2a21ac4351d5d2d2608381e696770a9c1ab46138016184a597c12102d90a1609e918b0ee20a12587cb0f16760df41b18b44961f2adca228aa8961b35fc6cd82bd1cdd2c162c6860114861dda57ec59714452b0629f8ac095cf19ec51c49dfa1c2277c882849a8c7b491431e48e191c2243231ec63d0a7614f457a4ac18efe44eca0a44618efe11842b64abfa8ba04f427c83f102e128f635995c28ac7158c3bb43a98f221c6c51c874d05ae0ea485d43b786e20eda518c7a503fa1ec449a8220943b37c41148cbc940700ec09380b893f718b42e549ed8d760ad24f4c5eb0ae9276e32d9254938f4a241ff499f86420c9c03149878e3628e24bdc7190eed25e634586910b2e19324b8cc99046a261a4b6c231044e32524adc1290242007a4acc03d08a6268248ac65b05c524062bd882a91ab49e42468a028f57314c3d548d38d22165a45fc5850b1a)) (q (ReplayFast.packedGroup 6 0x225c80e89c90ed201bc49283ed086e0a24145864b0c9207440ea81f704fe180c29081e913b628e4691808119220c8c5f541e980de0fb444b813b03aa017400585eb203a27243248437051234e4209801f02b20104037889703aa006c00585eb203a2724324843705120adc492876904fe090c0fb815903d21a94275828b0c96174c04a80b705ce2f54218866f0a46237c4b6844120562ad48868b5288832ab45b78b3f08822d2a46fd4e9141a23ec1308940825324dc090812900ba2ce413f489787aa0a2c21b828900de006c0058ca111be053460d88f70cea035444b48df80de10dc144828b09ee17ac2f2864b0c92002c868893f04fe2c142ba88df26c1328603783ed086e0a248b684eb051613dc2f585e50c96192400d800b03aa05640fb827f016e2c142ba865b0cc60b9c4c8802108aa323c2918a0d0412326264fc0af014e162263ec14d183723dc5f24beba9fa30f475e4bdb81fe23e25eac74d10b60b9a5aec79516b7006c6544b3da16e323a26cd08909b125e63ca800b12f10ed61a783b4948f291c555809914bd28ce519879e966742145fc93609043208468e4add8c7600b2410cc7d1a2e009c67a85bd104125264a48b2c922b199448a48219a3a208468b4adb9d723a746f38cb10b3e1f82509cea31d9632cc5098de89583184429f8d62943f3b446f7822f197100b6a718eb91d3a379c0168d18942b2d5c52f8aab296a2d8a507cd211c6a097477048f18f0a473226cc64d0c4e115c26c8091053113661ff84290036283c02a84d9142a079a21aca1f11e210fc21a4a3180aa007a50fcea51d9a10cc7584a13804e2972507c64d07fe0154ad2430b84860e4c4e4834f06150bce1e182f3104128369958b4a94130e141b78ada92db252c4b649cb8c221c2c560494b84c2327a4a4c385154525066688ec291f7362474745dba16a176a27acaad169613d444f48f19d4610e474d48cb80c613bc59244898cc6122242dc65b2ad91e7e16f92b505cd1c9e37e855a8d77018c27988ca8cd7272c74e4569892a3aca26ec00b07221aec3b48afd0cca0d5a050c4dd0142027452844dd95d6026454543b58c021c9a18ac4dd13a1078e08182b082e32cb44a48a58819f00fc477407596662d2c18a8b2280df078c03795b50ad20ed4a1080cf02e201d4688417183c601bc2b495b514620ed41448dcf03fa05c22b4c0cf05260ed6ab5806e82e305c407741d7919e1dda037c0cf1462075c03783b505262fac8588d1102763f4c23743b583ae0ed2037c1d7019e078c1da829300de42c409e8403222611de5a48d10876b418442d41d7801605c40678a310f3e40841494171946205bc2ef808703fa04fa080c7992111033e06781e30ad1033e080816f024e033c51881d7212e262c1708fcd08ee31b40108adc8203040423b91b2820305c40f1801b19521e44144826f04aa407423b800b019e05bc2028403076a00fc84d83e10202007c095824125520b7c261c5b3255505c60ff817102721e6483081e3098511de0b78a310036177c0f181d708ee1c04ada909f11e219ac636890c91e34be43588795213e56d401d801b20462f9463b808904fe282414495d913b111de0b78a310036177c0eb80cf212e11dc4c587a48ba304f48c6953b044511de00d816f204628c42ef81e311e20a24316827f02de28c400d85df03c6075c20185d108ee3f4a478d0610f32130e6558402850b3d7c2618f8483c723ec5098a3103c623c40fe80ef142623ec0f188f1216224f450988fb03c623c4142942100de3a8450f8941298234d4ab582889283284c47d81e311e207f4052800b027d23c65188293051a07fc31b8171280a09fa0f1c1e3146207f407781e3216223c449ec00b0e9523c60f1816f007601bc858813d116e0a14a108ea103fa23ec50985d303ae033c2f683fd11e2530405c9127141e28343cb8cd491e307f4052813f1296250447895431279296e5ad84ed16b123ee0eb8a3102de078c03781fd11f520961028bd5104a13820f1ca13052655ac14241d783ae078c0b84a138bde0a12504c7690d5e2bf22efc2050076021c8428589112d0a1651882850bbe0a24149806f216204ec09e8ea1141209fc9b78b490b620ff2504c2850bbe0a4c0fe806f051605bc51888fb8bea03ba2efc1ff0bbe1d8c1d245df850a40c40ff817102723a843cf8a3104fe0a3406e816f20c237dc06780ef027e177caa388b707fa0b848938e0d1d6a33647c78f91008a2f6a3cfc1ff051605bc0b88139146217d483080cf076b0b841eb428585160ed43248a3114120a2413f85eb0036192c142879f10b7033c3d2c2e104291e7e42d918c850b171c3d2817103ee002c0678ea11fa60014008902307fa1e7c10988fb050a123c3908605083e20aa1dac3b504de284c1444a3183aa44f2497ca5b14c50ed6504828904e20a2c0b780cf212e0ed47e6898b024e0b840109014876b282414482710bd6179400d800b019e05bc84b90d3076a04ec80e93c31a8224ec3b486b91392017412881e921aa090c1f48b99125e26a45ae8b3d16b24bf45ad43b582de006c8698a09051217ac2f2800b0c92192c1458a3107692a4e1f0805c876b2e9c010812902420b7c47f8665076a15d2518c2710bd6179400586490c9634f432d813900ba0f8458285749413192c85548eb964a13c4031466b82de) (q (ReplayFast.packedGroup 6 0x9f24b9c20712e52da60ad8b68960b1bf45cc42e982ba0ba2467c761119d121e2bf8486956307ac8a0473d87561cf21c3c5fd160907e60fc8386936726cca324983846a260a491c03b12451f3604487cc8e73023c39c49d9871e27624f1cab113c5275e18989d69a2f0f7c98042a7854e254a685ccf302311076627841c99eb2ffc9dc8e66989f0f746274cf19b123cda66cc36115ad32561968cc08fcb383c3f28f5e98072b1c1c28bd695831a6c0dd437386e60d9c1c08c02832b065464a42ad81fe4ee456082ac93ff563c4ff4cd5a25a0a4a258c4b107fd328e96780b7244a0ad208cc1190eed2e3e6518d28963703cc60f4adb81b20a3a532caa306da2c6a4ffd09908024a144ff4a1f886a08d4644473795b63222083c2b1055e041c85246738ce61cdc5ce419f958e2f4c5dc8bad17a21e2c0cf427d84fa503a18ec31d081f287c532431d8d76250420780f300c60c744a28b8e9283250464c47af8b0a1b022dfc7af0b7d33462528ef8998f01dc455492f8ec224ba4e3c9c719252936a4c949b0d9e1b447cc48cb83e62932296c8cb0a5932e608182ac996736741688f18996320845d84b0f9762424c5874ca1a4724f825d8ccbd1e0632846f84baf89e22eea24fc49f096e12746dc44b19fa6424a24ccefb1dfe1b2c7814197893212c47854195832e06525c8c49f1f0a12946de440f973a2ec45c8840f175d127e6e18f89093e3e52650c5ab0b5127264e4833c89a713542698d2e8213042400f4c4f81a611ba610c3910559107600f80d308391fe63fc81b48f3b36443ce4c1186723ef2369c6d3231519a6156866906b506662788bd8832f065c0cc8cf086ef1aa42788135099e4d141bb4925924a007a605ccc7059a0aec6bd4bef8eb245322c0c5810f392fae0f7856e97cb2dfc2a18ab4914b22942b346d78f0a1b5a5eac217067927de82188ef13ee04aa1a4c79b06912e8e0af82e4971b30c42788c2a939327241b54a45a4022eb2116c22d148a285424d4b7183b607540da4b4f85f60bf41a881df03cd035e3c2877f0f12313a069c0d301ad2d364109327162d2d2e08188fe86d70dac19e4b3f89da2ebc5d1836517b92b765918bcf17062f4c56e8b9496732c0c0b54b19a0f2125425682291c312c5e1679480960706bc0d481e695bb1e0c4a34adb8b5235c2560c66924712ac629c852518210d460f3835119c114b658c8b1f16362c94593852d081d2abe11a8cbc954b2f5c2948bd094cb2f442938bb886bf3e9c610835f181528c6292853b17c5287e29c8525177927ae0fb89ea8ac7568c804833c89cb04f427287610ac5285697f949306ae0d5433393de9427566c6ce46418bb21902506c0f31695158e3b4876f0ac5281e35182b1026e05aa4f5c1bd21464c9a4b6d3b9140e05aa4b1d2ff23a124e65528aaf1562103c55346238c460abca1d89128c470d6c31181db2876078a49bd0271b690b3e1678e86925f1da43b787710ac5012602482b091f745b47e98d28918724e495447e7971a2a2c5f98c31185e1f9c5ac48219976258a409cacb17ce0dc45d245dba28e3f4c1fd45218bee4302287c1ad12ed12860d881ab121d12461bf8aa8805b00b4220c4fb00dd01fe8c4807e886b342c7a08dc9094236b208cc601069e230c47f40818dfa1482016c081005a04649e689ea88530ef414441198232176c2488081005a07dc08f81251026006c2148405029a25dc21b8440823300b42ed8127024a047c24881f70102006c409850f0232552c21a450f8d3a30f450f8ed31d4e3b446f78cb90b36009c022850e9027002c21483ff08ba069c0538a308bb71244867802c8b7b571c5ac4491886e16f42488441805a07dc040801b04aa32a4144901d0ec624dc01081270882447c85044918b7a020424845bd886e00b40fb81b3041616f400d800b004223ec5988bef0a4602046548779192653dc581892f0c223f842d48e128b7b10dc040863b0512099c56d402d810200b421b89ea89d301142de85da892353f456e402d89d21244016896d0102157c12a8899203a2cc2274c06f09d60a0c3cc849112da02042af90890036324c5238a1515822dfc53287d1162d0df61be91d489b307cc4094491810225b450684d904aa4074016801b080a13ac248892f160602644c784e889b307fc3cc828309b100b64b68081003618ec506802d0abe0464410402d92da020431d8431005920865238820941b0204649496d803625b401d8be5134a020c03789b5851626b24b6c081136a25b44f5c79116b513a6248892f03de204c0e484e892db26d40b7893f0036408c05b81e912da020431d825508aa32a4144901d0ef21d8c13f8c9309d610c404a84f7131e27ac8c18a0d039a36445094a0d89222d34930910d169d27ae4c889eb28c126d60408c5d0f32006c8119507211210ea4b6c96d010210a401d801b134a2f940378083135925b60408c5d127e43440b7801b03d202dc81184512a0e556427b843b28c21e442c3940d0ab525060318bad063a2e5249bc45716e124962c4805c923b011ca3948fb993e524246fcb1d165a2a8c6a58b26912f022c48e4441936a09fa185c2571ae907a600493ae8253365c76c95031df1020621b864b0c92002c2f5806f07da0a24145889721e6407409d86b90ed202041058129264e0c2c13f81db06b5020600d800b0bd6) (ReplayFast.packedGroup 6 0x4dec005803d0036276434e90d102862ffc50c835b1926182a0eec28b08b200f41f39387025213dc27d80e903fa0a2413380df03c60e6494b85b31056029450c882f136e248c09082d9148251d410d81dc83c70a2413380df05161164074803d07ce04a427b84fb03fa006c0f182e705be053409082e9135a23dc00f845328ea086c3a78277042e1e6c33286bf1381078e0fe88ef0416008467441dd92d2063c87b871f0d31075e4c983df1cb507367758c951e29050e101803d03fa145c50c890080db006c06e806d028504a60a981fd08b20a2c47b80e9120a057c27b84fb09d607341cc81e307fe04a419a832f07460ecc7e981dd21ee075c12d822d954e29920ebd0f700360374661822d0862315c0c7871903ae18546058b290bc22a8a116ccc329ee0d42094c3ff05160c4c07481fd05120d2409485b50a2a08b47f885230e8a1d0c3398c9913ca4bfc12d8afa8b6b0ffc34e832b05ae3f4c13f876b06ae28ea116c289051607f428a8ff1045a14ce87b86728a2b0cf47e9863882532abc094434985120a2c18980e903fa0adc34e88c5067a0d2429187450e862794694946128a610c4205932b04b61242205d4f701ba330c1a8ced910da32f21a4c2b7067a1a74605822d85f2198413f83512191078e14584f708b203a40fe81cd0732057c18984fb09d6006c9c383e7252e16cc9be81e3066a0a24116909304ee57e41a492e901e62b8c992422d941a2aa4afc41e38016037434e88c521ee02ec8488c0b0ce623d20e6c45901d20a2c482815302be0c4c27b84fb09d61454a7b83ff03c60adc195833505ca3f4c24686390e6e096c0e641e387fe0a2c07481fd045a0cbc7e981e3081632e46da8cb104b62992205d2ff1a95078e1ff832f1fa605d404a874f03c6018c3c2840b04b62522205ccc3154657445a341e387fe0cbc7e983a3050207f414588f701d236d449b81e30bfe258c081837f04a2141c64d8aac845b0c4c07481fd003608b4291882119322eac33992ff142a287c57d422d867a0a242da828b00160c4c3a7822d0f3614cc7d982c104ee0c0410c895d0816126c0a1453386260be42468cc31a0114560a981fd08b20a2c47b80e9120a002c0af84f709f602549c383e7007a27144ac88eb07921454195833505ca0a2424681030d7e007c28c94750436345413b871f144514563a7828b003614542ff8db500c616dc4a48e5b1462235429988128b6f037447a432d9b6a1d3c00580dd28ea062c00f8a3118b2326c532832c8a2b1d3c145800b03fa006c144879b067a1dd44ef85b7267a09dc10b8db50a2a1fd451887b511bd16dea3a85b683c707f447b801b1b6a32cc0f1896302060944283432d996637d419694db198124e662689390f125742629cae3141931365a8910b15650cb66758f67065a3ec2582c2571ca927169c3887091eb3bfc65e832d1dcd141e2838c4d0ae111660fe80ef019a41a400d84592366503c13e86010dc23e7a22ccd49295a43e40fe80ef019a032c064907d232246cc102940f0492567c50885850afa163427d84f728c21a7c582913108b2156c92e8d3480cb36240328cce8a2f0834629820b21a223d2216c517085918e600d912d0c723442462c57b118910d621a806d991205cc0368d70869b023c081834d13892aa6079853d1551352e92e855a9a9335241d1828106760cbc14581fd236603bca07827d0b0a1634300877709ee1b026a4c1fd1a69279613b89e49a8f023c1a692ef19c1078e08181e295c703cc5714067808e019a2dbd4430b6d2abe5578efe9a8b0cbc80e8761074934f612b8ee09a730d3465c4c979fee34e251ac25304c2391a3baca350ee91e0614b87808c172c7c5948b2d0c16325a4eec9dd0a7e34f24eec9dd178506660cc806280cf019c01392be83c7078ca1d89609a47348c4a443c78b1a346a07ccd9f1dbe3c747388f0901f20f1a0eec1dd03b6040c6314d41921606e40ee817d19c20cac15a4d3d8a822b3a2ffc1fd00360cbc14083a30bfd23ae1458a0091c323ac4704683811e1a0a390d2792142093c39085188c47208447045ff8bfe1afc3114d398e3e15d269ac0ef019a0a22334c669140d11de00d84031fa611da036d2f100d917fe0f381030bfd33b677e82cd1b7929ee3548a7a968b0d9c1c08b448d1346943444ccd8ce2541a616d59f2365308681482fd2ae52ebe5d780628a1741d4144425b99da142c12d8cc2828346340a04bb599ba30b2593c0b7036225da522cbd7175a0dec52245a9999a16a47004775976a1dd249bc9370935187e1ec861e821b002c00f810d0161258661089608a1f02dc01d850e9233246428d4b1d8b2e0a3257dcb1d164e14949954ae1866a0a4a569c17d037121865698ae115f6477c4304d2f8106036a691c37f07022ada331c6631a3534869f28062954f0dfc1b38aa69a3b34740314c5b80e62002546c4f1151921c61f3846a8f9321c4a28852717c502061dd92ab0101172e10f85cb0f92316a68ec4f114dd340624d81cc99bb33745dc853b1785337629c853f17ad22de45b83fc894b3c4c78284a51b35320ead382e6954b3404118823319b925be13f896f12550f6e1ed8c72946328c455249b38a4e14fc623410d8d360432456c20513651df63be88ac8e73081439c411b89d6046a2ffc08f19050e3e1c785fe9733034469c427d8bfa)))) (q (q (ReplayFast.packedGroup 6 0xa040cf820ba366078ea0795ab1205077e38095c30d41075e3f9874311ad07362048a06834b4a146da89d100c61aec1628adc833f46a450380ff0b1a503c3344129a1d6286a048c091085a077a07cd29506420c5c5f640ab890a08fa036c48d05c5008603c802080cb334c47d402189ee07f422c80e900ca421401084bd135a057c0438cf3049601b4169935f069a0b7a036c021029a1164032908501d207f42fa84bd049651d44d682e901f6057c12883ed07ce092c15b808719e64214036828101560634127857d0b1a557434c8b0e81571a0c98b830905be11542ad868f01f101b694e82892b3e0634896948e804313dc036845900ca021c102801b0156196401e802105024cd427d8f9f07fd008627d845900ca021c10280ab0cb200f40368a1913e607f40b48139026e082c84280e900420adc17382dd0732198415a91c100ca006c19f845913e6021c06e85070ab204a44a5961719e1008622c8065010e08140558659007a01b450c89f303fa05a409b90d104164214074801b00420ffc46489d124aa33d459e823f033d061699a89a70b1a0122055c45900ca021c679908501d224140e680ab065e0a0412389c3266902ae0328459010e33cc036955703fa03a48428905039a06940eb8ff1069a0d444c8815300360cfca3a8289056e0c4c10284eb07fe23247cf8ba314864d84ab68353031a06144a981e30a0e02ac2a593a51e6e3e144358dbc8253221c09441d783fa1164032908501d224146a3808719e607340d28153062601b4aab84eb00360ffc4648f9f05120cfc0eb833d13a249549b094750ec21da44c891c11b6a33243a4855b01561dd477b8bb4834b1164032808719e603a48428905039a05d40a9831300da081404a84eb03fa006c01e83f312b202e41e48289067e099ca3a821b0316007c7f88103030a0b943379093034a42fc6f58c531e5e1f9210dc20503fa351c0eb89c9065a486ca5041a5941a314c49c406d89ee0f9c22c8065010e33cc842820501d213ac0fe801b01ba01b4105816921a2286409c821b09f60fb4133828104de324c0d2834329160b9c16e85cd13a20d3c3bb879b0e8a1c842f48571025209847c9434383fa03740108a0d068642ecab9869d11fa15721a1cc9d091a10d20d2d0a1049e3fbc21e406d88b201940438cf3210a03a448281cd00da0cbc14083a3266a0d0c1e3406d88b201940438cf301d2421448281cd2aa6054c18983e7040a13ac0fe83ed00da3fc4144834d06a206941a4857b0b0a161c1ed82e526c21a647fc818d01f215c464d854a86a30e6417241a583fa3fc400d81a4862328344308b1b06f22fb460e8c19059717641bb41a5a10a0b94165879b077628dc36081a51a350b2e1729085040a528c34b80f908aa27844c840f98e861d1468d406d83fa03a4aa98313210a351c19e831124e60a2435c826713a20d2421882cb0eea1a740368db501f10d26043945328c221cc4998b8e859710c490d85230a9e102c1a48a9b15f60b2c2484349a1262832169d0850dba1ba40d2833684b306940ef4247810e33cc14083a30686077a10dd085010e4cd412c8585048d078e3a2874303bd075e6a3836a839b421437286f7137206961a98b3282273c7c12b8e4280cb13ec0324067960222f43f8406580ca050c033814d08b200ec0fe88eb00ca019c0fe845901d20fcc0af8113024200ec0a680a50b1610c4014801b01ba37dc2f88a1100860732089c28b0979019e22c806507e603a408981d709f607f4105816902723a8414085d309d6006c464814307da00a417381fd18ba05a409e89d1041601240fe8169027a082c0338c8f0e6e0b4c73c4067803603740338add00c5019e73c81a500ce35e20ebc11308b201941f984eb09f6050c86881fd0416002c1738bff1432075c291855f128242943398baa83af1d3c3ba89dd14262502089c45900ca174c07484eb03fa006c0a986f909ee0fcc1f6828b119224144e8814302260cd41978281009242b46da806315ba00a439b4143803623242d792550d32439c31c4113851245b40fe80e90516006c46489d111ee37dc7cf831301ba050c19582e502061cfcae481130ab2156c21880ab0c72007c87380430b3207360e685990fe222f451a41cd8fe222f469e8e3482271d3c24d84550226075c77b414383fa03a414589d106260cf40e6852303c64cf46da81430582326486e82571c6a12e46b941e3851207f414588f701d2006c68894751f661dac3218ce1015632820e6c3130e9e126c3ba8cb1267a36d452241438eea36d429941299e2e3b746608ef70b4a21b2032c12908b203a40fe80dd028653dc1ff828b039a0a044e3928903c600ec0a689d905d223dc15b843100162904021806504c2102a0f1c1cd025207f4105816921a204dc0f183a505ce0b743af866116e9078e09490d1028611640e68281138e13ec27581fd0036002c1d2937b14321d7c34e835b17fe182a0eec52d1645073622c812902860a2c1ff84f701d207f40e6803b029a23dc500892301f610c402d86391926263c205405b8406016c00f41cd87fe07f4105816902720a247e98ca6828704a427b84fb08b203a427581fd270e0f9c14581dd05020e949bd875f0286078c1748453039a1464246839905bd073615b80dd154a1e7472d81cc83c70b9c16e85b326c9050e0fe83a50ebe) (ReplayFast.packedGroup 6 0x7362aa92ce82730ce427d81f70482578409c81cd245904e627d82412aee04dc09c91a906760ce40fb95e103020e44631842906ba1dacac18223121910a61ac83910dd60cec14482730c990e4619d8021052613ec976435986760472120c11f024a090419d814b0852242a14dc08b04fa037c46c42418722060422088ed048207dc27d811f024a0a3c0418fc2851f002c2d1865c8483049c08f84fb0302002cab583590536125c14781b3024a049c08f8181072207dc00583bd04821fe432e428f80420a3a24bc181055a0d521acc125023e13ec0c0839103ee0084005935f1f9a24ec3d883bd01a626c48d2909f24710a6e3ca829b06b23f444a8429b8536427a24ac46904fa11aa249c18103ee57ac228911e89230cec9ad447784e61702100c793040111be329873c840308041d2422b84561162024c6650091116622c826304c233da22ccdf904be33fa21fcbff00c510f611185871a0d10e61dd82de886b15d42ee8b98833f1da43b087ab033d0bf63b082fd12c110b621b828c8817002c3498ae687c7427cada8c7687bf1e548ce43dd83c2143c4bb803523510f6e0ea91a08793005c003824112550ed619590c6821b05641da4109809e080c01a80eb02b6053c0b08981021a04240f343c78042047c0f443b5804231f21d5c02105190cde3b0879906d506fe3bb8337159a06fa1ccc5dd28e103e63b0884680eb03e403a43778e8a1d0c34988e70be10d4e3a287430cb634aa129ca351cb6094c13084331c990d46495828c869f12244df434d8152079a1a4c6f126f90d0e2f18c74862b0c540f3433f829219d2024cb4f00910cb631d811d80420a4a07ac65501ea0472190c78922a6315218ec78927f10c4645b84048613037c3bb4303872e0a22180cf391e5210e479b42e9887e3dc2169c4931d463b0424a8ec684a302f423742479fbe0382082d0b7217a04140b6421f840a1624127824d077a242a105c02115c107f62aa81bc834b012c06d419f8602087a0c2d0a108b505d63008a2082d315543a741439a1656b2077c24d049218049d140df8c02093206ec97d19dd0336229874e8197127c5c840c9a07a4f2a056c2fb1a8e079a054c4d513a101e633283b50eed016e1d580470f410166406895f0e8d010e37680ce80430a2c005804300f2008406480a3015a02a40fe874b0a42196453a80cb1245010e03c80210192028c05481fd0086002c066880101ba2482021c0790042032405180ad015201640fe801b07da13ec27b815f02a637dc4648f9f01d21d5c48589971a8205f40c1869b1442162ca3a814300b60b941408217008503260108079295a4644474802100f246440fe80ef0192267a06ec0210192032c2fb91a8819f232492a40cd8042052c342405980f20162033cbd50511016e144832f043d016601081fd00b213ec0668127024a047c033802109f6033408f812500b5033601081fd0d0a05aa02cc02103fa01640938125023e016c033c93d00cd016e0fe800b1285016602c802103fa1a140b44059804207f402c81270296049408f805b00cf184c491405b804207f407791910192032c4cf4059804207f402c80a9015a03a402d882b0afa15fc2c185b30e96265c3ab890b0e9e35040c18a2105ca36d43e495f880b701640748021015a0c4c1ff840502a624144cb818303f20f74838805b12620cd420284eb0962152c07989e280b70ffc010805901d210140a9899703f20f7405180a9120a05f402d818313e2242c27580ad0626019c19782810bfe0ffc01081f907ba12c4605830280cf424c4708623262a302a02cc02103fa2dc407740439b6a0c72010c28b00f2008406781fd00de03340778059097a0cac0c2801b01f63044464826701be00ec0a588f7003e162c7cf85750b620ff41f08a43217a016c1e78599008624d4475843105aa0b6c15b810f0502067c00d802102ea01bc189809501ba091c033899319e61d3c12c85230ef20c4470288b0833f3ea4130819f05c22c6424b419f8b5253b46c44059819e099c06f8185004207f40b580590b62094202cc01b030a033c0fe802100de099c06f80cd01de05ac4178ffd027604e4942828107fa1714652805920a601945c7872511b223244e882c524f2148c0378313196228bc27a94eb274a22c430783791839033e03c802100de061401081fd0036067c0d285b105120cbc19d800b1192281c128816b019e076c074820a84a352b441792a4834b061401083fd0b8a174c0fe801b0512414c197833b1192281c0d2814b04a203a44914251803607f40c2828906763e7c0779119236506968d481a4848f2c5c5d8423f826e2cba0c2c0790309077618486bd2379067e19a8288830b0084037802103fa006c2028403033e00f49c3818506720cac19a8fd303ba052c16d812111ee280400584530792007c3a7805507c20f8c3cd8289043609cc39c866312d2424c170879d131e3c3210dc25b0f4907760108405007a100c0fe928502d646a484c813916920a2423b8dcf010e26da0c2c021080a067c9c3803d080607f410d832f06760a047e9800b01d223bc942816b213204dc41781850cd220ac1aa857b0afe16cc42e89d11b6a4db40ee86bb12e1086e0cf800b004210149c3803d080607f414480e908da23bc942885d100230e42e48bfc833f00840fe8d3501de52b48c88335065e)) (q (ReplayFast.packedGroup 6 0x23da32dc28b0cb51b2614588ee8d7f0a2c43e46bd851623b235cc28b11cd1a8e14588e48ccb0a2c332469585162372346c28b112518e614588d88b270a2c2c9458b8516235a2c0c28b11a103ee14580fa8acf0a2c3bb41e78516079a268c2771ba90dae5278af311e22ba21a6c28b13a50cf60bc84d0849b0a2c1a6420587ce115209fc2d91065045e0108087027e4f5408b41199a2e14ac29e8543188d045e08b813f0232320c0438205022e04fc08c92d1049a4d841dd85af0042021c8ee94670042408c16e829f0446324c15b84310b020cf4228846d28c10cf66498cf0840b045c09f811925a24d8404380af043e0a9416e41198516021c1028695023207dc64f8139024e22b40b68c81049d04660ba8021010e434c8ee95650dd21b7414581190bfa2fe208cc28b0d2a1a340438205049a177408c82dc827f0084043869d2b0652840ba93610272434ca33902323ba05bc3748223005a42ac1494117804202dc08b869d294204e49b04117810e008405b81f7040a02d401a813f022e04e437486dd0d2a22b45994117851600841028087016e21642fb81f7016a00d409f84eb127e434443e8021259e4b1404380b5007a01dc50180b7012a045c2d78c82822f434401094f703220adc125802d19260a4c18e8bc126b6578c3af852325ba101c08b8d89089220ec4348566822f36bc08b8f42830b4d840c2433381322b1a083c10721ed0cc6ab5811c8623365c14dc037106505d6ab581748433086414441758d6a0ccc3e7811c828f0a2c0fb88f70d0502b61458981293d01e6145828904e20814010815702960a4c0f3807911b21b8c0ba407985160084149828904e2055c0a585b504de057c0ad8079067a0dac3b486b9015a051c4718b392142488c92a86390c25051e14580ad067a0dac35c814b24e6051c0ab889702be17ac86a887320860c42056c28b07d2162a03cc0ad00f202b4139829a80f30a2c37a82d511b22f6c38d828b05aa03fc17e83d317b6308403c40ad85aa03fc17e8157015a0cc231cd05708ae30f2198c2d50d460e8c19e40ad85160bec0568897223209c431c864b1f3d0a6e14582d5040a0a2414d83310742008465c86e305191a8e35183d30c922322358c68f0d2e15d2357c28b03ee25d2350c3cf29551a16337925c895b12b425784288d0707dc364443385161d843b4876f06b62f6a174c2e91ee610cc7c9467393d620ca24ad16d2b3e1252331c44f2a950c2602f806e833f0a2c971826f001e067c184465d8516276a32cc705166517d614585f48cab00847f6465384ee466a309c6130c87097c1318f1e8c27359c1308d328a1f0a2c28744158c26105231cc28b04fa0c22318c67f0d521b5a235c0d308d5188e27894fa8c2713f4247460b845e29722ffc1fb036917d64c0901a8bdb26843ab8b268bc74284acf9573139d178601086f286170c2c6e045dfa4fa1fa22dbc5b71121163e05181a70b1e1d5a151c5870546088a2e6c0bb0e99172617c8c628b8b098477f40a9836202a44cb45c1804202da2a5c76f0a95121e2c68486886b0a2c49143d387a626ea00cc019086911de2fe8476821b0a2c0864399840a0e62299c1ff1a89004e00985328b6f14e44d945b58042177a2d4c28b12590136145804c85fb1dbc17e45a380a64b9a2cdc6311731165601d80b1035a0a2c49041f583ea00844654069845e01a2179c59b05e513862d784e08b17055c5b442a780160a9a2c2c2b71699158e376885a8abb16cc50b454b8ee2233a243c595090d14ce0028c4e8a5b0a2c60d452186de272a28bc5af10491456ab48be1083624bc2f582548a1f225c126450b801607dc5604507a50a0c4227ac03f1fc5135611d836d242d12f61618d88897330b422b40e581ca1efc40444b1960a3e6a24fc025005e322a24dc3f300dd124621682888853375c1308da2881300d4aa543fb83661d3a1b9d21b225e164a1aac34f26b631b43b18350869f0a4c144862d04fd0ac60a0848c84f307dc0b6816f06aa350a120d361144206d20f2c1f7001626bc7bd8cc7213104ce1ac805081a30dcc068959281b707dc00581b9037a4264042817d006a22aa068c36f06f62e72028c021001607dc27d816d02de01dc2c4813d01a21d9c84f87012b6a578409c8293051a1e5c03287030cb6236c35880510b6610d2068c02101a21bbc66b829281a313ec01080d1026605ba068c0d10bce17b40fb84fb2bc2451c06d8021001613ec4b281f700e601dc56a930312aa1abc21a828c81b70084005807700e61a6c0fb814f18be079a068c02114520cec56d81f703b6079427d91a911ba008400580770272578451483390676034400f81e107e2545c37a85e70bda036c13c88d90dfa0d3a068c0d1052104e60fb84fb048204e4158816d07230cec2f7811c856304e427d824100160ac40b786e3048213ec158835902dd0ac627d82410722053c483814f0042002c6a182b124710e4609c824109f61bbc0b786e7092217bc981413989f604e4ada955103ee13ec1208139213e05b491c816f06aa246c08e43558042002c158c035193e4e7a09cc1390562053c485833b03020d741aa42b189f604e40a7890b06760ac463a923906bb09c414442b183ee09040c08139004213ecaf083390676409c2b1814f12160ac4a3795830a160fea158c181245a10240dc81b50562) (q (ReplayFast.packedGroup 6 0x35f4568820f1bcd12065558439866a0824561439395560e4c189832715e614141d843938042293c02f813d07262ba483d8438885313dc09e890902de05ac84c831303fe2b7c079889f0a462bac31e8571095212ac27987191ffe120c2148af311a61b7a21ccaf3073f1e1c0108a4f03e20e7c40c903b299250f2216c32715550ec6578945d079e13e40108a4f027a0ec483d8ae8876307c43c580c50c364d9c682905d26f221242e9881b098e3dfc1898735147a2bd21c9c1f1018a140c83383b10eaa1edc579883f243e517214dc1d11a75077e5c684f309da30da006c00d009e0dcc8a390c703be44b417383bb0f2e0f8a0efc1ff001a0dcc81c90c70b0e173c2bd914703be09bc10a82e104121aea006c04f053600342408392801b013c0ae815b02920084005800d08590a6e027803702ba056c0a481ff00160a6c45888870d36020c0dd429b82b60524027829b0872077410e4439809e00dc0ae815b03fe002c21c82750e7d10e601b80170256056c14d912d03fe55ac1d28761237a10e4863429b809e00dc0ad814903fe002c4b9829b011a1f2436b912d074a1d7c28f81190b7d12060ad802104ea10b2205c02108590e4e01b800b13b21af4896818b0ab50dce0ff813b268d0b66893803f0cc204fc16c85551ce9091e123882c862b020c44943078016165c4f64301990a098463f40b3807602ca178c02529a50ba601789670fba1f143eb884b05a212041788537201505661748300829b1a6c3784053829a056436b800b021a165402985f6860b209434e42b3835e1b8c00b804b02050a865d38ce90493021c8ee4219849205bc4d186330432170c3c88777225a16bc005807700e6007c00cc0190511086631982188493092407c8a39130e30145194249881618cc00585af0d1e086490d83530b860b6487986c1001601bc3b483f100e60554b02895b091656dc18a42198f22002c3388566840f15ac60a41cd89ae1dc2025c2710491002633080090d2e012c159817d264207dc4d781cd0371012e0c0922500121a5c2be81f7223224ec64e40098272012c6308b7103a6242c09c866106e61e4402582190d3e081c2cb87430ace4df4630822300120ad41c993cd16e21554144827f048a0a847f3801f00e600b2150c1d300ee5242004c00900221a0a111c3050b9e088c00886e48433486499081bc809719841b987910096486410c92a305ae17e210cc04b06e61e4490c9321219a1984103921b0b9a142c09c869f05ae0864187404b8cc2081c1b985970f2204e43a181b1079a4df434f85670bba0c1c15083050f361b5c016804b006a007a2eec1b1035615543c8871f005a00d49cf8ca28a1704e40fd879326fa0e921cccfdf20950dce09c937d19f50c360108cd4837f002c2cb41af84e6512a09cc13911a21e3c34986910d164f3434a81af03a606f43a18b71001600840fb89af0f82350c3b3817f0dba06fc186839911b60d3a0d7c69511a2002c34586910f1e06bc010812506e61d0c2b385dd16390dce0fb93cd00161e3c3a683730a1606ec38b8a210eda0a220d7c8d100161a443b4876f0dba19dc90d81af0352047c092828f2b6e232c3d8469591a2002c46a81ad034e4f344678695067e0a22467c06f0dda233a46ac1330bde25e2468c6ef119f25e419848cb829605240a6806e8bf3049c0fb921b219a26648b890cf0dae1f9401a85f9009e0c3a462c14b0ce922f690c8b32843f07dc3e4821e916f162c32e48b1824a1aba456d147144d22ae1fb92ac915304ec3574897993e55da449c14b02ae10d2446cced19e101260248db48aeb16bc32d85748ce70b643308672816702cc0a581570dad177e2ef888c910f01dc03985f7055121f6a238bbf0c222f9a439c5af0dda17c2436c8e30ecd1296417869c832f365c0cb84a486cb2d6c08e435f86be2eb45d0836517ad0016002800f18b521ae0fb80212aee01cc03b87790d05218619c805083cb26bc0bf81e486070c0c5c58021085a0c0c5c58b11066a08245c1485b862610da242c01f090a25aa423c37919b11c7e38f873c907718348a6483783ea40aa419c0cf0c9220be06788258f2219722f1c5e32365204e99d802511512026a7f8227046638423fcc227046638822c7d01b010602140b1428b8516163a2f6c28b0bd902a614580a88fd30a2c4bf47e58516341a21ec28b08790a3e145828e86e70a2c1b947cf85162602046c28b01190c5614583148f930a2c44b43dd85160f720dfc28b037d0d4e145835286ef0a2c1bb43e385160f8a084c28b0211050e145814280930a2c02441e38516078a3dfc28b1a711ed61458d4683af0a2c0eb45cb8516172a269c28b09a51ec61458b0289cb0a2c27247ab851627da3d2c28b1695122614584888f430a2c42d45638516158a250c28b09411e6e14589968ef30a2c4bb4777851624522aec28b0ab91dc61458d1a89c30a2c270476b851627f23b3c28b19c1145e14585168eaf0a2c4bd41038516040a2fdc28b0bf5109e1458426870f0a2c1c3474b851628da21dc28b08751cfe1458ad482c70a2c0b1473d8516279a36fc28b0dbd1ce614589f48e430a2c4c5471f85161ec202ac28b00a91c76145871c8df30a2c41b46f78516244a37ac28b12211bc6145890e8dc30a2c37046eb85162412374c28b12051b9614588fe8dc70a2c47c46d78516) (ReplayFast.packedGroup 6 0x34b2085c2f902c103ee010828d05120e8c844404d88d211ac07f866c807327cc8d9402b8056349c0cb804d1e0200e401092270016434c04381a7035a25cc00f89a704e203ea015c2d50516065c08583eb0072098c04a8e971dde08cc01586d10b76409410182b91e3e39cc16c867285ab0fdc77f428b87ea3bea0cbcd9702160fac1fa83f71df60a2c0cb42a785ce0bea0cbceff1dce3a441ca82c7005e4f9a085c10b2ad60474ab583f716b9042e039810b07820fdc01c815b05ca16cc0cb82a7076a13440db83ba854f0cd4144815b05ca18b40db92ab0d324b444b79507054e1be4127419784160f02085c3c106560adc1fa83f70072002c16a82d71b2e01cc0858197079a3c147878f1301ee16743e181611be50f361e08039065601cc08583eb2c0a0fdc00582e122fe05860398161043a09d43f481890879042e00588c302161be400f43c182b6053c1f583f5078216cc48f937d081e0f34586440f878216cc1f583f5029e247c35d8efa8783056c1fa83f709320f021e6c20905c10f064108062874f55ac98143959dfe08cc74842fb93561c0421f42eb824203fcaa242e39b2e0b1c73042b592ae098466542ad863e4eb2145ce910da23bfa126c0210b51080e16486cd27cd07e61448c6d2045062603980770311078604c81ce836336d41718062825f3a0c7ae8f8305d6383207ac021087103b62e3820309c21292074c8a712cd032e0de83c10b7d02e628c9377025d014e01e8fe707e6170405c81670152014c866913107f615ec9de80e880a7014c01e8021273e1704065877881d3424c0518082819707540fd834e80a7008405c85c1007a3f9c95280530af6168c06581ad05ca216496b40cb83ce238c0d392f705c902e62e0803d07ea3f9ca4680528107122c7c940538152020c01e92a50afa160c2e080b9019603a4029815f1ccd014e0d382ad02be10cc1458053203903a620795f8819744642da40b98b82020c952857f015200f405c848f002e00440fc80b48173020c952857d208e02a42e0899910e220840658bb917a22f14207926c8153020c054855880930adc0248bfe815300f4074803d01063f9c80783cd00424e7c0d98821093e06ac0d881910b321e6c05485570e5242940768767047a0c2c25880f504c23342041c021010600f405c80e983c217b205cc0e9010617040d9803d1fce403c0d8939f25fe1e6c07680a90aa60fcc05c92da81db0b9c172810305f60ad205cc5852a0e02e2074c0e901060f342be83e7011210ac854839481d310e4041900f0b8202a401e939f25fe154c0d881b31fce0fcc96d875f2a0e161407482e5074e1f92074d39f017321f411e40a3ab5216f2041c0b903060fcc01e83e7254a15fc2c180a3087202d442c87f5232e020ca838d090499028e0c180e901da028c126937718de246205cc03d298202dc05c9453270e03a407680850a3e1fd4333824c8917098477e40f5a18a03d4740448381ae15ba240c847107911be15b87ac888300841f983f7001616c49528441007a1bcca33902300de020c19a832b1d420d3a220c127112d10e601e8662885b3c043978efc88531ce40c185ca81cb07cc07243d987ee126a1e4cd8f04c2361a1d8c02104de12421cfc4f713290e2e0fd917086d71b6c2fd8574864b3e4c3988f94853f089c706422180de0fcc01642138e861d142b3418b8f22413a032c1770476205a030c29f00c22b7c10980f280c3088400d829f00ca1b0c3cc83250ba60184844836a80c3019455583250bae17542e9822105062aec00d829f149e084c0c58aed0d4e0184117838b15a204d493585df0ffe1fec312862110aa226c29a91bf08de4d321c5c05f065e2a92192c1ff04421e64032878505062aec555818b15da0a7c4a38ad1065e0e9214fc18b073e2bb2110c18b15da019411080650d862aac6348af10426062c57686a71436228c81d8021053e293a110c4ef15d5084e1c5821315be062c57680650042293c5558325158644b457a84f104410e2e109885b15bd084e21680648317084c555818b03fe10e482f406580ca0ec41ac8af280cb01941d8811c80cb0ec45788021149e07cc3c48af31212083c27d8aed00ca2ba4062861b02ea01bc568805f00ee01cc1c581350d56419c3a087b70a4620fc3d4887522ca1c1c28084070a3e2bba032caf307620084484828d09f607fc3cb80d90c6e05d4037807700e61cfc1ec87690e7a0f2403243d989f61e5c38189550b5e0fc432d8c7287632bcc1d8856515d10ec62148af30762017c22043b18036293c1d881f315e6419c3db906b15560f640ba8ad087b3006c1ec8a4e88530ec419d8af287b354841418aba87632b7c5798aab09f6084c57683b1073e03ca1d8c31306364d7435a8ad0873f13b457543938cf61b8214fc4f120950886578904b10d221bc445881b19ce071456f956b18d22aaa109cadf072613dc56f821315e60ec4aa785ef09c610a2109cadf085a0e7a0c5c20f15e601cc03b84f72212002c09e818b044222e42e8821306e60cbc50583f10e1a404c1de8a4d26420a7c37a418baba62b441078af315560c7c0c5420f83fe0cec55f891683172bcc0ff8aab0042293c039807700be13dc00581f3041e2bc463489bd15d20f64a2085d115a23fac55d80d90ea234a435f818b0bd1083e27b8aab22120a0c8d18abb0902))))) (q (q (q (ReplayFast.packedGroup 6 0xde48d9401380260cbc033807903020b6203cc0130746019c19d88cb024e047c092807911261ec4a87821f236501e6009812700420e8c0fb80670676056c0af811f024a002c0ed83bd01a601e40d983fb1a5e44bc02a882f0aba100203cc04b2365019e00983a3065e0cec0ad815f1196049c08f812503ee019c1de8079254246cc0ed827d12c2078a03cc3bd03b61ce47e1831500f2125c1a282fd028501e694e8215040e1fc403c82291a4101e694e87f1040e1a74114811280cf004c093832f1126110c09388932366056c465812500161abc02e8013065e16040bf83a30676047c10f8cf30b1a18040a287708027049c08f81250042002c1448293077a231431685810866019c1a7801300f20cdc8ce4433823e049414483bd024e05d444984330887347c8d94433824e047c0928289077a0084149862d19c60d3c03c919c8837102c144440d9f6e275c80a43dd95ca026454343818f2219621bdc48b003602dc38292290e36488c51c8791001611440db86b9067a0a2412184dc83db15fc0f640a988a602a2174c49d05d1088e3b0822286c3049c4304145828a2a4a056c0eb0159009e013860a86a7049c24941d580420752048c5fb0121022e35b84868097022c02542f180660bc21a6c5b3283d0a8e3248476852b076c151401383b60a52008c011002506b600d81ac830f19944b640ab830e02aa0f1c1e303cd0206ab78080867f1fe429841d583aa0f7219ec5af06a50cb6005833e83bb04ec0ee42f78016325a0ebc1d724a90ace269834c854707443df429583a21ed2140c1a503cd08ee1199203088507b62c68661145504c634e82a30d3101a63f282e480cb01a40328be516fe2ad40988b7b0036298c0cec4d923e207244028864826301945bf806924962ad2032c069156a129403240d5a2924902032c06516f601a455a802114c606748b5406580d22ad406a8b610a821d745a9813103da2de400d8a6301aa2d840348ab50a821d745a987ef0fda202c8968283162a030c0328b43003a20720f6c01b14c603545b08069156a15043ae8b53013205e40f68ab1018612a20f6c069156a03545b08541033b1d740ce40d58036298c0348ab5013203545b392410f72418c2488b79067a33940cecb5302630dfc896806281ab006c06a8283162a1e44844862b0036298c0348ab50132253c66685eb0ace44845bc819709aa2d0c4c384330d1e0d4c1cd841b0c3e22fa06aca6300d22ad404c8b5305120cf48c18b7880d303545bd813100d22d4c11d8b7f06f620441b08b6081ab0cb4034c02100d22dfc3c980d516c206745bd860f14c6413c0f9809d03da2de48a690872196452c3ac86190c2e218c432886910ae20e43dd844b0892203c69f859f004e10340e480c110f611fc284406985020e04031833505020dbc5a1838100c60e6c59b818101aa2d8429f86110efe06740fd83a50ebe3f1491c829500422dec531828d1fc244ac8a58cfd04e2017c433875b03ce01bc3fe812d09d601a417b428181aa2d8429f819d16f600845f48a6281ab03545bd819d826231b206ac021033a2dfc2aa921b279a1e4c31d81fb051a413c5bc80d502fe06041408379056616fa1bcc273049e1c5c2b34281a09e2de41468555034e0f3413782b32bf103564a781b90b020354462419d83f618340ce8b150502298c0f9848f06f22dbc29d95810bfe049c031437983020de2247c1f30c1a253c04a80af014e327c3be8b6701b226140f383799686060c1b7925b16f1067630691511686123c30e819d19fa0254291920886c32dbc29d8499093508ee9e68b5300420a4c11d894509162d0a11dd3cd00420a4c531823b16f22d4c3c684eb00de017c15983791fc22d82159c52516dd08ee01093cd0317062c14941ed8a722dba098c31303da2d8411d8b5302622dba11dc01b14c607b45b081f30f320a0c58a809d018647d43db87bb20d621a414b8b7f209e2de4293856d0eaa09ac11c823b244a2d0a14bc77f22b107b614b818103da0a241898b53225220643de801b14c607cc4a782b309d60b8409e8bb30e422d9c06a9067118a017cabb42b3a252206481d878d28790a5e0f682890c5a2d4c5a1836116de126c5bf8791095614945bc8765101a0c148ce41ed83da0a0c00d8a63066a0cbc5b7881d16f2149426041ed83f60a0c3cc8335065e2d0c0318b37052e0d9c58a8e6b056607b2260c28309562dfc3bf8b6f066a0cbc031940b103a0e045bc87090e7622cc81d935089571e442aa921906f22d4c1419091147e57e2254c2831629129629e8b6e89372dbc29d91d489330de41bd8b7e86f347543c8894f199a1d342aa8379156912462a787192445123e0108a6284031e4c9ad8201016d122e916801b0012261a1d4c01b0752261c004922c887f01bc1f98aa4887b2d8c2db854326ee018221cca8d15210c06043946684bf0c04131825f198910ce3b488b701f108f6260823c881f16ac2d38f9a869316cc1a443cd85261e4c90d912f037a266445e827e878f03ac05b43c1a02a12bc1e443b587920b3474b4395858e0b0c6cb42fbaad6018a147c0a7055207dc0d383c7051d0b6692e8fd121750b562f289e8857319242ba408d811a256a145c5b30cc206fa101c567213e145c37f41ad8c5a18aca014041815e0102089cb452826044a0cbc00b199a42420b0cf1704c6) (ReplayFast.packedGroup 6 0x2a2c0b08073184a0234235418d97ee05845f841238186082c17380c281cb082c061c3f10042017c2e9812301ca06348b6815b10422efc5358b810c3a030a0c6c15b176e0fe41f883f71b6a05043878c2481cb048c1fc83f107ee008402f85d302b603946da81410e1e30bc0b08a8a81cb2efc0b08a6a8187030c0724161818a186c072412380ee0fe41f883f70042174c0398123002e05845ff8bb901a60b14ae78061056213cc02881b082c3004c46041238016221c03080d31cce25cc5ff40d3963e2efc5358bb92a8647bc5db916d170101f603e807700160a7c97185c7228e393c2d188a9078e354c12e8f8e80fb013c14f40278026434a00ac11d16da009c5bb8525004229840f9956b00ca22bc2798867113a00545be937b225a0c4c1978b290c622cd200acb6d002a2acc0138b770a4a008453081f32ad6019445788690f762194442831d0e521c2433c952d088a1c445e0836f04ca2ca45a08b65066a0d4c236840a804f00845308015156607cc0fb801316da060c0138b7d0a761dfc0c581b50aa202545af829710ca20e403e8b512ad6019427988a51faa148405e840716821c84ab8407d8042298400a8ab303e6004c0fb802716fa060c0c5855116be0a5c437881b0389009e0c18553037100565b6802114c207ac0138b73032601942778015168214f4457886520c601f40918161165100560c9806516da0054594867f022a009c5b984ef004229840f58191063a14f445787d501a6219c4328b51063221344428b35097e0074239847516fa2ddc0c68840802b009c5b9819300ca1a9c5b684ef004229840f58191061a2df42a4877b0cf222bc4a6902b10ce2ddc2e98853002a0e6c59a87eb2ae246fc2af844d08320f3c0d38b648327009c5b98b6d09da55ac8868b50831b0634392851d23821d642af8407083246e45b2416196fa44b46e28b50804f008453081eb16da14f40138b7d02c22ca40c981a300ca0c74457867f0faa219c5a8889d0f2607fc00e83a5166a0c4c9dd41a3804229840f58b6d0a7a009c5be819302c22ca41078b6d0a7a2d441ba90d8832704f45b6802114c2002c279806520f6083c33e878f0d6651745b28b510ace0f3c062878d0c2a4de20b0c02716fa2db40c984f300ca0ce40b04193804e2df48968b51221a2db2013c1a3165209f4317886f1036009c189833521e22d42013c02114c2068c13e81eb0c5e2194831812316822ca45b69401166a009c23995a300ca4acc9e881ff074a1d84ab34027a8022cd4317886310ae41ac433884d16da14f40108a6103d652945bb818d002a07fcab586bf00ca4bfc05e826b0cf21aa411c82710eb247ec25d84bf20562c4c22282690326009c123401596da14f400a8b5084fb2db429e84f300ca083c1be8b5083471dfc5b6853d027a008453081eb0706068c032945d079e41ec5b280c526f247c43ac8865110a151a0d1cb6d0d0204541c1853d004229840f588af09e621941a3906304c6068a135c0bd25fe08e4138826b162501460098050833b150c0ce425996b20c9c618425382ee5742040d2df0102155a11bc5af00860ddc0e9422f8f9e477210fc0132aed01b6962806c83cf13ec037807703ce17bc27d83a700dd079e27d806f02ea338c03981e3001656d44958017110e47748d941e3a28e0f8a099c013026507760ee929083b7004c0aa8149006e008436b80b081170f2c04590de83a71bb41dd8872835313dc24640ff81fe004c09541a7a46e47320b0c78f0d2612ca052c237045e0bd2047c007002e04ac052823d011e024c043819523f2149429d8ac922aa2b3a052c007002e04ac5638195014a0c0411e41578cee1c0a093c1270026148c09395a902c2055c3c98431037a1f340d380530289069e90d912f1dee22f41294161824e56a429c852702c22daa0c5c01323ad0586010818a82af07ec0c180130371049e21885448247150c04c9596819722ac4d185eb0bca008400586490c96199416a8a43070e17ec45f86a3060e1f9415786fd0b460adc093812308aa07a406541278aae10c409387f0829700840ab814b0a590536005814c828b004c06d4143885a3c0a051c25b014657e2093c207160208a46c44125824a036c03c81f7047e05b43b9800b03a609e417382dd051e1d4c2ab412581b601e40fb8773004244b42aa8289052621ac0e981d5273e18b43c8814f244a1e9416e411f83ee08fc1ed802104f20d52089c6d100c901e603b81f7213206d403b816f066a27c40fb9565213246a400380050ee6008401e90410226002c1448293069e01e4a16824305aa101203cc24f00f24b44172411385120a4c1a7862d09161e4412783810e961eba069c4f124b243ac311400580160012068c01300420f343c886332bd6486c4cc81bd04b20d3a03cc7e50b1a0902033cb3f06bd004e08f81251196004c033890b077a106a033c8cb03ee047c092806703ce0ef4009841a80cf004c09281f700161a6c068840b074a1d8403382172039019e033812701a255ac34e801318da060c0d381a91196047c092919f1cce018c51891b3174e01e4309821f0d9a3e7c1308fb081a3019c09380d100f3060c0d381a900ce004c4658127023e04948d9821f0b1a52842378a3102c1019e00988cb024e047c09281f70042002c9e6828905260ef433a848b0f2210d43d8800f2436)) (q (ReplayFast.packedGroup 6 0x30c1048bd2818744b40108a9500aa027462580c9018634c41b78c090026246a061c02103f60a3406188590bea4e6c19686d702a20492061c02110b2032462580552a3a31243bd801500422a5429f8fe1046208a411a8335126237b47508ece8153004c34140a3802613d2050c4ad2b9d023e009814a80c300a4144405d8c960ae202ac055181e0174ab58c3080bb2d6402a8c0f00ba023c27586c300aa303c0108a8b18660284014819d18da0182050cc3300422a2c0f98c2f18ce120c6818868811f1b0c02a8c0f00422a2c0478c3301420a0c6178c67019206748a580610a460512050c055181e07fc1d5879900520e92047cb5900aa303c02ed12d04122ee202ac05d00aa09641cb8a2f01e6148c31e889109d6077c00981f7027a55e4a0e85f502d9017601083970526023c5f980551862008454581f104b24b4c40c87bd102a22741cb80a100ba0e5c05181df17660a22051c62b053a0702050c0551862008454581f104b24b4c40c903b0145023e02a8c3100422a2c0f8825925a6206481d8b59011e30bc05080a389d620b2050cc3100422a2c0f892d310321ef41cb805d0f2230c454581f125a6205444e8a052882077c615932b269a148c3378ccd0e8d023e61883af09be3094275944103bd01561cb8021011e2d6402a912910321ef427d8021151607c41cb805d984a01749208a2f00be025429180a100263142047c5650525017654590671849015618d817517e5013600989f0808333cc326402985061e6419a832f06760084069804107aa02dc42c92cf002627c410e8055009a192432e89610ed600a46da80630e6e1aec1818bb90fa229b2026c0210676034c02083d5016e004c4f88283065e216410e80550f3207fc080840502a6128402681970145015602992a7007a4e7c10d404d8dd222fc287404181a60a0c3cc8335065e0cec0ff831300420104026814b2046015408095070c9a10ec314946710ba054c36b40558042408c10e81e90ba6192432e8961134636d4031817100aa114c047946680ab00840f489611b6a018c00580550a2a1dac35d81730606300c5eb8bcf172a0b041e8872d128d015601090231a5e141c159817318062872026c04101a60a0c3cc8335065e0cec0ff800b00aa057c821805d0bca17ac324865d07a6268c02683fd08ba115c89983e50ab6273420f84e4809b17ac010800b07960fa427a87ab0bc6013202ec04105060cd40ff8021020244741e587aa80ab034c141879903fe015402e864d0806189c0a980c280bb034c3cc8335065e0cec0ff86490cba01741f98187250a36d435d83d680bb0a0c25c405581a60a0c02a83e9097101563cc81ff0202541c326871d0c4e217427b83e71956003c14c80548083034c1418799065e07fc009805d0bfe2dc488f81fd1ef6060c84c817f085201041f383ed11750106009800b124a0f2c020405d8026034c4f882830f320cd4197833b03fe00840058c9f0dae02bc0b580db00ba193418280cb01de08f202ec6490c5627ec1ff814d0152266402e40db8f320fb4080864d1956189c02a81ab0306572410240d385060084005815b029e01cc03b816701a61abc0a3886b0d06036c00f81a508a206b407d83f108d1034e01081ff06760cd4141815b029e01dc0b3822f01a603943cc80eb1156193431380c281d7117422b91330ab6144c210828081cb1a742af863d07ae039408d80a11ac6098469640e5905615f406140d3804208bc0a78335067607fc3cc8283001633343a48acd0187143c8d940ad8f2e055a03ec0eb0491005e00b803500fa0fdc010811d273e02dc0fd85f510b210243bc828d0cd60fe41968db7291204ec09e81e7058e451c08f86ba802f01f401083f720ae0fc4056801701a63e7c06140d380420fdc03e905711320fc405680170a220a34648834b0c72079a061cd0f085502b603e83f720ae002c03b8073003e024c8d9407d81860fc4010807d01a602b4072916d0fcd02b668685c30b5e4dbc8738f9f0042002c09d830f180a28940ad912300120cf403080ad0329039606185af0042002c1fc83f101a63e7c369866f00be174c0728105022a3bec1308f8e822b4f1c21c8123063e1e0c35486d51142222c62a81f30229048e0b08c28822b309c1568c28820b2d7c52f816116ad03960c68a7881a701f41f8802100be174c5ac8c2f15160584612916d234a0c0c9af8feb17e501f606185af07f20fc4005807d01a63e7c36981de81a7034c061869306c2157c31e83c723f1034e03e80c307f20fc4010800b07ee174c06786ef28ba296c07287f303da197c09980610abe18f4069828505a60c5c5fa40e582721a2c03080d3022a03941e48e9d217a15a2072c2c306223f0203ec0c307f2039406786ef202a01f458f82c31df503961fc83f71e6a030c2d783f101ca36ec25a84a31f163e0c1bb92ab0cbe157c377945d03ee0412072c2b707f20fdc79a80c305b6405403e8d8881870fe41f8802100be174c09180e500260184061901500fa2d7c52f81ef16b215148c095430e8218541288b568187048c061807707e200842e9819300e6048c00980610186048403b83f10042002c2e9808d08d6068c5449543151d068e091800b018601dc1f88121011a11ac1fb92af0ba613b427981a326b230d4a2e8c3a8347309ca2e8c2883270484005805f185e) (q (ReplayFast.packedGroup 6 0x5dc60f81f50116148c2a780f318461c4c85f80e481a700a42e9866f062601d4347800b05aa1a340fa86a501a6022a072cd9701ca249c78840f3a52e0f52072c26304ae336a069c523018f1e1436a90eb0ad90206040808a816f109430f40818a46227a03ac6ef0bca002c566805c80871bbc01cc5af07764b4402e85f08063008401c86ed0b5e0fcc01883ed00ea4aac24a89d5008611542aa854f03d256e2021c3f3006200e4010800b0dda16bc03a92ab07da12544ea80870cbe180c86a82d50b86010a03ac3ed07e600c401c8075046e115422e8495132101d62f2800b00ea163402e40758bca0fcc01883f90042002c01c86ed0b5e0b540df90d518f611540eb86990d1a155412590d301020882018c3ed004200e437685af006208dc43981d30b86115422e808900e900c600586ed0bca1924325805d0f42022c3768649060a192c3d080390042002c2f2805d2aba1c5c302842307f202dc01685a30d1a196c1cf893129ce031c27b8489225a1a9415b843109d619bc2e9852308a2034c2408ef91b2e283c07b803081a7034c86d90d9106e0f72069c837217d031e4da8121031d02de37686490c961e8400585e500ba1a3432d830507f2057c040c1651fe20e7a03ac00b008619c43514043a6de3e7c146829322da0e3c217403987da002c069803900ea02042af85590e861d1428684710d7215d4358862b0085020606980810dda4b441dd800b00ba08da040c3ed01a600e48b68289279a00a411b407587da00e48b695628073034c01c823701a616bc376808100ea00841f99057016e1d0c3a286b900161bb40d5848b001206cc324805d105e181416e804b0dd500e61f680e5018e41cc01c40e580420fb405b8038818f034c11b85e500161bb42a980c681a7034c0e985e501a6002c37680c681a7034c00586712445034e03a83f30dda16bc069879310e64dbc44c85c302b20e3c044875681a7008403a83ed07e61bb47cf8899052245b482c8158818f4b4402e408ba4361a3203ac6ed07f201d404580d3047a031c1ea40db872a3622063c0db056e092c06340db86260c8c100932281a7022c1f980bc811701d41fc83f319be3ce47808231097901d603a808b01970984748408b8dda002c04585af07f2439c1f980bd00860adc063cd890187098450e408b87e618ec324864b0bca15d42f9808b017b098476c408b8b4a057c1fc849f0786208c44180c70e52158a03ac3f907e61bb475d8f3902be37049c488290fbe01d4324864b1e020b346c4823d033e4e9203ac5af21ce4e9478082cd0fc501a665b8261195901661948068800b016400280d280b3016457f8021152a0674625400580b22bfc01080050116015405b80e480b3008402c8c4b0196030c079405980422a540f980db0a46004c3bf856d10c62194434880310ae22143dd8059183a030c2a880bd188a246c3848c0906de05ec8d69287235e4784203825d060649042368c3e80b3008454a81f301b6148c3bf856d10de206c00981f7072e0164624836109f657845e98075251901660108a9503e6036c291877f0ada21bc40d805881e7222460e40d381a63072077c01303c902f60658c4b0efe036c2918021152a002c04a8c9f0f3602f470e40db80422a540f980130016036c60e80c30716032c6048c4b06de03cc04a8c9f2ad6062c6248183188a49c4294886901de1eec5e980e1066a017ca4840f381b6307406180cb1896004c1c58c0906de008454a81f3283a3114938925b10c6200c12b91ae81b7008454a81f3002607dc3c680db00aa03ac62285270ada21bc40d8021152a45c4a938c0881b7004c0fb80cb01b631140c181b881b7312c0108a9503e649c4437881b0739034e010888880b355ec00a40058116008454a809903fe56146048021152a016461f80c501e631240bb838901b607ac00581cf1562203c096852b0f721eec622906310d21c640cd882d22de043c27584f102d600140698c4281e705dc1c4912d00422a540f5800b108a083c5fd8c43026a078202cc0592ad6312202cd5851812036c361878501e6311438c8b2b0832016428c8c431796214c23984f10d4103ce0108a952b4221948318ce48197155406540ef98961c2c0108a9503e64cc4abf918517f613ac1b940eb8306062a045d12d17a60dfc075805500422a5404c854f188a4d5c83188650f961eec0bc8523269e038404584eb00be312419d806e81d7148c8968bd306fe008454a809903d603ac0e480e30f7655ac434957d189103ae0108a95013207ac0d0934f1a6e1f2c27587850f763124070833b061103968968bd306fe008454a809b0a8234b206dc36306d230748968bd28197002c0fb80130756032c057818b061a05f434d917118122f4c1b3899900420a4c1e693cd0f2609dc10b8d1f009217243c08bfa8197004c0fe408b8f0a008454a81f3105a15b4ad084eb0a46051457f405998921e14433884300422a5400587190a9e45bc06584070832107c61f80c5287a118c23284eb09e20f3c30a8c43231604f4884808b0ec201642ba840100e6034e03b8484819731243c2886700422a54a1e845f03a2153c974871922de3124421881500422a5400584eb09e2310c5958c3f018a032c1e783e109b6119c242861500ee0e3c82f8c1d062644a2065c54f08be076490d84e6819314fc7f040c3802a) (ReplayFast.packedGroup 6 0x4260108a58820b0084540410180422a0a07ec021150903ee0108a5081ef008454b40f3804229fa072c02114e503360108a6a8173008452440b7804229f2058c0211541026e0108a528117008452540818042295203dc021153901d60108a9e80cf008454c4061804229c202bd3610bfa2cca02ac60f00a9010e11582b480831154692845c80770c4c00990ce806748b4004874e8057008452b4001800201ec80c80b0804f0e8c19a832f12c1006e015803b07aa006c00c823d004e021c41080330772010c220801f08a603340168b2c806700cc00d80270082006411e864b0c92067c02b8079003209847818a1d131a365a02bc0791f364e940794041847a0f54019801b07ee17d41178061006a021c00582710fd226140d59252806700cc01583d5047a00ec04384370036002c1ae85b5044200d41fc82a9049100ce1ea802b047a00cc01dc5c51f2d00ce137801b03f24b8a016c081028500ae01d802d04c200ac1068056805700ec0198079005a098413385a10c7637c401587e1197900ce019802d04c2174c01d862d036e0a0c31d823d04de37c48bf82ff0c22010202bc23d04de37c2020c2f300ae2d5201dc23d0ba60f540438040805b00ec0168dc107aa011e009810c805b019c66f803b005a011c03c4067807600b41fa807880770f547c78067005a007c2e9825500763aec03a806507be022c11e40758ba6095400f8f8f00f2541c00586c30d963e6c2d98075036e18fc346834d09ca0b8203ac079252e3e4c2d9801f0036002c95580e50172046464f821e80cf3e3c016801f00f2174c12a83eb231600ec75d82e104aa0fac8c5950707be1e5419c86fb0136022c4bc815b0056302c1ab956b00cd00ee2e983130da24be4032402d8ba6095403a8313046600b497c81131f1d00b603a803b06260ee405b83ef005902de03a80b7007501d675d807501ee03ea03ac3d5006616842e9863b1f1e01d4709856118d621fc41383c5095e03f203ac3d50772174c005810100ea042c13a81088203174c1dc840481fb023c6e040f79d76168405b8e1307aa18ec17f84310bea023c66f80f71b8103ee7b0803b1d7618ec0b3898319bd00ee7b085bb07aa00cc2d0801b0c7608cc11d89891b8210c401d939f047902deaa9823c808f168407d8f9b00be174c05b810f0c760f9c7b08047258e4a4c4408ebb0fbe0d24605933a81f7017c2e980b70c76259c4c687d900f21e8c96383e71ec103de02f85d3016e008c31d84e881e726346e040ed8e162332072c1270879037e4fc8a7281a70b8c16182cd0791034606980df2aa20d6406840df8ec6034c0688021067632a2069c39101a30f6427d95b52aa20cc2067cbef08c102d60108027847a009c1ea40818e660c9201fc03f01fd007e0408079003e02ae04783d48117021c055401f87b2002c01f8aa51012013c0ae81550026007c09f808b04ea09bc35e873f010a46ca00fc04f02aa05240ae8701149a0bac00f808d8f921b5c8d94081810201e404680b481871f3c9c940bd84c200aa046c3f700560234130856081770b9c03140b7a31e3e5a05ac081011a030c9d2408d84de08f2040c0790102023421f40ab99f20a2406f83a30acd020603c83f70102022c046c0610755022e0ee880881030fdc046808102ce022c7c6408d87ee13ac040808b195e02340e1809baaa20a2c976408d851213ac01583eb066a050416686ba81030fdc4048081086e0a22045c2f925210106144879900810206948802107ea0dcc1484079817a3ce203ac167191901768b291b72255012e27e8410806f1a740098155006e1b24ab5802102b6012ca5082892232079a025c0210026056c0aa81751fa200dc364812b01fa012cab581e70511012e85d804a80a33aec6748263010e3462021c03d016900e6324936e8033006401483d8803300640218039225a20ca00cc04300320084014803100a20174090807504320a4a03ac00b0d1e00a401885af0b8e439c05d868904de01bc57e807301190176021883300a3010c01cc00b0071010e01480310bce17bc37386db00420a340f38273040500660058029006216bc0b7807307ee00642f385ef0dce1b6c02880170086078c32988f306d6164c3938454808700c4014816f003217bc00b85e700ee0fc403983db0042002c65a81ff02da1cfc09b938100860a8c0f383aa8087145c1a84019806200a40b7807707e20fdc03983db0042002c2d780390086017403a864b0c92179485486710cb615d418290d50d4644b400c8887003e1bcc20989a918f6290c02a8b31015615c41e085591d4501d6010800b00723354067405d805200c40b7807300860084005803907b616bc02e936f019e09fc1c6405d805200c40b780730086002c01c83db0c920c1413f912d0511010e0058039005216bc2e390e71d42194c07692e300ba539c346822305b900a63778029004223245709254805300a40058042805301d419582db0052002c018863f010207dc456828901a2155419e807910d6166c2c4408180ea1a3c005863f05ae00a42d785e505aa022c04083a905ee0dec0798c7a81031bbc2f280750d1e0cac010800b05aa1a34360808b0a4600a418985af0102034c5438ae5180205dc0728559182602dc04d8c17018a42fc55840e5805200c418986ef00ea0b6c347800b05aa02040698ae51802)))) (q (q (ReplayFast.packedGroup 6 0x12e306804b00c207cc0c6806b225633f48a580cf10ca21a430c8839111601c404e80c90896231c33c872280e3020c58f406b8e523372030c18d0096033403084eb249602e40a2956b028e01ac0d580ee80d7066c0ea872080c31834a0a88691116063404181088097183492587291e020dbc0c68071017204640c0806b1f1e00440b98063002602240c584f7088e08942a881430216046c431806108ea012a035d56b00d5022629180eb027d01c6ab5860d1e0201c403185d90d3a3e6ca058b2280e318348a58f9700321cca029c5510306014c0de401b80e22b3c04480910a76006a048cacf0f1207cc895883b240e186c55c9183158902260388acf0c1a07cc564927124b621a43ba888b1546020e32082fa80e31e2404c91c3010601c45f181790a5638140c6936b2196043c5c3805f165a111cab58bb322da2e6c0318bdd079e0c7c16540718106470c04c8789083201c45d491c10c8e55cc291902722d6432c0a9877500be043c2234071a3860db4038916a8107470c04c8789179a031470e80718a7a2f5a035c06300d313cc08d40538a36028c22d405180a22f340ba8bc680a3186c029888f00a24da45f140538f1207cc81d8a310ad90146062861b0f1207cc405888f26d2546c322899d17521824303838902f61c4c8d7902f10ee097432b85b902fe03540e785790d8e131417786ac809f0cec0c6401f803e01a2025c84f10ae09b2020d32f008a01aa017c30b160212d4afc402d805a00442068261054d00b600f8a2d00221c0405d401f803e032c1da8051019600b402f80bd240a0cfc00f805f017a0ee4008818d06e6176a016c05f0022059400fc01302b10046008816707f220240cf827502ce0ec4027807702a2058c0a68127236500460b3801101963aea008c3f500f20044218815d01b500462c783d4800f06343c98197003e05a407c9431084e1d5c0088007011202a200fc18d032e4f340fd800f212244bc38a801f005a03d4057801300822b4c0a0402d823a422c0fe82db2441007e90d912f032e1e4c0fd87cd012206ea000c3f50002011c24f400187ea00042c88cde800302d400083e707ea00641dc801f005a0d24605802f29a21f743d9901f04c23b9a017c02f1f2d00b60168dc11f2e3d8403882cd031d00b60168d971dce2474748402d84c23e5c66f8f611d760b0c0c7400180023e6c1308f028003011c0298453010600046e082611b2d00061dc801f00a6113c2188453007a12dc20782d112ce1f5c3ed883110f206941f980011ee63e5c016804a805f063c7b04001896e001401782d112ce1f743e2800110be1f5c41882570e5e03a4303864f01e206442f08137082a392a078d00501e215320d2c2e91f0e098477c404b800a31c42b98687116a1e0c36285770ca23a1490794930c36012a0bfc17f037106560028c4113de03da0bfc11513de2f3202ac0550009024e19a818c801f05bc007401da6f60632007c019033e1d140bf854f034a11340498743023e2b342028365001e18dc32d801d0329003e217800f0875024e0d2817f08a2153c3a18745023e067c8d98093262e33cc4948bb30cb61dc429981d6834b05fc228854f034a46ca0bfc74502fe413c2e083d482ff05bc08f8acd26c6411c0cd85588037006c0bf40df8036037a002c01b0009005e00d8016802b006c00a41e180362f020ccc01b0331035e00d80d683bf006c46441dd803619520ebc01b2605074e00d8aca839b006c5cb4105803604120e2c01b1749070e00d8ad88383006c5e440e58036039204dc01b013506fe00d8bd880f7006c03d4075803601d20dcc01b17cd06de00d8b08836b006c58341b380362efa0d8c01b181906b600d8bde834f49743c9832f0ded069624a931682cb0f0405e40598e9601620abc1650429052e36f923a817b02f475282611d1d02f603480bd1d7504a6a9993eb0eb604a206ac0d526cd047608f9431023a055c198411daad6047c4cd87170e2a052c08e415782ae06da08fd56b023e1e3c0d2858b06c906963458691037e0cc208fc331023e541a076c37101d903263bf80c882d702bc0b541a3802609e20d0c0130f8100ce01994a0833f006c1d540b3802602ca0cdc013135d065e3c9904e832b07342b34193802621aa074c2d101d1063e11a8812831b006c08e41898732203a0bfcbd7000a2b1c8e1811a82eb14a45f441539c0a072470e40a18032028400d83d50756047401a87cf01860e84ab5823d1f3e0904138815281430fe402883f700f22ffc00d8017086202841df8227075605d470a826f096105d600d8bff07ee01e4050801708620efc0288227075605d43678173017505d6706826f042901461fc801b002e01445c28d19272600d40b5417380360cc20b8cc65054a002a0b7c01b061904e615d8d76806704e4566400b8016331a010c02100650006010800081bf008406f40ad801602b20b6c02103cd05ae005828e82cb00841804161801606220acc021054102ce01080b282af002c1c9415380162612004c0210011053e0108a46829b002c357414b80160d0a0a3c0211a39050e0108a7a8283002c20e413f8042225209bc02103d104d6010852c82670084811412b80161cfa093c02113490496005880082470084967411f801619ea08dc02114d904660108a68822b008453b41138042299a085c02114dd) (ReplayFast.packedGroup 6 0x96c10380410fe1001e002801b225a001c001401ba6f60012003d43102be069c6da4005804213ac27d80d70066001c0db8075000a06c404c836d04a5001e00884f709f600cc06b84eb003600ac058806701fa03dc42886a706da05dc43395d127a6440c429889d012e027c001810f022248fc223812d016e133c65e800700b500ae2758dab013206240e480c500920144181802b171101260ca8c0700570db4ae8401b804213ac0158b0b003607cc0288ab706422be2019c02109d600cc306804900a62b5c07d915103e60c0c8ae805115ed014e306853b00a607cc8c380cf0cf22822029c53b01160204385836f0cf20842024c60d070a07bc8e183b7050e03cc33c810080670014019862f10ca22140ce807b01da0412019c1c3036a026c385836f0889006e00d802a804b082400140218042009400883350341009601080332366067c138827300264c8c0238024804301540298003033e002400781fb0066008411e827104e6021c12780490c02052a02ac23d2a3a067c004800f006609c41398087049e4b44012405387460082019c18d033e4f340fd823d07aa02ac138827300120904012816f0065014601891f2809b00c412f8c7900821162025c2df1cce000a023c009123500c60ee91b3031a002499f823c805f0b740698002804b00741d183a1009201640014021a79a003c66b8020801f023c009810d03b601ba004c00f008e009400483350766009e4108002804b00940c08009003a4d6c3af811706b500960cf85c1001e009497f95732306090c0d4872a804b003c00885c1004a00242188133000208f407390930f3a156c4464025801e00c400e8821066a000a007c00f030207440ec8135010a4e4c84c400f801e00949ad875f03460d6a012c00f00de01f40ff880706b5003e01780c3026e0cd40ff832f011e000c0078db50cd233e4013400f866a0094007403b84e2067a017c335004a002400180130d3a2082012c33b0f2e4d6c037807d02da067a010c69d003b2ffc173800280372af46d581b6801f1a74004c71b0f261d24004800f26f50026004922c801f1c6c848819f0f261d2400c800f252e04cc061846d0875001e354831f0bb2286a001c18d033e0bec00180e5000e06cc04e801503e61e1400d81d3033a15040dc856d1c3a3f849bd886710ca072c189832f0ffa418c0e693ef0d5202940e28685018d006e3c286c301ca07cc009801b10ce21a43fe889d0f760384071805f0396111c0e6804d0d520c7c05281990db1006e3c281f30ada20b429184eb0289001e00180e503e6001c0e0801b2ad6018c3c284f7003a21a43dd90672482017c02680de803b000c07281f30ada148c0a281d3033a56840dc827b0359006e001956b037e03940318199105a218c43488570f76490404a80df0026066c0fe891b030600140dc81c50a5e06b2003c2fb000603943618bb322da460c0df8199079e06b4353882d10ce214c26484750009000e00d811d00c60084003802509d600ec1238021004a13ac001801b000e00ec0c480c1023a018c00e860f0c124ae4017403b823a018c01d801d83e6176400e403b81322a8a017c02507aa000403c4025800e008400d811d00c6000c3078609004a00bc123818900be03041eb815700764ae403c403b83e617640378313025100be04a83d6804b001c010801b023a018c27983330036047435d80251766067a012c01b023a018c2798021178a0d042ec806a800f00840f9801b023a018c001860f03ee067c0128007177a00bc27584f720962eec02a886708ea4bf435388530a6a2e7c2668b93244a48b409682ab04e221b2017c0030c1e009400d8007177a008408e81450326148c09e813b225601545dd8baf00fe2e4a012c01b0aaa062c0be801303fa029c0b4866f004207cc08e8063028a002c27584f700761fdc79785d91649008600d80030c1e033401280b902d215540108013028a07f4000811b006606140174025803604740318069023a018c3c48beb10ce22740c6937b065e042418981130bb24eaa00ec1290626007200dc04b022a000ca23801b03e61e245eb8025225621a490387bb170e07dc0098061179a01749208265080e0254029911f00a101865d9916d23062f741e78be309da11d426540258096045400194470036148c03840038006148c030802500e3062c0c18a3080d7047469040618006148c0c690912b0a1c5c1ea936104790096025811500362772001c025225621a44458cfd0c3618543ac875b03e61e24903800300960184035811d00c6190458f8025225621a4445804b000607cc3c4920719fa1d6c3ac86150c360184035811d00c619045908f93033e11b422883d480d71e245c38bcd1786460c5d9916d01b22f8c5ee83cf1fde550420381c72b0d01860128cfd0c3618540f987892256481c001804b09d60184031811d170e2f345e1801b01b23fbc7c9845101dd0186012912b10d2222c36186411a4100960258115023a018c034804b0049000e0258003022a047403180690096000c012c115023a018ca5b85d90211001e00393dc80071e248958cfd229602747f0886310ca1d6430d86190c2e387442b8839039202fc06080250892112c2cf80030a12105c030883480070eb40358417000620c43d3881f0fa611f41e2406b88fe207c1e2847b08f2438a030c7df2675)) (q (ReplayFast.packedGroup 5 0x2cec6da946f0b820132001c09300050026008818d00160022007c001066a000c00e801b0b5a4ae40188045002d002e0078001066a302c0014009831a0cd4012818d00020cd40018009005200640058fca8013063419a80090006067c133911d0062008a004c18d0006067c1338001000e00241e5800501de009c4ec804d1675009e01d91b2804700040038c791676006c020801680430aec65f401f800239cc1668d82802f000400b82cd05d9005e0008016803700040038cbd059a0aec643400b8032000430982630015006616780018032001c00f800100de007c00c803d003603fc0c683a1000e007c00c8001007a006c19790992352049408180870cd1007e01086610036007a010c01b003200fc00d80031976576c13180dc803f006473a811f244100660038019003600140c6806f2ad607fc19781df140d006e04980108033067c003818d000a01bc1d083a3066a0cbc0c382730c6a18dc8d9808f13fd0046003802280170afc7394007803e0044010818d000e17d406181450aaa0eca003c007003e002c010801900e601dc054801b045a348c0b090ba8037002c001801f02b6008400c8d971e020af400d401982b60044330804f033e06341b980192546041c34e4021803e056c0058026803f002c001805f003e0b0c164839502aa075c0ed90b9006e190c699401b84c6344a005c01b02aa04840a4808d0015006e04980a1000e017c008802d003e006c1f5807305360f6c2d982b7031a07fc89680d10d7e130c098936505c204ba00dc01100be007c0508007004201dc03981d7033e0f6c14d82b703fe44b435f823f0256078400d80650056481403687c680573d243688f508043001c15b84311b1201e200dc16d2b7e09140564007800e063200cc271052a1fa200bc01b1b2d001e104803100060cd40ff8021000e0e943b0901d00860cd40ff83a50ebe55ac00b801903be115c02581710f3d008601880070012010a00ec01d059a129a00ec1391b2d006e15e8de0800f001c02f801f001b063419a8024800f06340088313001a0f1c126802106e6048c003400d833e00d4189801102d6178400e8011001a0cfc12b801a803b0c4c00c800f0039008e002806e8043004c023401b89fe08cc1138ddc801305cc1ec802907e616c41fb8039031a0e841d18335065e061c58b8002800f0074a85802e800b0634002800907a9001600284f70062004427d912d0006001c00c801b033e057c19782672546152c59d8021042606bc12d830b040e1fc40118040804300148968003000e006400d815f065e4a8c59d84fb09ee152c0cf82670f2600c400890910e2a488417883d500ae) (q (ReplayFast.packedGroup 1 0x60598013000200640a78fca800b00140148821000500160028003002a063400780210c1e007a002c003000e001484c80090002067c0c682670742) (ReplayFast.packedGroup 0 0x8800d0006001c014800900020012003c005223a000c0048005224e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33723 : (runProg 6 (evenMask 217) (s33723,get4 s33723 0) p33723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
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
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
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
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h40 h48 h76 h82 h84 h86 h88 h94 h100 h104 h106 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s33723 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3579,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z792 79),Z4590,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1868 100),Z5661,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2744 113),Z7357,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3800,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1216 88),Z4846,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2108,Z6722,Z2108,Z2108⟩,⟨Z2984,(R (R Z7612 u40 40) u104 104),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z441 65),Z4142,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1376,(R Z5176 u106 106),Z1376,Z1376⟩,⟨Z2305,Z6934,Z2305,Z2305⟩,⟨Z3121,(R (R (R (R Z7716 u40 40) u94 94) u104 104) u118 118),Z3121,Z3121⟩⟩,⟨⟨(R u79 Z647 79),Z4374,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u22 Z1518 22),Z5422,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2528 113),Z7104,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),(R Z7817 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z966 u84 84),Z4648,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1906,(R Z5737 u106 106),Z1906,Z1906⟩,⟨(R u63 Z2821 63),(R Z7395 u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u22 Z267 22),Z3862,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1264,Z4903,Z1264,Z1264⟩,⟨Z2144,Z6781,Z2144,Z2144⟩,⟨(R Z3016 u106 106),Z7647,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u76 Z488 76),Z4186,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1405,(R Z5227 u84 84),Z1405,Z1405⟩,⟨Z2347,(R Z6982 u94 94),Z2347,Z2347⟩,⟨(R u127 Z3164 127),Z7733,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z695,Z4422,Z695,Z695⟩,⟨(R u88 Z1649 88),(R Z5525 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z7126 u94 94) u118 118),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3319,Z7836,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3682,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1063,Z4726,Z1063,Z1063⟩,⟨Z1942,(R Z5822 u106 106),Z1942,Z1942⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7442 u94 94) u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z305 15),(R Z3982 u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1298,Z5104,Z1298,Z1298⟩,⟨Z2189,(R Z6835 u94 94),Z2189,Z2189⟩,⟨Z3068,Z7674,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4226 u84 84) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1452,(R Z5255 u84 84),Z1452,Z1452⟩,⟨(R u48 Z2363 48),Z7000,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3203,Z7756,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z726 15),Z4468,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1734 u36 36),Z5557,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2621 113),(R (R (R Z7156 u40 40) u104 104) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3412⟩⟩,⟨⟨⟨Z147,Z3756,Z147,Z147⟩,⟨(R u22 (R u18 Z1094 18) 22),(R Z4781 u84 84),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z6306 u94 94),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u113 Z2947 113),(R Z7567 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4028,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1337 u94 94),(R Z5141 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2236,Z6870,Z2236,Z2236⟩,⟨Z3105,(R (R Z7695 u94 94) u118 118),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z608 76),Z4326,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u22 Z1502 22),(R Z5283 u84 84),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7029 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),(R (R (R Z7780 u40 40) u104 104) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4510,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1800 100),Z5579,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2673 u36 36),(R Z7321 u94 94),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 (R u18 Z875 18) 22),Z4600,(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨Z1873,(R Z5690 u106 106),Z1873,Z1873⟩,⟨(R u22 Z2766 22),(R Z7368 u118 118),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u65 Z227 65),Z3827,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4868,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2130 u106 106),Z6738,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2991,Z7619,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z450 65),Z4154,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1388,Z5191,Z1388,Z1388⟩,⟨(R Z2318 u47 47),(R (R Z6939 u40 40) u104 104),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3127 63),(R Z7720 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4388,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5453,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),Z7108,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7822 u40 40) u104 104),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u18 Z973 18),(R Z4664 u106 106),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1919,Z5794,Z1919,Z1919⟩,⟨(R u127 Z2837 127),Z7422,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z284,Z3868,Z284,Z284⟩,⟨Z1273,(R Z5062 u84 84),Z1273,Z1273⟩,⟨Z2148,(R Z6816 u118 118),Z2148,Z2148⟩,⟨(R u63 Z3025 63),Z7656,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4198 u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1421,(R Z5232 u84 84),Z1421,Z1421⟩,⟨(R u48 Z2351 48),(R Z6986 u94 94),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3177,(R (R Z7741 u40 40) u104 104),Z3177,Z3177⟩⟩,⟨⟨Z704,Z4436,Z704,Z704⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5531,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),Z7132,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,(R Z7842 u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3688,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1070 u86 86),Z4754,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1948 u40 40),(R Z5850 u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u88 Z2892 88),(R Z7459 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z328 79),Z3996,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u18 Z1303 18),Z5110,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R Z2210 u47 47),(R (R Z6841 u40 40) u104 104),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3080,(R Z7680 u118 118),Z3080,Z3080⟩⟩,⟨⟨(R u76 Z593 76),(R Z4236 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1470,(R Z5260 u84 84),Z1470,Z1470⟩,⟨Z2367,(R (R Z7009 u40 40) u104 104),Z2367,Z2367⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7761 u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z732 15),Z4480,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1750 100),Z5563,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2632 113),Z7160,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3452⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3761,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1150 u24 24),Z4814,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2024 u104 104),(R (R (R Z6508 u40 40) u94 94) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2956 113),(R Z7578 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u88 Z382 88),Z4042,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1341,Z5157,Z1341,Z1341⟩,⟨Z2241,Z6878,Z2241,Z2241⟩,⟨Z3109,(R Z7699 u94 94),Z3109,Z3109⟩⟩,⟨⟨(R u76 Z612 76),(R Z4342 u106 106),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1506,(R (R Z5292 u84 84) u106 106),Z1506,Z1506⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),Z7055,(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨(R u127 Z3253 127),Z7793,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z758,Z4522,Z758,Z758⟩,⟨(R u100 Z1847 100),Z5586,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2684,Z7339,Z2684,Z2684⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z937,Z4616,Z937,Z937⟩,⟨Z1892,Z5720,Z1892,Z1892⟩,⟨(R u22 Z2773 22),(R (R Z7380 u40 40) u104 104),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u65 Z238 65),Z3832,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4874,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2135,Z6764,Z2135,Z2135⟩,⟨Z3002,(R (R (R Z7636 u40 40) u94 94) u104 104),Z3002,Z3002⟩⟩,⟨⟨Z466,(R Z4162 u106 106),Z466,Z466⟩,⟨Z1393,(R (R Z5215 u84 84) u106 106),Z1393,Z1393⟩,⟨Z2329,(R Z6944 u118 118),Z2329,Z2329⟩,⟨(R u63 Z3138 63),(R (R Z7725 u94 94) u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z671,Z4404,Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5510,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2536 113),Z7117,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3292 127),(R (R Z7826 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u18 Z984 18),Z4684,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1924,(R Z5800 u106 106),Z1924,Z1924⟩,⟨(R u127 Z2847 127),Z7431,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3876,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1285,(R Z5068 u84 84),Z1285,Z1285⟩,⟨Z2152,(R (R Z6822 u40 40) u104 104),Z2152,Z2152⟩,⟨(R u127 Z3049 127),(R Z7665 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4206 u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1427,(R Z5238 u84 84),Z1427,Z1427⟩,⟨Z2355,(R (R Z6990 u94 94) u118 118),Z2355,Z2355⟩,⟨Z3195,Z7747,Z3195,Z3195⟩⟩,⟨⟨Z712,Z4448,Z712,Z712⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5537,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2570 113),Z7136,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3352,(R Z7849 u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1075,(R Z4761 u106 106),Z1075,Z1075⟩,⟨Z1959,(R Z6022 u118 118),Z1959,Z1959⟩,⟨(R u49 Z2917 49),(R (R Z7471 u40 40) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4004,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u18 Z1308 18),Z5118,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R Z2215 u47 47),Z6847,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3091,Z7686,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z600 76),(R Z4248 u84 84),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1492,(R Z5265 u84 84),Z1492,Z1492⟩,⟨Z2383,Z7015,Z2383,Z2383⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7766 u118 118),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4488 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1782,(R Z5567 u106 106),Z1782,Z1782⟩,⟨(R u113 Z2636 113),Z7166,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3765,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u88 Z1158 88),Z4821,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2029,(R (R (R Z6645 u40 40) u104 104) u118 118),Z2029,Z2029⟩,⟨Z2966,(R Z7585 u94 94),Z2966,Z2966⟩⟩,⟨⟨Z406,(R Z4122 u84 84),Z406,Z406⟩,⟨Z1363,Z5162,Z1363,Z1363⟩,⟨(R u48 Z2248 48),(R (R Z6894 u40 40) u104 104),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3113,(R Z7704 u94 94),Z3113,Z3113⟩⟩,⟨⟨(R u76 Z616 76),Z4358,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1510,(R (R Z5297 u84 84) u106 106),Z1510,Z1510⟩,⟨(R u49 Z2509 49),Z7067,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3259 127),(R (R Z7799 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4532,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1854 100),Z5617,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2695 u84 84),(R (R (R Z7346 u40 40) u94 94) u104 104),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3618,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z961,Z4632,Z961,Z961⟩,⟨Z1899,(R Z5732 u106 106),Z1899,Z1899⟩,⟨(R u63 Z2811 63),Z7387,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u22 Z261 22),Z3855,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1259 u17 17),Z4893,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2140,Z6774,Z2140,Z2140⟩,⟨(R Z3012 u106 106),(R Z7642 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z481 u12 12),Z4172,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1398,(R Z5222 u84 84),Z1398,Z1398⟩,⟨Z2342,(R (R Z6975 u40 40) u104 104),Z2342,Z2342⟩,⟨(R u127 Z3153 127),(R Z7729 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z691,Z4416,Z691,Z691⟩,⟨(R Z1628 u24 24),Z5519,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2541,(R Z7122 u94 94),Z2541,Z2541⟩,⟨(R u127 Z3299 127),(R (R Z7831 u40 40) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z4700,Z1023,Z1023⟩,⟨Z1932,Z5810,Z1932,Z1932⟩,⟨Z2855,(R (R (R Z7437 u40 40) u94 94) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R Z298 u86 86),Z3881,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u18 Z1290 18),Z5088,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2156,Z6828,Z2156,Z2156⟩,⟨(R u127 Z3057 127),(R (R Z7670 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4218 u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1436 76),(R Z5246 u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u48 Z2359 48),(R (R Z6994 u40 40) u104 104),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3199,(R (R (R Z7752 u40 40) u104 104) u118 118),Z3199,Z3199⟩⟩,⟨⟨(R Z720 u94 94),Z4460,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1712,(R Z5552 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2596 49),(R (R Z7152 u40 40) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1084 22),(R Z4770 u84 84),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6094 u118 118),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u49 Z2932 49),(R Z7481 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4018,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1324,Z5135,Z1324,Z1324⟩,⟨Z2224,(R (R Z6864 u40 40) u104 104),Z2224,Z2224⟩,⟨Z3096,(R (R (R Z7690 u40 40) u94 94) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u76 Z604 76),Z4316,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R Z1496 u94 94),(R (R Z5278 u84 84) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R (R Z7020 u40 40) u104 104) u118 118),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 Z3238 63),(R Z7774 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4502,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1796 100),Z5574,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2665,Z7295,Z2665,Z2665⟩,Z3489⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3774,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u88 Z1165 88),Z4829,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2089,Z6713,Z2089,Z2089⟩,⟨Z2977,Z7596,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z426 1),Z4134,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1369,Z5171,Z1369,Z1369⟩,⟨(R u76 Z2278 76),Z6923,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3117,(R (R (R Z7712 u40 40) u94 94) u104 104),Z3117,Z3117⟩⟩,⟨⟨(R u15 Z622 15),Z4366,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u22 Z1514 22),(R Z5305 u84 84),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z7098,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3264,(R Z7806 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z786 79),Z4544,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1864 100),Z5623,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2719 49),(R (R Z7351 u94 94) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3589,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4592,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u100 Z1869 100) u104 104),Z5662,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u113 Z2745 113),(R Z7360 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3813,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1217 88),Z4847,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2121,(R (R Z6724 u40 40) u104 104),Z2121,Z2121⟩,⟨Z2988,(R (R Z7613 u40 40) u104 104),Z2988,Z2988⟩⟩,⟨⟨(R u65 Z446 65),Z4144,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,(R Z5177 u106 106),Z1381,Z1381⟩,⟨Z2312,(R Z6935 u94 94),Z2312,Z2312⟩,⟨Z3122,(R (R (R Z7717 u40 40) u94 94) u104 104),Z3122,Z3122⟩⟩,⟨⟨(R u79 Z648 79),Z4376,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1519,(R Z5424 u106 106),Z1519,Z1519⟩,⟨(R u113 Z2529 113),(R Z7105 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),(R (R Z7818 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),(R Z4652 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1907,Z5745,Z1907,Z1907⟩,⟨(R u63 Z2823 63),(R Z7412 u94 94),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z275,Z3863,Z275,Z275⟩,⟨Z1265,(R Z5059 u84 84),Z1265,Z1265⟩,⟨Z2145,(R Z6782 u94 94),Z2145,Z2145⟩,⟨(R Z3017 u106 106),Z7648,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z491,Z4188,Z491,Z491⟩,⟨Z1407,(R (R Z5228 u84 84) u106 106),Z1407,Z1407⟩,⟨Z2348,(R Z6983 u94 94),Z2348,Z2348⟩,⟨(R u127 Z3165 127),(R (R Z7734 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z696,Z4424,Z696,Z696⟩,⟨(R u88 Z1650 88),Z5526,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2546 49),(R Z7127 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,(R Z7838 u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3683,Z88,Z88⟩,⟨Z1064,Z4728,Z1064,Z1064⟩,⟨Z1943,(R Z5840 u106 106),Z1943,Z1943⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7443 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3984 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u18 Z1299 18),Z5106,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2191,(R Z6836 u94 94),Z2191,Z2191⟩,⟨Z3071,(R Z7676 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4228 u84 84) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1454,(R Z5256 u84 84),Z1454,Z1454⟩,⟨(R u48 Z2364 48),Z7001,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3209,(R Z7757 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z727 15),Z4470,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1735 u36 36),Z5558,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2622 113),(R (R Z7157 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3417⟩⟩,⟨⟨⟨Z153,Z3758,Z153,Z153⟩,⟨(R u22 (R u18 Z1095 18) 22),(R Z4782 u84 84),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R (R Z1999 u40 40) u47 47),Z6310,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u113 Z2952 113),(R (R Z7571 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4032,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1338 u82 82),Z5143,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2237,(R Z6872 u118 118),Z2237,Z2237⟩,⟨Z3106,(R Z7696 u94 94),Z3106,Z3106⟩⟩,⟨⟨(R u76 Z609 76),Z4328,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1503,(R Z5284 u84 84),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7032 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),(R (R Z7781 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4512,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1801 100),Z5580,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2678,(R Z7330 u118 118),Z2678,Z2678⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 (R Z888 u17 17) 18),Z4604,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1875,(R Z5692 u106 106),Z1875,Z1875⟩,⟨Z2767,(R (R Z7370 u40 40) u104 104),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4869 u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R Z2131 u106 106),(R (R Z6741 u40 40) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2992,Z7622,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z452 65),Z4156,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1389,Z5192,Z1389,Z1389⟩,⟨(R Z2319 u47 47),Z6941,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3128 63),(R Z7722 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4392,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5457 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),(R (R Z7111 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),(R (R Z7823 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3642,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z974 18),(R Z4668 u106 106),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1920,(R Z5796 u106 106),Z1920,Z1920⟩,⟨(R u127 Z2840 127),(R Z7423 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z286,Z3873,Z286,Z286⟩,⟨Z1274,(R Z5064 u84 84),Z1274,Z1274⟩,⟨Z2149,Z6817,Z2149,Z2149⟩,⟨(R u63 Z3037 63),Z7657,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4200 u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u76 Z1423 76),(R Z5233 u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u48 Z2352 48),(R Z6987 u94 94),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3186,Z7742,Z3186,Z3186⟩⟩,⟨⟨Z706,Z4438,Z706,Z706⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5533,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7133,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3335,Z7845,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3697,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1071 u86 86),Z4756,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z1950 u40 40),(R Z5851 u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u88 Z2903 88),(R (R Z7461 u40 40) u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z331 79),Z3998,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1304,Z5112,Z1304,Z1304⟩,⟨(R Z2211 u47 47),Z6842,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3085,Z7682,Z3085,Z3085⟩⟩,⟨⟨(R u76 Z594 76),(R Z4242 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1471,(R (R Z5261 u84 84) u106 106),Z1471,Z1471⟩,⟨Z2368,Z7010,Z2368,Z2368⟩,⟨(R Z3226 u94 94),Z7762,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z735 15),Z4482,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1751 100),Z5564,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2633 113),(R Z7161 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3455⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3762,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1153 u24 24),Z4817,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2025 u104 104),(R Z6520 u94 94),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2958 113),(R (R (R Z7581 u40 40) u94 94) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4044,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1343,(R Z5158 u106 106),Z1343,Z1343⟩,⟨Z2242,(R Z6879 u118 118),Z2242,Z2242⟩,⟨Z3110,(R Z7701 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u76 Z613 76),(R Z4344 u106 106),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1507,(R (R Z5293 u84 84) u106 106),Z1507,Z1507⟩,⟨(R u48 (R Z2477 u47 47) 48),Z7058,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3254 127),(R Z7794 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4524,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1848 100),Z5599,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2685 100),Z7340,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z940 u17 17),Z4620,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1894,Z5723,Z1894,Z1894⟩,⟨Z2774,(R (R (R Z7381 u40 40) u104 104) u118 118),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z239 65),Z3847,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z4884 u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2137,Z6767,Z2137,Z2137⟩,⟨Z3004,(R Z7638 u94 94),Z3004,Z3004⟩⟩,⟨⟨Z469,(R Z4164 u106 106),Z469,Z469⟩,⟨Z1394,(R Z5219 u84 84),Z1394,Z1394⟩,⟨Z2330,(R Z6960 u94 94),Z2330,Z2330⟩,⟨(R u63 Z3140 63),(R Z7726 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z688,Z4410,Z688,Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5512,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),(R Z7118 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3294 127),(R (R (R Z7828 u40 40) u104 104) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3668,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z985 18),Z4688,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1929,(R Z5801 u106 106),Z1929,Z1929⟩,⟨(R u127 Z2849 127),(R Z7432 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z295,Z3878,Z295,Z295⟩,⟨Z1286,(R Z5070 u84 84),Z1286,Z1286⟩,⟨Z2153,Z6825,Z2153,Z2153⟩,⟨(R u127 Z3050 127),(R (R Z7667 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4208 u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u76 Z1430 76),(R (R Z5240 u84 84) u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2356,(R Z6991 u94 94),Z2356,Z2356⟩,⟨Z3196,(R (R Z7748 u40 40) u104 104),Z3196,Z3196⟩⟩,⟨⟨Z715,Z4450,Z715,Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5540,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2575 113),Z7141,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3357,Z7850,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 (R u18 Z1081 18) 22),Z4765,(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z1968,Z6038,Z1968,Z1968⟩,⟨(R u49 Z2920 49),(R (R (R Z7472 u40 40) u104 104) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4006,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1311,(R Z5120 u106 106),Z1311,Z1311⟩,⟨Z2218,(R Z6854 u118 118),Z2218,Z2218⟩,⟨Z3092,(R Z7687 u118 118),Z3092,Z3092⟩⟩,⟨⟨(R u76 Z601 76),(R Z4250 u84 84),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1493,(R Z5266 u84 84),Z1493,Z1493⟩,⟨Z2384,(R (R Z7017 u40 40) u104 104),Z2384,Z2384⟩,⟨(R u63 Z3232 63),Z7767,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4492,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1783,(R Z5569 u106 106),Z1783,Z1783⟩,⟨Z2647,Z7169,Z2647,Z2647⟩,Z3464⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3767,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u88 Z1159 88),Z4823,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2083,(R (R (R Z6646 u40 40) u104 104) u118 118),Z2083,Z2083⟩,⟨Z2968,(R (R Z7586 u94 94) u118 118),Z2968,Z2968⟩⟩,⟨⟨(R u1 Z408 1),(R Z4124 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1364,Z5163,Z1364,Z1364⟩,⟨(R u48 Z2254 48),Z6917,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3114,(R (R (R Z7705 u40 40) u94 94) u104 104),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z617 76),Z4360,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u22 Z1511 22),(R Z5300 u84 84),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2511 49),(R Z7071 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3260 127),(R (R (R Z7801 u40 40) u104 104) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4534,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u100 Z1858 100),(R Z5618 u106 106),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2700,(R Z7348 u94 94),Z2700,Z2700⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3619,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z962,Z4638,Z962,Z962⟩,⟨Z1900,(R Z5733 u106 106),Z1900,Z1900⟩,⟨(R u63 Z2814 63),Z7389,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z262,Z3858,Z262,Z262⟩,⟨(R Z1260 u17 17),Z4897,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2141,Z6775,Z2141,Z2141⟩,⟨Z3013,Z7644,Z3013,Z3013⟩⟩,⟨⟨(R Z483 u12 12),Z4178,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1399,(R Z5223 u84 84),Z1399,Z1399⟩,⟨Z2343,Z6977,Z2343,Z2343⟩,⟨(R u127 Z3154 127),(R (R Z7730 u94 94) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z692,Z4418,Z692,Z692⟩,⟨Z1629,Z5520,Z1629,Z1629⟩,⟨(R u49 Z2542 49),(R Z7123 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R Z3316 u112 112),(R (R (R Z7832 u40 40) u104 104) u118 118),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1025 22),Z4704,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1933,Z5814,Z1933,Z1933⟩,⟨Z2859,(R Z7439 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R Z299 u86 86),Z3885,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u18 Z1293 18),Z5093,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2157,(R Z6830 u94 94),Z2157,Z2157⟩,⟨(R u127 Z3061 127),(R (R (R Z7671 u40 40) u104 104) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4220 u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1439 76),(R Z5247 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u48 Z2360 48),Z6995,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3200,(R (R Z7753 u40 40) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R Z721 u94 94),Z4462,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1729,Z5553,Z1729,Z1729⟩,⟨(R u49 Z2597 49),(R (R Z7153 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3738,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1085 22),(R Z4771 u84 84),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z1975 u118 118),(R (R Z6144 u40 40) u104 104),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u113 Z2940 113),(R Z7484 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z349,Z4020,Z349,Z349⟩,⟨Z1330,Z5136,Z1330,Z1330⟩,⟨Z2229,(R (R Z6865 u40 40) u104 104),Z2229,Z2229⟩,⟨Z3099,(R Z7691 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u76 Z605 76),Z4318,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1497 u94 94),(R Z5279 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2397 u106 106) u112 112),Z7023,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3241 63),(R (R Z7776 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4504,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1797 100),Z5575,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2670 u36 36),(R Z7296 u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3493⟩⟩,⟨⟨⟨Z194,Z3793,Z194,Z194⟩,⟨Z1167,Z4832,Z1167,Z1167⟩,⟨Z2090,Z6716,Z2090,Z2090⟩,⟨Z2978,Z7599,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z434 65),Z4136,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,(R Z5172 u106 106),Z1370,Z1370⟩,⟨(R u100 (R u76 Z2288 76) 100),(R (R Z6925 u40 40) u104 104),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3118,(R (R (R Z7713 u40 40) u94 94) u104 104),Z3118,Z3118⟩⟩,⟨⟨(R u15 Z634 15),Z4368,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u22 Z1515 22),(R Z5310 u84 84),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2525 113),(R (R Z7100 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),(R Z7813 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4548,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z5635 u106 106),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u113 Z2738 113),(R Z7352 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4594 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u100 Z1870 100) u104 104),Z5679,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R Z2750 u118 118),Z7361,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z225 65),Z3823,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1218 88),Z4848,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2122,(R Z6729 u118 118),Z2122,Z2122⟩,⟨Z2989,(R (R (R Z7616 u40 40) u104 104) u118 118),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z447 65),Z4146,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,Z5186,Z1382,Z1382⟩,⟨(R Z2316 u47 47),Z6936,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3123,(R Z7718 u94 94),Z3123,Z3123⟩⟩,⟨⟨(R u79 Z656 79),Z4378,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u22 Z1520 22),Z5429,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2530 113),Z7106,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7819 u40 40) u104 104),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3637,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z969,(R Z4654 u106 106),Z969,Z969⟩,⟨Z1911,(R Z5789 u106 106),Z1911,Z1911⟩,⟨(R u63 Z2826 63),Z7413,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z277,Z3864,Z277,Z277⟩,⟨Z1267,(R Z5060 u84 84),Z1267,Z1267⟩,⟨Z2146,Z6790,Z2146,Z2146⟩,⟨Z3018,(R Z7650 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z496 76),(R Z4194 u84 84),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1409,(R Z5229 u84 84),Z1409,Z1409⟩,⟨(R u48 Z2349 48),(R Z6984 u94 94),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3166 127),(R Z7739 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z697,Z4426,Z697,Z697⟩,⟨(R Z1655 u94 94),Z5529,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2547 49),(R (R Z7130 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,Z7839,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1065,Z4732,Z1065,Z1065⟩,⟨Z1944,(R Z5844 u106 106),Z1944,Z1944⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7446 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z309 15),Z3990,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1300,Z5107,Z1300,Z1300⟩,⟨Z2197,(R (R Z6837 u94 94) u118 118),Z2197,Z2197⟩,⟨Z3073,Z7677,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z556 79),(R Z4232 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1456,(R Z5257 u84 84),Z1456,Z1456⟩,⟨Z2365,Z7006,Z2365,Z2365⟩,⟨Z3215,Z7758,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z728 15),Z4472,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1736 u36 36),(R Z5559 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2623 113),Z7158,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3418⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3759,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u22 Z1096 22),(R Z4783 u84 84),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z6342 u118 118),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u113 Z2953 113),(R Z7576 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4038,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5146,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2238,Z6873,Z2238,Z2238⟩,⟨Z3107,(R Z7697 u94 94),Z3107,Z3107⟩⟩,⟨⟨(R u76 Z610 76),Z4336,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1504,(R Z5289 u84 84),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7034 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),Z7783,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4518,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1817,Z5584,Z1817,Z1817⟩,⟨(R u100 Z2679 100),Z7334,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,Z4610,Z917,Z917⟩,⟨Z1880,Z5706,Z1880,Z1880⟩,⟨(R u22 Z2768 22),(R (R Z7378 u40 40) u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4870,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2133 u106 106),Z6742,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2995,Z7629,Z2995,Z2995⟩⟩,⟨⟨Z455,Z4158,Z455,Z455⟩,⟨Z1390,(R Z5208 u84 84),Z1390,Z1390⟩,⟨Z2326,Z6942,Z2326,Z2326⟩,⟨(R u63 Z3136 63),(R Z7723 u94 94),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4396 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5474 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),Z7112,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7824 u40 40) u104 104),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z979,(R Z4672 u106 106),Z979,Z979⟩,⟨Z1922,(R Z5797 u106 106),Z1922,Z1922⟩,⟨(R u127 Z2841 127),Z7424,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z288,Z3874,Z288,Z288⟩,⟨Z1282,(R (R Z5066 u84 84) u106 106),Z1282,Z1282⟩,⟨Z2150,(R Z6818 u94 94),Z2150,Z2150⟩,⟨Z3042,(R (R Z7660 u40 40) u104 104),Z3042,Z3042⟩⟩,⟨⟨Z512,(R Z4202 u84 84),Z512,Z512⟩,⟨Z1424,(R Z5234 u84 84),Z1424,Z1424⟩,⟨Z2353,(R Z6988 u94 94),Z2353,Z2353⟩,⟨Z3188,Z7744,Z3188,Z3188⟩⟩,⟨⟨Z708,Z4440,Z708,Z708⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5535 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7134,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3341,(R Z7846 u118 118),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1072 u86 86),Z4757,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1955,(R Z5852 u106 106),Z1955,Z1955⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7466 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z334 79),Z4000,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u18 Z1305 18),Z5113,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R Z2212 u47 47),Z6843,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3086,(R Z7683 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u76 Z595 76),(R Z4244 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1490,(R Z5262 u84 84),Z1490,Z1490⟩,⟨Z2373,Z7012,Z2373,Z2373⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7764 u118 118),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z738 15),Z4484,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1763 u106 106),Z5565,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2634 113),Z7162,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3456⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3763,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R Z1154 u24 24),(R Z4819 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2027 u104 104),(R (R Z6526 u94 94) u118 118),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2961,(R Z7582 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u88 Z393 88),Z4046,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1356,Z5159,Z1356,Z1356⟩,⟨(R u48 Z2243 48),(R Z6881 u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3111,(R Z7702 u94 94),Z3111,Z3111⟩⟩,⟨⟨(R u76 Z614 76),Z4348,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u22 Z1508 22),(R (R Z5295 u84 84) u106 106),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R (R Z7061 u40 40) u104 104),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u127 Z3256 127),(R (R Z7797 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4526 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1852 100),(R Z5601 u106 106),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u100 Z2687 100),(R Z7341 u118 118),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z941 u17 17),(R Z4624 u106 106),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1896,Z5724,Z1896,Z1896⟩,⟨Z2806,(R (R Z7382 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨Z247,Z3848,Z247,Z247⟩,⟨Z1235,(R Z4886 u106 106),Z1235,Z1235⟩,⟨Z2138,(R Z6768 u94 94),Z2138,Z2138⟩,⟨Z3006,(R Z7640 u94 94),Z3006,Z3006⟩⟩,⟨⟨Z478,Z4168,Z478,Z478⟩,⟨Z1395,(R Z5220 u84 84),Z1395,Z1395⟩,⟨Z2340,(R Z6971 u94 94),Z2340,Z2340⟩,⟨(R u127 Z3151 127),(R Z7727 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z689,Z4412,Z689,Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5514 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),(R Z7119 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3295 127),(R (R Z7829 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z986 18),Z4692,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1930,Z5804,Z1930,Z1930⟩,⟨(R u127 Z2850 127),(R Z7434 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z296 u86 86),Z3879,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1287,(R Z5071 u84 84),Z1287,Z1287⟩,⟨Z2154,Z6826,Z2154,Z2154⟩,⟨(R u127 Z3051 127),(R (R Z7668 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4210 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1432 76),(R Z5244 u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2357,Z6992,Z2357,Z2357⟩,⟨Z3197,(R (R Z7749 u40 40) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R Z718 u94 94),Z4452,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5541,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2593 u82 82) u118 118),Z7144,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3359,(R Z7851 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 (R u18 Z1082 18) 22),Z4766,(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6058 u94 94),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u49 Z2921 49),(R (R Z7473 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4008,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1317,Z5127,Z1317,Z1317⟩,⟨Z2219,(R (R Z6856 u40 40) u104 104),Z2219,Z2219⟩,⟨Z3093,(R Z7688 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u76 Z602 76),(R Z4252 u84 84),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R Z1494 u94 94),(R Z5267 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2394,(R (R Z7018 u40 40) u104 104),Z2394,Z2394⟩,⟨(R u63 Z3234 63),(R Z7768 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4494,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1788 u36 36),(R Z5570 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2656,Z7171,Z2656,Z2656⟩,Z3467⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3771,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u88 Z1161 88),Z4824,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2084,(R (R (R Z6648 u40 40) u104 104) u118 118),Z2084,Z2084⟩,⟨Z2971,(R Z7587 u94 94),Z2971,Z2971⟩⟩,⟨⟨(R u1 Z414 1),Z4130,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,Z5164,Z1366,Z1366⟩,⟨(R u100 Z2276 100),Z6920,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3115,(R Z7706 u94 94),Z3115,Z3115⟩⟩,⟨⟨Z618,Z4362,Z618,Z618⟩,⟨Z1512,(R Z5301 u84 84),Z1512,Z1512⟩,⟨(R u49 Z2514 49),(R (R Z7075 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3261 127),(R (R Z7802 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4536,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u100 Z1859 100),Z5619,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2707 49),(R Z7349 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),Z4640,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1901,(R Z5735 u106 106),Z1901,Z1901⟩,⟨(R u63 Z2815 63),Z7392,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u22 Z263 22),Z3860,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1261 u17 17),Z4901,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2142,Z6776,Z2142,Z2142⟩,⟨(R Z3014 u106 106),(R (R Z7645 u40 40) u104 104),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z484,Z4180,Z484,Z484⟩,⟨Z1401,(R Z5224 u84 84),Z1401,Z1401⟩,⟨Z2344,Z6979,Z2344,Z2344⟩,⟨(R u127 Z3162 127),(R Z7731 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z693,Z4419,Z693,Z693⟩,⟨(R Z1630 u24 24),Z5521,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2543 49),(R Z7124 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,Z7833,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1027 22),Z4708,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1934,Z5816,Z1934,Z1934⟩,⟨Z2860,(R Z7440 u94 94),Z2860,Z2860⟩⟩,⟨⟨Z300,Z3886,Z300,Z300⟩,⟨(R u18 Z1296 18),Z5101,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2158,(R (R (R Z6832 u40 40) u94 94) u104 104),Z2158,Z2158⟩,⟨(R u127 Z3062 127),(R (R Z7672 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4222 u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1442 u84 84),(R Z5249 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u48 Z2361 48),Z6997,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3201,Z7754,Z3201,Z3201⟩⟩,⟨⟨(R Z722 u94 94),Z4464,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1730,Z5554,Z1730,Z1730⟩,⟨(R u49 Z2598 49),(R (R Z7154 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3397⟩⟩,⟨⟨⟨Z139,Z3739,Z139,Z139⟩,⟨(R u22 Z1086 22),(R Z4773 u84 84),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6234,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u113 Z2943 113),Z7485,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z353,(R Z4022 u106 106),Z353,Z353⟩,⟨(R (R Z1335 u82 82) u94 94),Z5137,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2231,(R (R Z6866 u40 40) u104 104),Z2231,Z2231⟩,⟨Z3100,(R Z7693 u94 94),Z3100,Z3100⟩⟩,⟨⟨(R u76 Z606 76),Z4320,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1499,(R Z5280 u84 84),Z1499,Z1499⟩,⟨(R Z2398 u112 112),(R Z7025 u118 118),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7777 u40 40) u104 104),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4506,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1798 100),Z5576,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2671 u36 36),Z7304,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3794,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1171,Z4837,Z1171,Z1171⟩,⟨Z2093,Z6719,Z2093,Z2093⟩,⟨Z2979,Z7601,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z437 65),Z4138,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1371,(R Z5173 u106 106),Z1371,Z1371⟩,⟨Z2295,Z6929,Z2295,Z2295⟩,⟨Z3119,(R (R (R Z7714 u40 40) u94 94) u104 104),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z645 79),Z4370,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1516,(R Z5311 u84 84),Z1516,Z1516⟩,⟨(R u113 Z2526 113),Z7101,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),Z7814,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4550,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5654,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u113 Z2739 113),(R (R Z7355 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4596 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,Z5686,Z1871,Z1871⟩,⟨(R u22 Z2757 22),(R (R Z7363 u40 40) u104 104),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u65 Z226 65),Z3826,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1228 88),Z4857,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2125,Z6735,Z2125,Z2125⟩,⟨Z2990,(R (R Z7617 u40 40) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z449 65),Z4148,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1383,Z5190,Z1383,Z1383⟩,⟨(R Z2317 u47 47),Z6937,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3124,(R Z7719 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z657 79),Z4380,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5430,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),(R Z7107 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z7821 u40 40) u104 104) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u18 Z972 18),(R Z4656 u106 106),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1918,Z5790,Z1918,Z1918⟩,⟨(R u127 Z2834 127),Z7417,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z282,Z3866,Z282,Z282⟩,⟨Z1268,(R Z5061 u84 84),Z1268,Z1268⟩,⟨Z2147,(R Z6791 u118 118),Z2147,Z2147⟩,⟨(R u63 Z3024 63),Z7651,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4196 u84 84),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1412,(R Z5230 u84 84),Z1412,Z1412⟩,⟨(R u48 Z2350 48),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3175,Z7740,Z3175,Z3175⟩⟩,⟨⟨Z702,Z4428,Z702,Z702⟩,⟨Z1659,Z5530,Z1659,Z1659⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7131,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3326,Z7841,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3686,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1069,(R Z4751 u84 84),Z1069,Z1069⟩,⟨(R Z1946 u40 40),(R Z5846 u106 106),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7451 u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z320 15),Z3992,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u18 Z1302 18),(R Z5108 u106 106),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2204,(R Z6838 u94 94),Z2204,Z2204⟩,⟨Z3079,Z7678,Z3079,Z3079⟩⟩,⟨⟨(R u79 Z557 79),(R Z4234 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1469,(R Z5259 u84 84),Z1469,Z1469⟩,⟨Z2366,(R Z7007 u118 118),Z2366,Z2366⟩,⟨(R Z3224 u118 118),Z7759,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z731 15),Z4478,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1737,Z5561,Z1737,Z1737⟩,⟨(R u113 Z2624 113),Z7159,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3420⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3760,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1129,Z4813,Z1129,Z1129⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z6486 u118 118),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u113 Z2955 113),Z7577,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4040,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5147,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2240,Z6875,Z2240,Z2240⟩,⟨Z3108,(R (R (R Z7698 u40 40) u94 94) u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u76 Z611 76),Z4340,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u22 Z1505 22),(R Z5290 u84 84),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),(R Z7036 u118 118),(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨(R u127 Z3252 127),(R Z7792 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4520,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1846 100),Z5585,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u100 Z2681 100),(R (R Z7336 u40 40) u104 104),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z922,Z4612,Z922,Z922⟩,⟨Z1885,(R Z5718 u106 106),Z1885,Z1885⟩,⟨(R u22 Z2769 22),(R (R Z7379 u40 40) u104 104),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u65 Z237 65),Z3831,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4873,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2134 u106 106),Z6747,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2998,(R Z7633 u94 94),Z2998,Z2998⟩⟩,⟨⟨Z459,Z4160,Z459,Z459⟩,⟨Z1392,(R Z5213 u84 84),Z1392,Z1392⟩,⟨Z2328,Z6943,Z2328,Z2328⟩,⟨(R u63 Z3137 63),(R Z7724 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z669,Z4400,Z669,Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5509,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2535 113),(R Z7116 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),(R (R (R Z7825 u40 40) u104 104) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3649,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z980,Z4676,Z980,Z980⟩,⟨Z1923,(R Z5799 u106 106),Z1923,Z1923⟩,⟨(R u127 Z2846 127),(R (R Z7427 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z291,Z3875,Z291,Z291⟩,⟨Z1283,(R Z5067 u84 84),Z1283,Z1283⟩,⟨Z2151,Z6820,Z2151,Z2151⟩,⟨(R u127 Z3045 127),Z7663,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4204 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u76 Z1426 76),(R Z5236 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2354,(R Z6989 u94 94),Z2354,Z2354⟩,⟨Z3194,(R Z7746 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z710,(R Z4444 u106 106),Z710,Z710⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5536,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2569 113),(R Z7135 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3351,(R Z7848 u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1074 u86 86),Z4759,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1957,Z5872,Z1957,Z1957⟩,⟨Z2912,(R (R Z7469 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z335 79),Z4002,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u18 Z1306 18),Z5114,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R Z2214 u47 47),(R Z6846 u118 118),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3087,(R Z7685 u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z599 76),(R Z4246 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1491,(R Z5263 u84 84),Z1491,Z1491⟩,⟨Z2382,(R Z7014 u118 118),Z2382,Z2382⟩,⟨(R (R Z3228 u94 94) u118 118),Z7765,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4486 u106 106),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1765,(R Z5566 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2635 113),(R Z7165 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3764,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u88 Z1156 88),Z4820,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2028 u104 104),(R Z6562 u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2965,(R Z7583 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R Z401 u104 104),Z4048,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1357,Z5160,Z1357,Z1357⟩,⟨Z2245,(R Z6890 u94 94),Z2245,Z2245⟩,⟨Z3112,(R (R Z7703 u94 94) u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u76 Z615 76),Z4352,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u22 Z1509 22),(R (R Z5296 u84 84) u106 106),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),Z7062,(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨(R u127 Z3257 127),(R (R Z7798 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4528 u106 106),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u100 Z1853 100),Z5606,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u100 Z2690 100),Z7342,(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z960,Z4628,Z960,Z960⟩,⟨Z1897,Z5730,Z1897,Z1897⟩,⟨(R u63 Z2808 63),(R Z7386 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u22 Z255 22),Z3854,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1236,(R Z4888 u106 106),Z1236,Z1236⟩,⟨Z2139,(R (R Z6772 u40 40) u104 104),Z2139,Z2139⟩,⟨Z3009,(R (R Z7641 u94 94) u118 118),Z3009,Z3009⟩⟩,⟨⟨(R Z480 u12 12),Z4170,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1396,(R Z5221 u84 84),Z1396,Z1396⟩,⟨Z2341,Z6972,Z2341,Z2341⟩,⟨(R u127 Z3152 127),(R (R Z7728 u94 94) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z690,Z4414,Z690,Z690⟩,⟨Z1606,Z5518,Z1606,Z1606⟩,⟨(R u113 Z2540 113),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3297 127),(R (R (R Z7830 u40 40) u104 104) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3671,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z990,Z4698,Z990,Z990⟩,⟨Z1931,Z5805,Z1931,Z1931⟩,⟨(R u127 Z2852 127),(R Z7435 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z297 u86 86),Z3880,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1288,(R Z5072 u84 84),Z1288,Z1288⟩,⟨Z2155,(R Z6827 u118 118),Z2155,Z2155⟩,⟨(R u127 Z3056 127),(R (R Z7669 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4212 u84 84),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1433,(R Z5245 u84 84),Z1433,Z1433⟩,⟨Z2358,Z6993,Z2358,Z2358⟩,⟨Z3198,(R (R Z7750 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z719,Z4458,Z719,Z719⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5551,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,(R (R Z7145 u40 40) u104 104),Z2594,Z2594⟩,⟨Z3392,(R Z7852 u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 (R u18 Z1083 18) 22),Z4767,(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6062,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u49 Z2927 49),Z7475,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4016,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1318,(R Z5131 u106 106),Z1318,Z1318⟩,⟨Z2223,(R (R Z6863 u40 40) u104 104),Z2223,Z2223⟩,⟨Z3094,(R Z7689 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u76 Z603 76),Z4314,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R Z1495 u94 94),(R Z5277 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z7019 u40 40) u104 104),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3237 63),(R (R Z7769 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4496,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1789 u36 36),(R Z5571 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2662,(R Z7172 u118 118),Z2662,Z2662⟩,Z3488⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3773,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u88 Z1162 88),Z4825,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2087,(R Z6696 u118 118),Z2087,Z2087⟩,⟨Z2976,(R Z7595 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z415 1),Z4132,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1367,(R Z5165 u106 106),Z1367,Z1367⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z6921 u94 94),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨Z3116,(R Z7708 u94 94),Z3116,Z3116⟩⟩,⟨⟨(R u15 Z621 15),Z4364,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1513,(R Z5304 u84 84),Z1513,Z1513⟩,⟨(R u49 Z2518 49),Z7097,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),Z7804,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4542,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u100 Z1860 100),Z5622,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2717 49),(R Z7350 u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3632,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z965 u84 84),Z4644,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1905,(R Z5736 u106 106),Z1905,Z1905⟩,⟨(R u63 Z2820 63),Z7394,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u22 Z264 22),Z3861,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1262,Z4902,Z1262,Z1262⟩,⟨Z2143,(R Z6777 u118 118),Z2143,Z2143⟩,⟨(R Z3015 u106 106),Z7646,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u76 Z486 76),Z4184,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1403,(R Z5226 u84 84),Z1403,Z1403⟩,⟨Z2345,(R Z6980 u118 118),Z2345,Z2345⟩,⟨(R u127 Z3163 127),(R (R Z7732 u94 94) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z694,Z4420,Z694,Z694⟩,⟨(R Z1631 u24 24),Z5523,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2544 49),(R Z7125 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,(R Z7835 u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1038,Z4724,Z1038,Z1038⟩,⟨Z1941,(R Z5820 u106 106),Z1941,Z1941⟩,⟨(R Z2881 u24 24),(R Z7441 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z302 15),Z3980,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u18 Z1297 18),Z5103,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2159,(R Z6834 u94 94),Z2159,Z2159⟩,⟨(R u127 Z3063 127),Z7673,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4224 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1447,(R (R Z5251 u84 84) u106 106),Z1447,Z1447⟩,⟨(R u48 Z2362 48),(R Z6999 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3202,Z7755,Z3202,Z3202⟩⟩,⟨⟨(R Z723 u94 94),Z4466,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1733 u36 36),Z5556,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2610 49),(R (R Z7155 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3399⟩⟩,⟨⟨⟨Z141,Z3747,Z141,Z141⟩,⟨(R u22 (R u18 Z1093 18) 22),(R Z4775 u84 84),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨Z1989,(R Z6286 u118 118),Z1989,Z1989⟩,⟨(R u113 Z2946 113),(R Z7486 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4024 u106 106),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5139,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2235,(R (R (R Z6867 u40 40) u104 104) u118 118),Z2235,Z2235⟩,⟨Z3101,(R Z7694 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u76 Z607 76),Z4322,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1501,(R Z5282 u84 84),Z1501,Z1501⟩,⟨(R (R Z2400 u106 106) u112 112),Z7026,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3248 127),(R (R Z7778 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4508,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1799 100),Z5578,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2672 u36 36),(R Z7305 u118 118),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3799,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1181,(R Z4842 u106 106),Z1181,Z1181⟩,⟨Z2102,(R Z6720 u94 94),Z2102,Z2102⟩,⟨Z2981,Z7604,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z440 65),Z4140,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1375,(R Z5175 u106 106),Z1375,Z1375⟩,⟨Z2300,(R Z6930 u118 118),Z2300,Z2300⟩,⟨Z3120,(R (R (R Z7715 u40 40) u94 94) u104 104),Z3120,Z3120⟩⟩,⟨⟨(R u79 Z646 79),Z4372,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u22 Z1517 22),(R Z5312 u84 84),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2527 113),Z7102,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7816,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4552,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5656 u106 106),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2743 113),Z7356,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3578⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33723 ok33723)
