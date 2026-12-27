import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s31128 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 1098979471933505592) (lf 57349)) (node (lf 6509830169) (lf 981868287690473488) (lf 6509830169) (lf 6509830169)) (node (lf 131405666967751) (lf 1135019268498227254) (lf 131405666967751) (lf 131405666967751)) (node (lf 8121147495) (lf 1062952873400983612) (lf 8121147495) (lf 8121147495))) (node (node (lf 110511187370117) (lf 13691543568) (lf 110511187370117) (lf 110511187370117)) (node (lf 133602945163411) (lf 702645107840745496) (lf 133602945163411) (lf 133602945163411)) (node (lf 1549304248956297302) (lf 113263120351310) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 68726792364093) (lf 666607516205088776) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161240211) (lf 13691805742) (lf 14161240211) (lf 14161240211)) (node (lf 67623924883483) (lf 1134990677303361560) (lf 67623924883483) (lf 67623924883483)) (node (lf 1876069) (lf 1004400582565707784) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 6936804515414115024916) (lf 3326211) (lf 3326211))) (node (node (lf 6107389979) (lf 113263120072771) (lf 6107389979) (lf 6107389979)) (node (lf 127007486189767) (lf 1116994970222805038) (lf 127007486189767) (lf 127007486189767)) (node (lf 68727060930667) (lf 1004418176765280294) (lf 68727060930667) (lf 68727060930667)) (node (lf 3350935) (lf 1044928579018194986) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 3441009) (lf 8560226102284798001212) (lf 1335431)) (node (lf 12282290311) (lf 13422149648) (lf 12282290311) (lf 12282290311)) (node (lf 1513262256791076880) (lf 1117002671233892410) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577650871) (lf 127556167467076) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476885643) (lf 89620398735384) (lf 11476885643) (lf 11476885643)) (node (lf 958521) (lf 83569326538776) (lf 958521) (lf 958521)) (node (lf 9224371956382669815962) (lf 138551887888496) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1139548161054703804) (lf 7674692286165279014920) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1677910035) (lf 109964250497078) (lf 1677910035) (lf 1677910035)) (node (lf 1548349) (lf 837755296893321244) (lf 1548349) (lf 1548349)) (node (lf 7449944167) (lf 1004393985764278284) (lf 7449944167) (lf 7449944167)) (node (lf 3326229) (lf 9002947938064399990804) (lf 3326229) (lf 3326229))) (node (node (lf 51131384569869) (lf 119860459233370) (lf 51131384569869) (lf 51131384569869)) (node (lf 128107132035209) (lf 13422690350) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584211047) (lf 936842187357421610) (lf 7584211047) (lf 7584211047)) (node (lf 3227975) (lf 846774592386596914) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630683653) (lf 3391869) (lf 127550328864836) (lf 4630683653)) (node (lf 58827831894059) (lf 112162668757008) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698569875) (lf 13422690368) (lf 14698569875) (lf 14698569875)) (node (lf 136905775554745) (lf 1004417079669555274) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13758472325) (lf 1134996726496591896) (lf 13758472325) (lf 13758472325)) (node (lf 101717107957927) (lf 963853888912883736) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827035) (lf 136353133035616) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 9003074032256896827400) (lf 2105567) (lf 2105567))) (node (node (lf 14429905047) (lf 112163273785402) (lf 14429905047) (lf 14429905047)) (node (lf 138551150198940) (lf 1135017067730141212) (lf 138551150198940) (lf 138551150198940)) (node (lf 1908841) (lf 1004400583371014164) (lf 1908841) (lf 1908841)) (node (lf 3260709) (lf 9002857875967457067046) (lf 3260709) (lf 3260709))) (node (node (lf 270363) (lf 1117010366271782998) (lf 270363) (lf 270363)) (node (lf 113813212455051) (lf 117654187327534) (lf 113813212455051) (lf 113813212455051)) (node (lf 7852679219) (lf 936846585403932722) (lf 7852679219) (lf 7852679219)) (node (lf 3244369) (lf 8707908135768241799218) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208351879) (lf 13691543619) (lf 11208351879) (lf 11208351879)) (node (lf 15906349197) (lf 119860458373136) (lf 15906349197) (lf 15906349197)) (node (lf 65426781003847) (lf 1135026961187029056) (lf 65426781003847) (lf 65426781003847)) (node (lf 8255266875) (lf 1099000918718709842) (lf 8255266875) (lf 8255266875))) (node (node (lf 82209907356971112272592904) (lf 981891931620196380) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 66524279136281) (lf 112160387366936) (lf 66524279136281) (lf 66524279136281)) (node (lf 13060808272824844976194) (lf 1135024762163822678) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 8658034801) (lf 936825693676273676) (lf 8658034801) (lf 8658034801))) (node (node (lf 88520954912905) (lf 13691805760) (lf 88520954912905) (lf 88520954912905)) (node (lf 680003) (lf 1134992876326617116) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 860280998456541222) (lf 7315742795) (lf 7315742795)) (node (lf 3522863) (lf 801734196724121642) (lf 3522863) (lf 3522863))) (node (node (lf 1269911) (lf 136352529055840) (lf 1269911) (lf 1269911)) (node (lf 130306155323533) (lf 112162400370742) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007157) (lf 101160975851576) (lf 2007157) (lf 2007157)) (node (lf 3539291) (lf 101161244327992) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 90119) (lf 3228009) (lf 891816085010546748) (lf 90119)) (node (lf 10805813401) (lf 1134990677302771728) (lf 10805813401) (lf 10805813401)) (node (lf 131405532717199) (lf 100063075106870) (lf 131405532717199) (lf 131405532717199)) (node (lf 7986896951) (lf 122608834625604) (lf 7986896951) (lf 7986896951))) (node (node (lf 1138699) (lf 119859854393360) (lf 1138699) (lf 1138699)) (node (lf 1089971177395601554) (lf 8043483061248158040088) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 67626206978131) (lf 117661166731350) (lf 67626206978131) (lf 67626206978131)) (node (lf 114852675792889672121417788) (lf 6936741458422261956616) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1946329107) (lf 119857706909742) (lf 1946329107) (lf 1946329107)) (node (lf 94905178124558541550600218) (lf 837755296490569756) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 860261) (lf 122604673859592) (lf 860261) (lf 860261)) (node (lf 3227913) (lf 846758098370002964) (lf 3227913) (lf 3227913))) (node (node (lf 14698127515) (lf 119860190797914) (lf 14698127515) (lf 14698127515)) (node (lf 127007083520135) (lf 113254932676654) (lf 127007083520135) (lf 127007083520135)) (node (lf 1639378441399517284) (lf 1044926379995160614) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3473729) (lf 6936804531906789441586) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597579) (lf 3539313) (lf 9003056046445689634876) (lf 1597579)) (node (lf 1515687) (lf 119852807602192) (lf 1515687) (lf 1515687)) (node (lf 14027440328) (lf 112162669068346) (lf 14027440328) (lf 14027440328)) (node (lf 66528306077785) (lf 129749620613188) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1155085) (lf 112161126023192) (lf 1155085) (lf 1155085)) (node (lf 958485) (lf 819738699360550936) (lf 958485) (lf 958485)) (node (lf 68725987057693) (lf 113263388786766) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056879) (lf 909801896486141960) (lf 1056879) (lf 1056879))) (node (node (lf 3691175955) (lf 981884785264377910) (lf 3691175955) (lf 3691175955)) (node (lf 4094124061) (lf 9297996768450533867548) (lf 4094124061) (lf 4094124061)) (node (lf 7986798631) (lf 846753702135431180) (lf 7986798631) (lf 7986798631)) (node (lf 3391773) (lf 9002776811174164250662) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663781805736230924) (lf 136353133387896) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1044949476249747592) (lf 117661435084846) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943823) (lf 122606955757610) (lf 16040943823) (lf 16040943823)) (node (lf 3162443) (lf 9002857882564526833714) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 1099008059235991620) (lf 10000375941)) (node (lf 15772115115) (lf 6442975248) (lf 15772115115) (lf 15772115115)) (node (lf 1999058) (lf 117661435084864) (lf 1999058) (lf 1999058)) (node (lf 1153058410315284712) (lf 1062972121162809418) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1140973579) (lf 837759151358033948) (lf 1140973579) (lf 1140973579)) (node (lf 135801968418983) (lf 1116976278525181976) (lf 135801968418983) (lf 135801968418983)) (node (lf 70925010313305) (lf 1135043459230433400) (lf 70925010313305) (lf 70925010313305)) (node (lf 2056415) (lf 6789203536828359393292) (lf 2056415) (lf 2056415))) (node (node (lf 48929945329673) (lf 981886984287633466) (lf 48929945329673) (lf 48929945329673)) (node (lf 516143) (lf 112160655802396) (lf 516143) (lf 516143)) (node (lf 1621361843598311524) (lf 81370236354580) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3211559) (lf 945847186716393510) (lf 3211559) (lf 3211559))) (node (node (lf 221207) (lf 119857706958938) (lf 221207) (lf 221207)) (node (lf 129207314800843) (lf 119853210615854) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255332403) (lf 97862910967858) (lf 8255332403) (lf 8255332403)) (node (lf 3227987) (lf 7674692312553558081592) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13356032135) (lf 10939662403) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 963883575726948368) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 103367511432038939215052822) (lf 136347495825472) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599003) (lf 129749620613208) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035389081661512712200) (lf 1116982328255512604) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 66524816023577) (lf 7896134288639582126104) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876163) (lf 1135026961187209306) (lf 1876163) (lf 1876163)) (node (lf 8657969217) (lf 936825694213242892) (lf 8657969217) (lf 8657969217))) (node (node (lf 6789122479188201341064) (lf 117660831105088) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 178127595151426) (lf 100059853537326) (lf 178127595151426) (lf 178127595151426)) (node (lf 8255266859) (lf 860288695038050342) (lf 8255266859) (lf 8255266859)) (node (lf 3359031) (lf 828755794488393770) (lf 3359031) (lf 3359031))) (node (node (lf 1237135) (lf 136352529055856) (lf 1237135) (lf 1237135)) (node (lf 1062963875027697804) (lf 1116992771199598646) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8389566565) (lf 1062950674377728056) (lf 8389566565) (lf 8389566565)) (node (lf 3293533) (lf 891813887195267128) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 9518817189505810874372) (lf 3195245) (lf 103360267583548) (lf 9518817189505810874372)) (node (lf 1466531) (lf 109961631989776) (lf 1466531) (lf 1466531)) (node (lf 8781650092566125265038) (lf 109963645550650) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712130803) (lf 122609505796164) (lf 16712130803) (lf 16712130803))) (node (node (lf 2885902347) (lf 136350381572112) (lf 2885902347) (lf 2885902347)) (node (lf 3825623061) (lf 819738698689396760) (lf 3825623061) (lf 3825623061)) (node (lf 104576584825608357357961242) (lf 119860189986906) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245757) (lf 801715505026449416) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10268876947) (lf 10939662382) (lf 10268876947) (lf 10268876947)) (node (lf 102816351084699) (lf 927827290380156956) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564549) (lf 936823495659749384) (lf 7852564549) (lf 7852564549)) (node (lf 3195149) (lf 9002857866071852417044) (lf 3195149) (lf 3195149))) (node (node (lf 14698111115) (lf 13423370352) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489772093634) (lf 7516717102) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726093) (lf 1098983323579875366) (lf 15906726093) (lf 15906726093)) (node (lf 3178821) (lf 828760194145517618) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1089541) (lf 3375481) (lf 114355115524164) (lf 1089541)) (node (lf 15637733513) (lf 138546786975760) (lf 15637733513) (lf 15637733513)) (node (lf 12470512453668972421186) (lf 927843784262795322) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66527500640313) (lf 134155384815684) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1206980094371930122) (lf 963859940656201752) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 31339772698647) (lf 819738701508034584) (lf 31339772698647) (lf 31339772698647)) (node (lf 12839492374438441861148) (lf 117661435297878) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1007711) (lf 74772965261320) (lf 1007711) (lf 1007711))) (node (node (lf 10268893331) (lf 1116992774085738550) (lf 10268893331) (lf 10268893331)) (node (lf 8389140541) (lf 85768349941788) (lf 8389140541) (lf 8389140541)) (node (lf 15638257863) (lf 1004411577950584844) (lf 15638257863) (lf 15638257863)) (node (lf 3408159) (lf 9002812839971183280166) (lf 3408159) (lf 3408159))) (node (node (lf 103914654638229) (lf 113260637192270) (lf 103914654638229) (lf 103914654638229)) (node (lf 50033081278475) (lf 136353133035566) (lf 50033081278475) (lf 50033081278475)) (node (lf 70926084186217) (lf 1004403883919212594) (lf 70926084186217) (lf 70926084186217)) (node (lf 3293515) (lf 945853783786160178) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2617319431) (lf 3473791) (lf 1044949469739286608) (lf 2617319431)) (node (lf 1548459) (lf 113263120072720) (lf 1548459) (lf 1548459)) (node (lf 1998996) (lf 136353133035584) (lf 1998996) (lf 1998996)) (node (lf 1153058410315186360) (lf 122609505861712) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3154239499) (lf 109964250284060) (lf 3154239499) (lf 3154239499)) (node (lf 9076653869361651826838) (lf 963880281621315608) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106390194929471083827036192) (lf 113257214640206) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2023615) (lf 8560090967907697573900) (lf 2023615) (lf 2023615))) (node (node (lf 84626873552489231146975240) (lf 1116994973108994106) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11806492703664705601592) (lf 927827291588378652) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16712016103) (lf 1004413777510744084) (lf 16712016103) (lf 16712016103)) (node (lf 3162411) (lf 1062940778772856870) (lf 3162411) (lf 3162411))) (node (node (lf 778263) (lf 119859854573658) (lf 778263) (lf 778263)) (node (lf 8634058124478226456770) (lf 7516979246) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846332147) (lf 1004406083345154104) (lf 16846332147) (lf 16846332147)) (node (lf 3490135) (lf 8560136028093227171896) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13745036271621) (lf 107212852920336) (lf 13745036271621) (lf 13745036271621)) (node (lf 3691405331) (lf 117654187327504) (lf 3691405331) (lf 3691405331)) (node (lf 999917328870719638) (lf 119860459274330) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250203) (lf 129749620613212) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570453523) (lf 100066497314862) (lf 5570453523) (lf 5570453523)) (node (lf 16711622809) (lf 9150512885654113337368) (lf 16711622809) (lf 16711622809)) (node (lf 1892547) (lf 1135043453861691488) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 747678906567671828) (lf 3162371) (lf 3162371))) (node (node (lf 828750302635278472) (lf 13087014976) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1459221259480481796) (lf 1135007169977434158) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726091) (lf 91265841004582) (lf 15906726091) (lf 15906726091)) (node (lf 3522871) (lf 7453331375972059414570) (lf 3522871) (lf 3522871))) (node (node (lf 1826959) (lf 702645106632753168) (lf 1826959) (lf 1826959)) (node (lf 44535523139655) (lf 109963377377334) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980549875) (lf 122608163520572) (lf 16980549875) (lf 16980549875)) (node (lf 3440993) (lf 9002920936257845018680) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3342701) (lf 7674737350748855124028) (lf 1335429)) (node (lf 56628540203047) (lf 1134992876326060048) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750412305) (lf 102262098100282) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880279) (lf 6376063044) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476770955) (lf 107212584632344) (lf 11476770955) (lf 11476770955)) (node (lf 958515) (lf 112160386957336) (lf 958515) (lf 958515)) (node (lf 1126021967331868874) (lf 13422690400) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1153060609606975724) (lf 828737102790721544) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10268876933) (lf 837769597188259894) (lf 10268876933) (lf 10268876933)) (node (lf 9224227824150620029098) (lf 85769423536156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443580645) (lf 1044909887320743944) (lf 16443580645) (lf 16443580645)) (node (lf 3375377) (lf 1062930883168206868) (lf 3375377) (lf 3375377))) (node (node (lf 51129237069837) (lf 138551887888451) (lf 51129237069837) (lf 51129237069837)) (node (lf 8486466157489704943750) (lf 113263120072750) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484301) (lf 105014769516586) (lf 16980484301) (lf 16980484301)) (node (lf 3293509) (lf 846774591044419634) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 1098992666072973380) (lf 4630585349)) (node (lf 15637880969) (lf 100062001020944) (lf 15637880969) (lf 15637880969)) (node (lf 14698602707) (lf 113263120072768) (lf 14698602707) (lf 14698602707)) (node (lf 113643491687329514818043960) (lf 1044943972181205062) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 112710479093899) (lf 107212585041944) (lf 112710479093899) (lf 112710479093899)) (node (lf 93694038668630720082395158) (lf 9297996766251510611992) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 794719) (lf 119860458553434) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 936823495189987336) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282159251) (lf 102265520652346) (lf 12282159251) (lf 12282159251)) (node (lf 12685107357) (lf 981894680399265820) (lf 12685107357) (lf 12685107357)) (node (lf 16577781959) (lf 1044957718492545036) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 846767993974652966) (lf 3522847) (lf 3522847))) (node (node (lf 846764701413228692) (lf 981902379597906006) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12175328519691862294538) (lf 113256140750894) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13577380161132323209296) (lf 97862910771250) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3457359) (lf 1098976173398458418) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9597689991) (lf 89620667195420) (lf 1099005860212703320) (lf 9597689991)) (node (lf 15906349227) (lf 136352864600080) (lf 15906349227) (lf 15906349227)) (node (lf 48934106587159) (lf 1117005965339246656) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389615707) (lf 122609640112210) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892706439) (lf 927831143905607708) (lf 13892706439) (lf 13892706439)) (node (lf 3825655833) (lf 1117002668952191000) (lf 3825655833) (lf 3825655833)) (node (lf 827459) (lf 1135020364117442638) (lf 827459) (lf 827459)) (node (lf 8658067577) (lf 9002839847275296391180) (lf 8658067577) (lf 8658067577))) (node (node (lf 84628054252200188107194376) (lf 13423108160) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1597507) (lf 981870488190664732) (lf 1597507) (lf 1597507)) (node (lf 15638241481) (lf 122605479362580) (lf 15638241481) (lf 15638241481)) (node (lf 3326251) (lf 9003056034351061729318) (lf 3326251) (lf 3326251))) (node (node (lf 1319063) (lf 1135026965952036954) (lf 1319063) (lf 1319063)) (node (lf 8634058124478159274122) (lf 138546787516462) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880243) (lf 1004411580903374904) (lf 16577880243) (lf 16577880243)) (node (lf 3293529) (lf 909828284765208632) (lf 3293529) (lf 3293529)))) (node (node (node (lf 10268778631) (lf 10939269136) (lf 10268778631) (lf 10268778631)) (node (lf 32439284424723) (lf 136347495694352) (lf 32439284424723) (lf 32439284424723)) (node (lf 66526963769431) (lf 138552156946556) (lf 66526963769431) (lf 66526963769431)) (node (lf 2072701) (lf 1099008066416705644) (lf 2072701) (lf 2072701))) (node (node (lf 14161191059) (lf 13086752814) (lf 14161191059) (lf 14161191059)) (node (lf 33539064422427) (lf 9150566928849641881624) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925283) (lf 134155384815679) (lf 1925283) (lf 1925283)) (node (lf 3227907) (lf 7674647256766074994708) (lf 3227907) (lf 3227907))) (node (node (lf 3959660571) (lf 136352529055808) (lf 3959660571) (lf 3959660571)) (node (lf 12027736546106338197510) (lf 963872580610506798) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250155) (lf 909818390569893926) (lf 16846250155) (lf 16846250155)) (node (lf 3473723) (lf 9002857878166480322602) (lf 3473723) (lf 3473723))) (node (node (lf 4362346525) (lf 109961363521552) (lf 4362346525) (lf 4362346525)) (node (lf 100949364644900102929465358) (lf 981896881167351862) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980549861) (lf 103360469073980) (lf 16980549861) (lf 16980549861)) (node (lf 3539297) (lf 945857082723811384) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 90117) (lf 3342691) (lf 8707908139066776682552) (lf 90117)) (node (lf 4362346513) (lf 83569326358544) (lf 4362346513) (lf 4362346513)) (node (lf 114912858267791) (lf 927841585239539766) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121147479) (lf 1098981670956818492) (lf 8121147479) (lf 8121147479))) (node (node (lf 13490004101) (lf 113260637044752) (lf 13490004101) (lf 13490004101)) (node (lf 133603213598867) (lf 702645109048705048) (lf 133603213598867) (lf 133603213598867)) (node (lf 1549291054346977304) (lf 1117005970708299854) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 114852675792889672658419804) (lf 7674512142180183867400) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161436819) (lf 113260637044782) (lf 14161436819) (lf 14161436819)) (node (lf 94902964506261946789871642) (lf 1116976278525575192) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7315726437) (lf 828737104602660872) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 828743699860488212) (lf 3350935) (lf 3350935))) (node (node (lf 10537361555) (lf 117661167280214) (lf 10537361555) (lf 10537361555)) (node (lf 113812943986823) (lf 1135009369000722478) (lf 113812943986823) (lf 113812943986823)) (node (lf 68727060930661) (lf 122606687289382) (lf 68727060930661) (lf 68727060930661)) (node (lf 3375425) (lf 1098971775351947306) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597575) (lf 3457393) (lf 9002947960054632546364) (lf 1597575)) (node (lf 15503646887) (lf 13690585104) (lf 15503646887) (lf 15503646887)) (node (lf 114912858317001) (lf 1135017069743407162) (lf 114912858317001) (lf 114912858317001)) (node (lf 9150697582724241866934) (lf 127550328922180) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13624369291) (lf 107212584779800) (lf 13624369291) (lf 13624369291)) (node (lf 7852204053) (lf 83570400280600) (lf 7852204053) (lf 7852204053)) (node (lf 68725987057755) (lf 1135043458961997944) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609204256956) (lf 846751502642413576) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1677910023) (lf 112162401181750) (lf 1677910023) (lf 1677910023)) (node (lf 4362575931) (lf 900822190524940316) (lf 4362575931) (lf 4362575931)) (node (lf 7047274567) (lf 1004400582834143244) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 9003056024455457079316) (lf 3424537) (lf 3424537))) (node (node (lf 85835946946058649289785356) (lf 13691543648) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 127557309112518) (lf 136352864600110) (lf 127557309112518) (lf 127557309112518)) (node (lf 7584211023) (lf 1004418177033715754) (lf 7584211023) (lf 7584211023)) (node (lf 3260743) (lf 846774592655032370) (lf 3260743) (lf 3260743)))) (node (node (node (lf 565253) (lf 3416479) (lf 134148203937860) (lf 565253)) (node (lf 1342130966160039946) (lf 13422297104) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 16309182611) (lf 136352864600128) (lf 16309182611) (lf 16309182611)) (node (lf 141303956283625) (lf 111057050501194) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13758603405) (lf 1135014318682636312) (lf 13758603405) (lf 13758603405)) (node (lf 101717107957911) (lf 981868287690801176) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827031) (lf 138552156323936) (lf 1827031) (lf 1827031)) (node (lf 2105535) (lf 666609715228344332) (lf 2105535) (lf 2105535))) (node (node (lf 1253401) (lf 927843788759089210) (lf 1253401) (lf 1253401)) (node (lf 532543) (lf 927853683893977116) (lf 532543) (lf 532543)) (node (lf 66528037642343) (lf 1004403881905946644) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309861) (lf 891803990382641190) (lf 3309861) (lf 3309861))) (node (node (lf 270359) (lf 1117010368419266646) (lf 270359) (lf 270359)) (node (lf 129207314784459) (lf 117655261069358) (lf 129207314784459) (lf 129207314784459)) (node (lf 7986896979) (lf 1004417078058942514) (lf 7986896979) (lf 7986896979)) (node (lf 3260753) (lf 9003056040948131495986) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13355835527) (lf 113260637044803) (lf 13355835527) (lf 13355835527)) (node (lf 129754989936780) (lf 13690994704) (lf 129754989936780) (lf 129754989936780)) (node (lf 65426781003799) (lf 7516979264) (lf 65426781003799) (lf 65426781003799)) (node (lf 8255135803) (lf 6376095832) (lf 8255135803) (lf 8255135803))) (node (node (lf 10035389073414974177288) (lf 89620667432988) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4362543129) (lf 112160387498008) (lf 4362543129) (lf 4362543129)) (node (lf 1892581) (lf 1117010363386036310) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 76971720081420) (lf 8658034785) (lf 8658034785))) (node (node (lf 101715631349909) (lf 113260637044800) (lf 101715631349909) (lf 101715631349909)) (node (lf 1630403) (lf 1116978477548830748) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 1004396186532397094) (lf 7315742763) (lf 7315742763)) (node (lf 3375413) (lf 801734198066298922) (lf 3375413) (lf 3375413))) (node (node (lf 1269903) (lf 138549404860512) (lf 1269903) (lf 1269903)) (node (lf 129756332400842) (lf 927841584031465526) (lf 129756332400842) (lf 129756332400842)) (node (lf 68727597867109) (lf 105015709204536) (lf 68727597867109) (lf 68727597867109)) (node (lf 3178845) (lf 1044936275599589432) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 155655) (lf 3309929) (lf 936852081955340348) (lf 155655)) (node (lf 10805805208) (lf 85764994203664) (lf 10805805208) (lf 10805805208)) (node (lf 8781650092566125297862) (lf 1116992771199860790) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986798679) (lf 111057050353732) (lf 7986798679) (lf 7986798679))) (node (node (lf 1006739467) (lf 10939531280) (lf 1006739467) (lf 1006739467)) (node (lf 1089973376418857106) (lf 702645111196188696) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 67626206978123) (lf 117661166862422) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852565098911132447113276) (lf 765686708007419912) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1946361877) (lf 10939531310) (lf 1946361877) (lf 1946361877)) (node (lf 103916399648939) (lf 85766202310684) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852630117) (lf 891787499385962504) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 7674692292762348781588) (lf 3293449) (lf 3293449))) (node (node (lf 12550627475) (lf 13423108192) (lf 12550627475) (lf 12550627475)) (node (lf 127008023109831) (lf 117653516058670) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639378441600868452) (lf 1044957720237375526) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3506497) (lf 828760192534904882) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335443) (lf 3506547) (lf 108857557303364) (lf 1335443)) (node (lf 1368201) (lf 6442827792) (lf 1368201) (lf 1368201)) (node (lf 14027423944) (lf 112162669199418) (lf 14027423944) (lf 14027423944)) (node (lf 66528306077753) (lf 129757338239044) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15944059559947) (lf 112160387129368) (lf 15944059559947) (lf 15944059559947)) (node (lf 11363716799950966112276) (lf 900819991233216536) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1567320846489067610) (lf 1135020369486250062) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1056863) (lf 936823494653018120) (lf 1056863) (lf 1056863))) (node (node (lf 3691175943) (lf 100066497658934) (lf 3691175943) (lf 3691175943)) (node (lf 8389107771) (lf 109961632284700) (lf 8389107771) (lf 8389107771)) (node (lf 6912794663) (lf 105012756250636) (lf 6912794663) (lf 6912794663)) (node (lf 3490077) (lf 6789203551122010554406) (lf 3490077) (lf 3490077))) (node (node (lf 86322065875085) (lf 138552156643452) (lf 86322065875085) (lf 86322065875085)) (node (lf 127557309112456) (lf 119860458373166) (lf 127557309112456) (lf 127557309112456)) (node (lf 16040911055) (lf 1062942977796333610) (lf 16040911055) (lf 16040911055)) (node (lf 3195211) (lf 891810587452407858) (lf 3195211) (lf 3195211)))) (node (node (node (lf 81373256810629) (lf 3383707) (lf 936859779073704010) (lf 81373256810629)) (node (lf 15771984011) (lf 7516717072) (lf 15771984011) (lf 15771984011)) (node (lf 1720468) (lf 119860458373184) (lf 1720468) (lf 1720468)) (node (lf 9445854497302812360888) (lf 1099000918181838922) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1140973575) (lf 89620667170844) (lf 1140973575) (lf 1140973575)) (node (lf 7010591510958326464662) (lf 1134990677303099416) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555800609) (lf 963883576398102606) (lf 53332555800609) (lf 53332555800609)) (node (lf 2056383) (lf 6936777489418304241676) (lf 2056383) (lf 2056383))) (node (node (lf 48932092846101) (lf 102265520914490) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564859) (lf 112160655933468) (lf 1564859) (lf 1564859)) (node (lf 1621361844068098150) (lf 122605479165972) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3227943) (lf 91265371242534) (lf 3227943) (lf 3227943))) (node (node (lf 221199) (lf 119853210615875) (lf 221199) (lf 221199)) (node (lf 120410416439435) (lf 119854284357678) (lf 120410416439435) (lf 120410416439435)) (node (lf 7718199347) (lf 122607492628530) (lf 7718199347) (lf 7718199347)) (node (lf 3277139) (lf 7748479288848530505784) (lf 3277139) (lf 3277139)))) (node (node (node (lf 7305658333200028598407) (lf 136350381572163) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328850567594819598) (lf 113256140750864) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804116164807) (lf 1135043453861691456) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598971) (lf 129757338239064) (lf 16980598971) (lf 16980598971))) (node (node (lf 1204243) (lf 1116999920441557020) (lf 1204243) (lf 1204243)) (node (lf 12416639129) (lf 8043708241229526974488) (lf 12416639129) (lf 12416639129)) (node (lf 1876131) (lf 9298276025712291807322) (lf 1876131) (lf 1876131)) (node (lf 8657838145) (lf 936825694481678348) (lf 8657838145) (lf 8657838145))) (node (node (lf 720660063086346376) (lf 119857706909760) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 178125514752004) (lf 100062001020974) (lf 178125514752004) (lf 178125514752004)) (node (lf 7181262891) (lf 1004403883113906214) (lf 7181262891) (lf 7181262891)) (node (lf 3408183) (lf 828755795830571050) (lf 3408183) (lf 3408183))) (node (node (lf 1564823) (lf 138549404860528) (lf 1564823) (lf 1564823)) (node (lf 129756131049612) (lf 1135007169977516086) (lf 129756131049612) (lf 129756131049612)) (node (lf 13724936103172250681444) (lf 1099000916973879352) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3318163) (lf 9002902921859335503928) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 1044938474622844988) (lf 1106053)) (node (lf 19596607492) (lf 112160655245328) (lf 19596607492) (lf 19596607492)) (node (lf 8781650092016033906830) (lf 112162668806202) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130791) (lf 115455096930372) (lf 16712130791) (lf 16712130791))) (node (node (lf 5033517067) (lf 138549404860432) (lf 5033517067) (lf 5033517067)) (node (lf 7852204083) (lf 837753097467314200) (lf 7852204083) (lf 7852204083)) (node (lf 104576584825608357357895706) (lf 119860190117978) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719085) (lf 801715506368626696) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537312403) (lf 136350381572142) (lf 10537312403) (lf 10537312403)) (node (lf 138001260109995) (lf 963856087935991836) (lf 138001260109995) (lf 138001260109995)) (node (lf 958565) (lf 945830694914506760) (lf 958565) (lf 958565)) (node (lf 3244301) (lf 936830091722784788) (lf 3244301) (lf 3244301))) (node (node (lf 14698373275) (lf 136352864952440) (lf 14698373275) (lf 14698373275)) (node (lf 7896134315035445444742) (lf 136347495432238) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104127590605) (lf 1098969576328912934) (lf 139104127590605) (lf 139104127590605)) (node (lf 3195205) (lf 8560118010396182773810) (lf 3195205) (lf 3195205)))) (node (node (node (lf 872488965) (lf 3424633) (lf 114355383959620) (lf 872488965)) (node (lf 1515657) (lf 100059853537296) (lf 1515657) (lf 1515657)) (node (lf 12470404365078690807826) (lf 963872581281824826) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 113643749955258445950943320) (lf 1004418178912763974) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1206980094170578948) (lf 963877532842246168) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 30239992635415) (lf 819738702581776408) (lf 30239992635415) (lf 30239992635415)) (node (lf 1567320846287716380) (lf 1117010369023246422) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 974959) (lf 1044909887320522760) (lf 974959) (lf 974959))) (node (node (lf 10268893319) (lf 1116999922186387510) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311901) (lf 1134992876326354972) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257831) (lf 122604942458892) (lf 15638257831) (lf 15638257831)) (node (lf 3440927) (lf 6936804525309719674918) (lf 3440927) (lf 3440927))) (node (node (lf 103914386137229) (lf 113262784675918) (lf 103914386137229) (lf 103914386137229)) (node (lf 12175328519692063694914) (lf 138552156323886) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129722695761) (lf 846774592856358962) (lf 62129722695761) (lf 62129722695761)) (node (lf 3342667) (lf 97862441009202) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4764803079) (lf 3506559) (lf 1062963868517204048) (lf 4764803079)) (node (lf 1400973) (lf 119860189937680) (lf 1400973) (lf 1400973)) (node (lf 1761367) (lf 138552156323904) (lf 1761367) (lf 1761367)) (node (lf 1153058410180968632) (lf 114355585384528) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3154239495) (lf 112161126055964) (lf 3154239495) (lf 3154239495)) (node (lf 9076653868811560468630) (lf 981894680130830360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843877) (lf 1117005965339394126) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 828739301813977100) (lf 1958111) (lf 1958111))) (node (node (lf 84628054144109948558278664) (lf 1116999922454822970) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 96718788228421268288241696) (lf 927827292662120476) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257865) (lf 936830092729516052) (lf 15638257865) (lf 15638257865)) (node (lf 3195179) (lf 1098969576328691750) (lf 3195179) (lf 3195179))) (node (node (lf 778255) (lf 1117012565295038554) (lf 778255) (lf 778255)) (node (lf 8043708269824413548682) (lf 136347495694382) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16443662547) (lf 101161445654584) (lf 16443662547) (lf 16443662547)) (node (lf 3211609) (lf 8707709980683172020280) (lf 3211609) (lf 3211609)))) (node (node (node (lf 9739988966106397196292) (lf 10939121680) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7717969971) (lf 117655261069328) (lf 7717969971) (lf 7717969971)) (node (lf 1108007568553951382) (lf 13691846752) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250171) (lf 129757338239068) (lf 16846250171) (lf 16846250171))) (node (node (lf 10134659219) (lf 102265520603182) (lf 10134659219) (lf 10134659219)) (node (lf 136351858475160) (lf 963853890657894424) (lf 136351858475160) (lf 136351858475160)) (node (lf 1892515) (lf 1135043453861691504) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 765693305077186580) (lf 3187075) (lf 3187075))) (node (node (lf 828750302635262088) (lf 10939662400) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1630279) (lf 102258876825646) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 122606687125542) (lf 16040943819) (lf 16040943819)) (node (lf 3359035) (lf 7674692304856976687146) (lf 3359035) (lf 3359035))) (node (node (lf 8191210140627507527822) (lf 83565970915344) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 61028197556295) (lf 109963377508406) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104933028069) (lf 1004411581171810364) (lf 139104933028069) (lf 139104933028069)) (node (lf 3473761) (lf 936849883469054008) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 891816086486958140) (lf 1597573)) (node (lf 1324087980348203014) (lf 100059182383120) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 62127843434513) (lf 1135009369000771642) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880247) (lf 14965997636) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624254603) (lf 819744752580083736) (lf 13624254603) (lf 13624254603)) (node (lf 7852154901) (lf 927825091356901400) (lf 7852154901) (lf 7852154901)) (node (lf 999919527894007962) (lf 136352864600160) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 9445872513900345131196) (lf 7674674271766769500168) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10537312389) (lf 100066497396790) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150620029082) (lf 1116978477548290076) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443613413) (lf 1062924286098661384) (lf 16443613413) (lf 16443613413)) (node (lf 3457297) (lf 1098959680724041748) (lf 3457297) (lf 3457297))) (node (node (lf 33537050976269) (lf 138551888470140) (lf 33537050976269) (lf 33537050976269)) (node (lf 128107132035271) (lf 117661166649390) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135037413930598604) (lf 93464864260138) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3342661) (lf 7305757427780161077298) (lf 3342661) (lf 3342661)))) (node (node (node (lf 106501) (lf 3187075) (lf 115454627168324) (lf 106501)) (node (lf 127555698213000) (lf 1116992771199516688) (lf 127555698213000) (lf 127555698213000)) (node (lf 16309215443) (lf 117661166649408) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445145505848) (lf 1062958370959122502) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13758472331) (lf 89620399128600) (lf 13758472331) (lf 13758472331)) (node (lf 93696104730989123407855654) (lf 109961363849240) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778331) (lf 1117012568046501978) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 9002947931467330224136) (lf 2105595) (lf 2105595))) (node (node (lf 14429642899) (lf 107214866481210) (lf 14429642899) (lf 14429642899)) (node (lf 16980091067) (lf 109961632546844) (lf 16980091067) (lf 16980091067)) (node (lf 16577781927) (lf 1062926485121916940) (lf 16577781927) (lf 16577781927)) (node (lf 3178789) (lf 7305757421183091310630) (lf 3178789) (lf 3178789))) (node (node (lf 846764701413228684) (lf 117658683703382) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 99740291233317385788735498) (lf 113257214492718) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577380161132188991568) (lf 122607492431922) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3490127) (lf 9002947954557074407474) (lf 3490127) (lf 3490127)))) (node (node (node (lf 10134560903) (lf 10939293742) (lf 1099008059235991640) (lf 10134560903)) (node (lf 1548429) (lf 138551887888400) (lf 1548429) (lf 1548429)) (node (lf 65426915254343) (lf 117654187327552) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389615675) (lf 1044950569250971730) (lf 8389615675) (lf 8389615675))) (node (node (lf 113259295359110) (lf 963859940924637212) (lf 113259295359110) (lf 113259295359110)) (node (lf 8120639543) (lf 1135017067461705752) (lf 8120639543) (lf 8120639543)) (node (lf 876647) (lf 981902372954128470) (lf 876647) (lf 876647)) (node (lf 8658067569) (lf 846753700323491852) (lf 8658067569) (lf 8658067569))) (node (node (lf 84122774184073) (lf 13423370304) (lf 84122774184073) (lf 84122774184073)) (node (lf 565315) (lf 9150566931048665137180) (lf 565315) (lf 565315)) (node (lf 16712016073) (lf 1044916484390510612) (lf 16712016073) (lf 16712016073)) (node (lf 3359023) (lf 9003074048749571244070) (lf 3359023) (lf 3359023))) (node (node (lf 1319055) (lf 10939662432) (lf 1319055) (lf 1319055)) (node (lf 130306155323595) (lf 1135043453861691438) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846315731) (lf 1004413779926663224) (lf 16846315731) (lf 16846315731)) (node (lf 3359067) (lf 936849882932084792) (lf 3359067) (lf 3359067)))) (node (node (node (lf 110511187370119) (lf 13086752784) (lf 110511187370119) (lf 110511187370119)) (node (lf 63225878437907) (lf 138546787385360) (lf 63225878437907) (lf 63225878437907)) (node (lf 53332287348761) (lf 963883583377424462) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727732019293) (lf 630578719186059272) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12013723795) (lf 13423108142) (lf 12013723795) (lf 12013723795)) (node (lf 67624059232299) (lf 9298140881439586730008) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990851) (lf 666607518017028104) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 801722103438393364) (lf 3285391) (lf 3285391))) (node (node (lf 6107144219) (lf 138549404860480) (lf 6107144219) (lf 6107144219)) (node (lf 12027736550504384708614) (lf 981886979388424238) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772246187) (lf 1004413778718703654) (lf 15772246187) (lf 15772246187)) (node (lf 3506491) (lf 891806189405896746) (lf 3506491) (lf 3506491))) (node (node (lf 6509830173) (lf 112160386777104) (lf 6509830173) (lf 6509830173)) (node (lf 100949364644900102929432590) (lf 112162400632886) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135043461982863588) (lf 122608163684412) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3162467) (lf 101161244491832) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 155653) (lf 3178857) (lf 9003056044246666379320) (lf 155653)) (node (lf 6509830161) (lf 83570400100368) (lf 6509830161) (lf 6509830161)) (node (lf 131405532717255) (lf 9150512902146787754038) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147447) (lf 108864469516356) (lf 8121147447) (lf 8121147447))) (node (node (lf 13490135177) (lf 117658683621392) (lf 13490135177) (lf 13490135177)) (node (lf 837769598262853778) (lf 918820096091324440) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794139) (lf 1135020369217814606) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419772) (lf 9002677715489687502856) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7748434236364146507923) (lf 113262784528430) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665770) (lf 1134990677303492632) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7852597349) (lf 105012487815176) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 7674674278363839266836) (lf 3178761) (lf 3178761))) (node (node (lf 10537361547) (lf 117661167542358) (lf 10537361547) (lf 10537361547)) (node (lf 127008023060679) (lf 13422297134) (lf 127008023060679) (lf 127008023060679)) (node (lf 1639371844329750628) (lf 122606687322150) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3408193) (lf 1098971775352111146) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 3482023) (lf 1044938474623008828) (lf 1204363)) (node (lf 15503515783) (lf 113254932529168) (lf 15503515783) (lf 15503515783)) (node (lf 114912791199944) (lf 963882482926272570) (lf 114912791199944) (lf 114912791199944)) (node (lf 2039929) (lf 127558314950724) (lf 2039929) (lf 2039929))) (node (node (lf 13624500363) (lf 109962102767640) (lf 13624500363) (lf 13624500363)) (node (lf 499733) (lf 1116976278525034520) (lf 499733) (lf 499733)) (node (lf 53332555816989) (lf 981897982155374670) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056891) (lf 846751502910849032) (lf 1056891) (lf 1056891))) (node (node (lf 3691192343) (lf 963870386754863158) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026781) (lf 918836589034422300) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274535) (lf 828739303625916428) (lf 7047274535) (lf 7047274535)) (node (lf 3490073) (lf 6936741474914936373286) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736280084) (lf 13691805792) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 114362699792520) (lf 138551887888430) (lf 114362699792520) (lf 114362699792520)) (node (lf 7584210991) (lf 122606955724842) (lf 7584210991) (lf 7584210991)) (node (lf 3293511) (lf 8560136024794692288562) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9463472261) (lf 3506557) (lf 1062977062656868420) (lf 9463472261)) (node (lf 1342130966965346314) (lf 13690732560) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 8929206034056095482002) (lf 138551887888448) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956283577) (lf 122609103241290) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 918820095354028164) (lf 89620667023388) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135802102669491) (lf 83569326686232) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827023) (lf 136353133035632) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 7674512144379207122956) (lf 2056439) (lf 2056439))) (node (node (lf 48929945346057) (lf 963872585778118714) (lf 48929945346057) (lf 48929945346057)) (node (lf 516155) (lf 963882480913006620) (lf 516155) (lf 516155)) (node (lf 66528037642341) (lf 1004406080929234964) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326245) (lf 909818389160558630) (lf 3326245) (lf 3326245))) (node (node (lf 270351) (lf 1135024764781297750) (lf 270351) (lf 270351)) (node (lf 120410282221707) (lf 1117010363385823278) (lf 120410282221707) (lf 120410282221707)) (node (lf 7986896947) (lf 1004418177570586674) (lf 7986896947) (lf 7986896947)) (node (lf 3162451) (lf 846777889579302968) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208417415) (lf 119857706909763) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 13691125776) (lf 25841409253391) (lf 25841409253391)) (node (lf 103366625961301253300994070) (lf 136347495694400) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980599027) (lf 14966030424) (lf 16980599027) (lf 16980599027))) (node (node (lf 10035389081661512728588) (lf 107212853477404) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 8120705081) (lf 1117004867975446552) (lf 8120705081) (lf 8120705081)) (node (lf 1925349) (lf 119854284406874) (lf 1925349) (lf 1925349)) (node (lf 8658034753) (lf 1044912086343778316) (lf 8658034753) (lf 8658034753))) (node (node (lf 101715094446217) (lf 113262784528448) (lf 101715094446217) (lf 101715094446217)) (node (lf 1663171) (lf 1134992876326748188) (lf 1663171) (lf 1663171)) (node (lf 7449960523) (lf 860285396503117862) (lf 7449960523) (lf 7449960523)) (node (lf 3391797) (lf 8560090984400371990570) (lf 3391797) (lf 3391797))) (node (node (lf 1564827) (lf 138551552344160) (lf 1564827) (lf 1564827)) (node (lf 114362968260748) (lf 100062001102902) (lf 114362968260748) (lf 114362968260748)) (node (lf 8389599349) (lf 101161445818424) (lf 8389599349) (lf 8389599349)) (node (lf 3244381) (lf 1062950674377506872) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 548871) (lf 3342697) (lf 945859281344299068) (lf 548871)) (node (lf 1368227) (lf 837755296490422288) (lf 1368227) (lf 1368227)) (node (lf 8191291231262545068174) (lf 1116992771199991862) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7986798647) (lf 122609103093828) (lf 7986798647) (lf 7986798647))) (node (node (lf 2885787659) (lf 13087014928) (lf 2885787659) (lf 2885787659)) (node (lf 8929061901273685835922) (lf 9150287705672744402968) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398212635) (lf 1117010368754810966) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792886373586534460) (lf 6789203534629336137736) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10182728842672787832836) (lf 6442999854) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916399648923) (lf 109961632137244) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315693637) (lf 1004411577682149384) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 846758099712180244) (lf 3326217) (lf 3326217))) (node (node (lf 14698111123) (lf 13423370336) (lf 14698111123) (lf 14698111123)) (node (lf 127007486173319) (lf 119852807749678) (lf 127007486173319) (lf 127007486173319)) (node (lf 139104127639757) (lf 1062940778773078054) (lf 139104127639757) (lf 139104127639757)) (node (lf 3522881) (lf 7674674294856513683506) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 3277173) (lf 936859778536783940) (lf 1597587)) (node (lf 1908903) (lf 7516569616) (lf 1908903) (lf 1908903)) (node (lf 1728595) (lf 1117004870257147962) (lf 1728595) (lf 1728595)) (node (lf 66528305946681) (lf 134153237332036) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 15944059559941) (lf 112163273506840) (lf 15944059559941) (lf 15944059559941)) (node (lf 1499191) (lf 918834389742698520) (lf 1499191) (lf 1499191)) (node (lf 1567305453124927516) (lf 981902380201885782) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1007735) (lf 945830694041976840) (lf 1007735) (lf 1007735))) (node (node (lf 5838659591) (lf 107214598307894) (lf 5838659591) (lf 5838659591)) (node (lf 68723570860061) (lf 112160655540252) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040927463) (lf 76972189843468) (lf 16040927463) (lf 16040927463)) (node (lf 3522845) (lf 6936777503711955402790) (lf 3522845) (lf 3522845))) (node (node (lf 103914386186389) (lf 138552156905596) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663051) (lf 13690994734) (lf 1663051) (lf 1663051)) (node (lf 131407344877774) (lf 1062972119015325738) (lf 131407344877774) (lf 131407344877774)) (node (lf 3244363) (lf 909824986230325298) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1105927) (lf 3408255) (lf 111056849141834) (lf 1105927)) (node (lf 129205167022219) (lf 136347495432208) (lf 129205167022219) (lf 129205167022219)) (node (lf 16376283284) (lf 13690994752) (lf 16376283284) (lf 16376283284)) (node (lf 1153058410315284664) (lf 945870277333106768) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3154255887) (lf 107212853215260) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651925158) (lf 112163609051160) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106390194929471084095537184) (lf 9150548944137946316878) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023663) (lf 801717704049704972) (lf 2023663) (lf 2023663))) (node (node (lf 48930482233353) (lf 107214866743354) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564855) (lf 1117004868243882012) (lf 1564855) (lf 1564855)) (node (lf 1621361844068098148) (lf 891794096455729172) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3309863) (lf 91265639677990) (lf 3309863) (lf 3309863))) (node (node (lf 778267) (lf 119859854442586) (lf 778267) (lf 778267)) (node (lf 129206509461643) (lf 1117012562409111598) (lf 129206509461643) (lf 129206509461643)) (node (lf 111830139851395719213236274) (lf 1062972119552196658) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3359063) (lf 846777890921480248) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122313) (lf 89620398407696) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 1117005965339246608) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 113263389507662) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315739) (lf 134155384815704) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422724115) (lf 1134996726765027356) (lf 3422724115) (lf 3422724115)) (node (lf 16711622839) (lf 927825092565123096) (lf 16711622839) (lf 16711622839)) (node (lf 1925351) (lf 136347495825504) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 1098955282677694476) (lf 17249050873) (lf 17249050873))) (node (node (lf 828750302635278484) (lf 119859854393408) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1459221259480481796) (lf 100063074762798) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040960235) (lf 860290894061338662) (lf 16040960235) (lf 16040960235)) (node (lf 3424567) (lf 8560118005998136262698) (lf 3424567) (lf 3424567))) (node (node (lf 1826967) (lf 138551552344176) (lf 1826967) (lf 1826967)) (node (lf 129756332400780) (lf 112163609296950) (lf 129756332400780) (lf 129756332400780)) (node (lf 139104933028083) (lf 105015977476156) (lf 139104933028083) (lf 139104933028083)) (node (lf 3375457) (lf 909828285704781880) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3260781) (lf 1062952873400762428) (lf 1138821)) (node (lf 1368103) (lf 85768349646864) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 963872580610555962) (lf 1712209) (lf 1712209)) (node (lf 16712130775) (lf 122609640030276) (lf 16712130775) (lf 16712130775))) (node (node (lf 9597722763) (lf 138551552344080) (lf 9597722763) (lf 9597722763)) (node (lf 499763) (lf 83567179055128) (lf 499763) (lf 499763)) (node (lf 138003407855819) (lf 1117012567778066522) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719037) (lf 9002812823478508863496) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 86321931657349) (lf 136352529055790) (lf 86321931657349) (lf 86321931657349)) (node (lf 138001260109979) (lf 981870486713909276) (lf 138001260109979) (lf 138001260109979)) (node (lf 827461) (lf 74773166784520) (lf 827461) (lf 827461)) (node (lf 3293453) (lf 81369766592532) (lf 3293453) (lf 3293453))) (node (node (lf 8043618171440365453450) (lf 136352865214584) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486430125394151096454) (lf 138546787123246) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980484325) (lf 1099000915765919782) (lf 16980484325) (lf 16980484325)) (node (lf 3227973) (lf 8707691962986127622194) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1044949469739221060) (lf 1409359877)) (node (lf 1908921) (lf 109963377033232) (lf 1908921) (lf 1908921)) (node (lf 12470512451469747699730) (lf 1135009369001033786) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 113643749955258445950943288) (lf 108858027245638) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1206980094371930116) (lf 981891931351760920) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 65424633258023) (lf 9150404799263056248856) (lf 65424633258023) (lf 65424633258023)) (node (lf 1567320846489067548) (lf 1135024767532761174) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 974943) (lf 1062924286098440200) (lf 974943) (lf 974943))) (node (node (lf 12282175639) (lf 1135007172595253302) (lf 12282175639) (lf 12282175639)) (node (lf 8389107741) (lf 112163609083932) (lf 8389107741) (lf 8389107741)) (node (lf 16040911047) (lf 76972190040076) (lf 16040911047) (lf 16040911047)) (node (lf 3473695) (lf 828753595465138214) (lf 3473695) (lf 3473695))) (node (node (lf 6936696433977169445004) (lf 113260637323342) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12175256455500754599946) (lf 963883575726948398) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13577312605488510992464) (lf 1004406082942500914) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3359055) (lf 97862709444658) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617434119) (lf 3539327) (lf 115454895652946) (lf 2617434119)) (node (lf 1941675) (lf 13422559248) (lf 1941675) (lf 1941675)) (node (lf 48934106587207) (lf 113256140750912) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056315) (lf 1062963868517261392) (lf 2056315) (lf 2056315))) (node (node (lf 5301985295) (lf 112160655564828) (lf 5301985295) (lf 5301985295)) (node (lf 1515577) (lf 109961364111384) (lf 1515577) (lf 1515577)) (node (lf 876645) (lf 1135020364117311566) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 7674674273965792755724) (lf 1958079) (lf 1958079))) (node (node (lf 84628054252200188107210772) (lf 1135009371618508858) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11806492703664705601568) (lf 9150512887853136592924) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136904835899593) (lf 122605479329812) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244331) (lf 936839987864404006) (lf 3244331) (lf 3244331))) (node (node (lf 86441664369572614215221262) (lf 1117012567442522202) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634004080183119200394) (lf 138546787385390) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443662515) (lf 122607895085112) (lf 16443662515) (lf 16443662515)) (node (lf 3227993) (lf 9002857885863061717048) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1188959098322862084) (lf 100066497314832) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7718002739) (lf 1117010363385823248) (lf 7718002739) (lf 7718002739)) (node (lf 1108007568553853078) (lf 13691846768) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846119099) (lf 134155384815708) (lf 16846119099) (lf 16846119099))) (node (node (lf 10403094675) (lf 10939269166) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 981868288093667352) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 105015709261880) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 6789203541226405904404) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 13087146048) (lf 1269787) (lf 1269787)) (node (lf 12027736550504854511682) (lf 109963645501486) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943787) (lf 1004411579695415334) (lf 16040943787) (lf 16040943787)) (node (lf 3391803) (lf 8560136020396645777450) (lf 3391803) (lf 3391803))) (node (node (lf 2214830105) (lf 819738698689216528) (lf 2214830105) (lf 2214830105)) (node (lf 43435743043599) (lf 1117002670965456950) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980582645) (lf 909830485197799484) (lf 16980582645) (lf 16980582645)) (node (lf 3490145) (lf 8707800052675719594040) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 909830484996472892) (lf 1138823)) (node (lf 1324114368627269638) (lf 102258474074128) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 62128917192721) (lf 109963645812794) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577781975) (lf 6376095812) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476787339) (lf 878301993096364056) (lf 11476787339) (lf 11476787339)) (node (lf 499769) (lf 963853888912736280) (lf 499769) (lf 499769)) (node (lf 1126021967331868826) (lf 138551887888480) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153060609606975676) (lf 9002839845076273135624) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 702645114753925252) (lf 107214598045750) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9224227824150619963546) (lf 1134992876326207516) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 134156258181349) (lf 1099000913752653832) (lf 134156258181349) (lf 134156258181349)) (node (lf 3490065) (lf 936830092259754004) (lf 3490065) (lf 3490065))) (node (node (lf 51129237020685) (lf 117661435715670) (lf 51129237020685) (lf 51129237020685)) (node (lf 114912455614601) (lf 119860189937710) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 122606955561002) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 7453331380370105925682) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 1044950569250865220) (lf 4630618117)) (node (lf 1400875) (lf 102258876825616) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 119860189937728) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955257345633878072) (lf 1099000917913403462) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10537246853) (lf 1116982327987077144) (lf 10537246853) (lf 10537246853)) (node (lf 93696104730989123407855638) (lf 112160387104792) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778327) (lf 1135026966556016730) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 1098953083654438920) (lf 2105591) (lf 2105591))) (node (node (lf 12282159239) (lf 109964250529850) (lf 12282159239) (lf 12282159239)) (node (lf 139100906021021) (lf 109961632677916) (lf 139100906021021) (lf 139100906021021)) (node (lf 15503777959) (lf 1099000914021089292) (lf 15503777959) (lf 15503777959)) (node (lf 3195173) (lf 7674692302657953431590) (lf 3195173) (lf 3195173))) (node (node (lf 846763051944411276) (lf 117660831187030) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 120410416455883) (lf 1117005965339246638) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990771) (lf 1004411580500721714) (lf 1990771) (lf 1990771)) (node (lf 3539279) (lf 1062947375842787378) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11208302727) (lf 100066497421366) (lf 9003074085033454960744) (lf 11208302727)) (node (lf 1941693) (lf 113263388508176) (lf 1941693) (lf 1941693)) (node (lf 48934106488855) (lf 1117010363385823296) (lf 48934106488855) (lf 48934106488855)) (node (lf 8255332443) (lf 1062964968028889170) (lf 8255332443) (lf 8255332443))) (node (node (lf 44531361882121) (lf 963877533110681628) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953558553) (lf 963882480644571160) (lf 35737953558553) (lf 35737953558553)) (node (lf 843843) (lf 9150566962934502342742) (lf 843843) (lf 843843)) (node (lf 8658067553) (lf 7674692288364302270476) (lf 8658067553) (lf 8658067553))) (node (node (lf 101715094462613) (lf 13691543616) (lf 101715094462613) (lf 101715094462613)) (node (lf 581699) (lf 85769423945756) (lf 581699) (lf 581699)) (node (lf 1117020816129425608) (lf 1062930883168428052) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457327) (lf 6789203553321033809962) (lf 3457327) (lf 3457327))) (node (node (lf 1564833) (lf 13087146080) (lf 1564833) (lf 1564833)) (node (lf 114912724082829) (lf 837769590544482358) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846315699) (lf 936849883938816056) (lf 16846315699) (lf 16846315699)) (node (lf 3391835) (lf 945857082321043512) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13490004103) (lf 13423108112) (lf 13490004103) (lf 13490004103)) (node (lf 102816619585683) (lf 136347495825424) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426882073) (lf 981897981886939214) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727329366109) (lf 6567707497755597504520) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161207443) (lf 13423370286) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 83570400690200) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990819) (lf 860278797419986952) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 8560090972305744085012) (lf 3293443) (lf 3293443))) (node (node (lf 3959644179) (lf 138551552344128) (lf 3959644179) (lf 3959644179)) (node (lf 98531217821735768159698950) (lf 102261024309294) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224444023324234301610) (lf 936839988334166054) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522875) (lf 936842186350690346) (lf 3522875) (lf 3522875))) (node (node (lf 2214797329) (lf 927825091356721168) (lf 2214797329) (lf 2214797329)) (node (lf 114912858300615) (lf 112162400763958) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023543) (lf 103360469106748) (lf 2023543) (lf 2023543)) (node (lf 3195235) (lf 1044936275599753272) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 548869) (lf 3211625) (lf 9003074058645175894072) (lf 548869)) (node (lf 6510092321) (lf 1116976278524854288) (lf 6510092321) (lf 6510092321)) (node (lf 113813078204559) (lf 9150566945342316298294) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986896983) (lf 108858027065412) (lf 7986896983) (lf 7986896983))) (node (node (lf 900803497552822404) (lf 119857706909712) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1089973376620322978) (lf 7895909108658213191704) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398278219) (lf 981902379933450326) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 747672309497905160) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1220629) (lf 117658683621422) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 819740897712652316) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258181) (lf 74773166587912) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 9002839851673342902292) (lf 3211529) (lf 3211529))) (node (node (lf 12550643867) (lf 119860190535770) (lf 12550643867) (lf 12550643867)) (node (lf 118210990497927) (lf 13690732590) (lf 118210990497927) (lf 118210990497927)) (node (lf 1639378441600868458) (lf 1044940128051331110) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3440961) (lf 9003056036550084984874) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 3506545) (lf 1098981670956761148) (lf 1335435)) (node (lf 1035927981061849222) (lf 117653515911184) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027440332) (lf 981896881435787322) (lf 14027440332) (lf 14027440332)) (node (lf 66528440295513) (lf 129755190755396) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 7453250302387237781643) (lf 109964250251288) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 958525) (lf 1134990677302951960) (lf 958525) (lf 958525)) (node (lf 68725718605853) (lf 113263388655694) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 891787497708224520) (lf 1056887) (lf 1056887))) (node (node (lf 5838675991) (lf 963877534855512118) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311931) (lf 837755299040804892) (lf 68723839311931) (lf 68723839311931)) (node (lf 7986798663) (lf 1004403881369075724) (lf 7986798663) (lf 7986798663)) (node (lf 3375389) (lf 765703200681836582) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663781805736280076) (lf 13691543664) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127556839325832) (lf 113263388508206) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449731119) (lf 93464864456746) (lf 7449731119) (lf 7449731119)) (node (lf 3342663) (lf 8707709977384637136946) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000343173) (lf 3539325) (lf 1099005860212703300) (lf 10000343173)) (node (lf 12550758539) (lf 113254932676624) (lf 12550758539) (lf 12550758539)) (node (lf 16443400341) (lf 113263388508224) (lf 16443400341) (lf 16443400341)) (node (lf 136905641238713) (lf 1062960569982378058) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1171471) (lf 819744752848519196) (lf 1171471) (lf 1171471)) (node (lf 100617327796375) (lf 83570400428056) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555800657) (lf 138552156323952) (lf 53332555800657) (lf 53332555800657)) (node (lf 2056431) (lf 747674508521160716) (lf 2056431) (lf 2056431))) (node (node (lf 31337759285257) (lf 963877535123947578) (lf 31337759285257) (lf 31337759285257)) (node (lf 516151) (lf 981896879422521372) (lf 516151) (lf 516151)) (node (lf 1621357445551800420) (lf 105013293121556) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3162407) (lf 936839987327434790) (lf 3162407) (lf 3162407))) (node (node (lf 778273) (lf 1135024766928781398) (lf 778273) (lf 778273)) (node (lf 129206375243915) (lf 1135024762163740718) (lf 129206375243915) (lf 129206375243915)) (node (lf 8255332435) (lf 122607492595762) (lf 8255332435) (lf 8255332435)) (node (lf 3195219) (lf 7305757431078695960632) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355901063) (lf 10939531331) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810471) (lf 136353133035536) (lf 61026049810471) (lf 61026049810471)) (node (lf 103367511432038939215151126) (lf 138546787385408) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599019) (lf 127550328922200) (lf 16980599019) (lf 16980599019))) (node (node (lf 10035389081661512728584) (lf 89620667564060) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 8120639513) (lf 1135019266484961304) (lf 8120639513) (lf 8120639513)) (node (lf 1990885) (lf 1117012562409160794) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 1098955282677530636) (lf 8657969249) (lf 8657969249))) (node (node (lf 101715631349897) (lf 117658683621440) (lf 101715631349897) (lf 101715631349897)) (node (lf 1728707) (lf 9298275991627431346204) (lf 1728707) (lf 1728707)) (node (lf 8255266891) (lf 1004400584578973734) (lf 8255266891) (lf 8255266891)) (node (lf 3424565) (lf 6936804527508742930474) (lf 3424565) (lf 3424565))) (node (node (lf 1826971) (lf 136350381572208) (lf 1826971) (lf 1826971)) (node (lf 1062963875027697804) (lf 100063074844726) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8121131109) (lf 122607895248952) (lf 8121131109) (lf 8121131109)) (node (lf 3277149) (lf 1098979471933341752) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 155659) (lf 3178861) (lf 103359999148092) (lf 155659)) (node (lf 1400995) (lf 85766202163216) (lf 1400995) (lf 1400995)) (node (lf 8781650092566125297806) (lf 9298276005921082507318) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986667575) (lf 114355585286212) (lf 7986667575) (lf 7986667575))) (node (node (lf 5033271307) (lf 10939662352) (lf 5033271307) (lf 5033271307)) (node (lf 466995) (lf 9297861658262689251352) (lf 466995) (lf 466995)) (node (lf 67626072694859) (lf 1135024767264325718) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245805) (lf 6936777487219280986120) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 86321931657363) (lf 13087014958) (lf 86321931657363) (lf 86321931657363)) (node (lf 138001394393267) (lf 112160655392796) (lf 138001394393267) (lf 138001394393267)) (node (lf 893029) (lf 909801897895477256) (lf 893029) (lf 893029)) (node (lf 3178765) (lf 846758099980615700) (lf 3178765) (lf 3178765))) (node (node (lf 12550627467) (lf 13423108208) (lf 12550627467) (lf 12550627467)) (node (lf 127008023044231) (lf 6442975278) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980484331) (lf 1062972118746890278) (lf 16980484331) (lf 16980484331)) (node (lf 3547567) (lf 828760193877082162) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 111056580591684) (lf 7158066364012550996100)) (node (lf 12416508041) (lf 136347495284752) (lf 12416508041) (lf 12416508041)) (node (lf 63227757748243) (lf 1135019268766662714) (lf 63227757748243) (lf 63227757748243)) (node (lf 70926621024345) (lf 134148203995204) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1206973497100812292) (lf 927848735823216664) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 31339772796967) (lf 7600878297068635340824) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839492374438441861148) (lf 117661435166806) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1007727) (lf 74772696825864) (lf 1007727) (lf 1007727))) (node (node (lf 5838921751) (lf 100066497790006) (lf 5838921751) (lf 5838921751)) (node (lf 4362575901) (lf 981870486714056732) (lf 4362575901) (lf 4362575901)) (node (lf 16577798375) (lf 122604942295052) (lf 16577798375) (lf 16577798375)) (node (lf 3359007) (lf 801731997700866086) (lf 3359007) (lf 3359007))) (node (node (lf 88521223348365) (lf 963883583041880142) (lf 88521223348365) (lf 88521223348365)) (node (lf 58829979639883) (lf 13691125806) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856946281) (lf 1099000916034355242) (lf 62129856946281) (lf 62129856946281)) (node (lf 3260747) (lf 936846584397201458) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1543577607) (lf 3441023) (lf 1098989367538155594) (lf 1543577607)) (node (lf 1053944578863022218) (lf 13691846672) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16376283284) (lf 13691125824) (lf 16376283284) (lf 16376283284)) (node (lf 1121531563521933496) (lf 1004418179583852624) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5301739535) (lf 109962102800412) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651925142) (lf 927851484602286104) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106390194929471084095471648) (lf 981897974907617358) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023647) (lf 801717705391882252) (lf 2023647) (lf 2023647))) (node (node (lf 48932092846089) (lf 102265521045562) (lf 48932092846089) (lf 48932092846089)) (node (lf 11806208975238779568160) (lf 1135019266753396764) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136904835915977) (lf 1004411578487455764) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326247) (lf 1044926379994939430) (lf 3326247) (lf 3326247))) (node (node (lf 188431) (lf 119857707090010) (lf 188431) (lf 188431)) (node (lf 129207314768011) (lf 1135026961187029038) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577896691) (lf 846777891391242296) (lf 16577896691) (lf 16577896691)) (node (lf 3424599) (lf 846777891189915704) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13745036271623) (lf 89620666875920) (lf 13745036271623) (lf 13745036271623)) (node (lf 3959873587) (lf 1135020364117164048) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568553951430) (lf 117661436018774) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315707) (lf 127550328922204) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570207763) (lf 1135014318951071772) (lf 5570207763) (lf 5570207763)) (node (lf 136901614297241) (lf 927825093638864920) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990887) (lf 138546787516512) (lf 1990887) (lf 1990887)) (node (lf 17249042680) (lf 9003056020057410568204) (lf 17249042680) (lf 17249042680))) (node (node (lf 828746454143238280) (lf 10939531328) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1459221259480481796) (lf 1116992771199516718) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846266603) (lf 105014501081126) (lf 16846266603) (lf 16846266603)) (node (lf 3506487) (lf 9002839863767970807850) (lf 3506487) (lf 3506487))) (node (node (lf 1564815) (lf 1135043456478969976) (lf 1564815) (lf 1564815)) (node (lf 1695823) (lf 963880283634581558) (lf 1695823) (lf 1695823)) (node (lf 16712114419) (lf 103360468910140) (lf 16712114419) (lf 16712114419)) (node (lf 3408225) (lf 8560199078488010473528) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 1098981670956597308) (lf 1204357)) (node (lf 30239724199943) (lf 85769423388688) (lf 30239724199943) (lf 30239724199943)) (node (lf 62128917192783) (lf 102261024358458) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712130743) (lf 12818513988) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403029131) (lf 89620398587928) (lf 10403029131) (lf 10403029131)) (node (lf 417813) (lf 109961363701784) (lf 417813) (lf 417813)) (node (lf 120410684874907) (lf 1135026966287581274) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664527037) (lf 6936804508817045258248) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10537345173) (lf 138549404860462) (lf 10537345173) (lf 10537345173)) (node (lf 7010609527555859234970) (lf 85768349794332) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15906709733) (lf 1044940126038065160) (lf 15906709733) (lf 15906709733)) (node (lf 3326221) (lf 1044916484390289428) (lf 3326221) (lf 3326221))) (node (node (lf 1286173) (lf 138551888207996) (lf 1286173) (lf 1286173)) (node (lf 8486466154191170060422) (lf 13691846702) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676941) (lf 1004400584847409194) (lf 15906676941) (lf 15906676941)) (node (lf 3260741) (lf 9002839868166017318962) (lf 3260741) (lf 3260741)))) (node (node (node (lf 73733) (lf 3506553) (lf 1062963868517138500) (lf 73733)) (node (lf 1908873) (lf 112162400288784) (lf 1908873) (lf 1908873)) (node (lf 12470512453668770955282) (lf 13691846720) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 113643749955258445950812216) (lf 122608834805830) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537246859) (lf 89620398997528) (lf 10537246859) (lf 10537246859)) (node (lf 65424633159703) (lf 837753097870065688) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 119860458422362) (lf 1826911) (lf 1826911)) (node (lf 909407) (lf 1098953083654275080) (lf 909407) (lf 909407))) (node (node (lf 14429659287) (lf 1135014320695902262) (lf 14429659287) (lf 14429659287)) (node (lf 11658900736126696767516) (lf 963880281889751068) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16040911015) (lf 1044912086343999500) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 9002839861568947552294) (lf 3490079) (lf 3490079))) (node (node (lf 720662262378037388) (lf 1117005970372755534) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12175328513094792527882) (lf 981897974504865838) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13577380161132323242064) (lf 105015306387506) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3408207) (lf 1044932977064706098) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4765048839) (lf 10939293712) (lf 129749620588632) (lf 4765048839)) (node (lf 12684976269) (lf 13422690320) (lf 12684976269) (lf 12684976269)) (node (lf 65426915254355) (lf 113257214492736) (lf 65426915254355) (lf 65426915254355)) (node (lf 8389615731) (lf 115455097012306) (lf 8389615731) (lf 8389615731))) (node (node (lf 13892706443) (lf 112163273539612) (lf 13892706443) (lf 13892706443)) (node (lf 4362543159) (lf 109961364242456) (lf 4362543159) (lf 4362543159)) (node (lf 942181) (lf 1117005965339525198) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 828739303156154380) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 84628054252200188107210760) (lf 1135014320964337722) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11806492703664705568800) (lf 963856088607408156) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712016101) (lf 81370236551188) (lf 16712016101) (lf 16712016101)) (node (lf 3309867) (lf 1098969576328855590) (lf 3309867) (lf 3309867))) (node (node (lf 1319067) (lf 1135026963804553306) (lf 1319067) (lf 1319067)) (node (lf 8634058123378647646346) (lf 136347495825454) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577880275) (lf 891813887665029176) (lf 16577880275) (lf 16577880275)) (node (lf 3277145) (lf 891813885987291192) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1188963496369373188) (lf 102265520603152) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 7717937171) (lf 7516979216) (lf 7717937171) (lf 7717937171)) (node (lf 9076798001593970114710) (lf 136353133691000) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 1062977062656868447) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013707411) (lf 4496818222) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 981868289167409176) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925315) (lf 14965833791) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 801722102096216084) (lf 3219847) (lf 3219847))) (node (node (lf 1946378259) (lf 136350381572160) (lf 1946378259) (lf 1946378259)) (node (lf 12027664488512300269574) (lf 112162668757038) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250187) (lf 909832139229970470) (lf 16846250187) (lf 16846250187)) (node (lf 3440955) (lf 8707709972986590625834) (lf 3440955) (lf 3440955))) (node (node (lf 2214830097) (lf 83567178874896) (lf 2214830097) (lf 2214830097)) (node (lf 100948774286038799349235726) (lf 1135017069474971702) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16712114405) (lf 936852082962071612) (lf 16712114405) (lf 16712114405)) (node (lf 3514795) (lf 9002947957855609290808) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 936852082760745020) (lf 1204359)) (node (lf 1324114369164140550) (lf 4295344144) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1513271053890756686) (lf 109963645943866) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16577781943) (lf 14966030404) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624270987) (lf 878304192119652376) (lf 13624270987) (lf 13624270987)) (node (lf 466965) (lf 981868287690653720) (lf 466965) (lf 466965)) (node (lf 1126021967331803290) (lf 136352864600176) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153060609606910140) (lf 846751501300236296) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1237015) (lf 109963377926198) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 918834390011133980) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 860278797688422412) (lf 1892455) (lf 1892455)) (node (lf 3522833) (lf 936830092528189460) (lf 3522833) (lf 3522833))) (node (node (lf 51131384569877) (lf 119860458971226) (lf 51131384569877) (lf 51131384569877)) (node (lf 128106595147913) (lf 13422559278) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584211051) (lf 1004413778987139114) (lf 7584211051) (lf 7584211051)) (node (lf 3211591) (lf 7674692309255023198258) (lf 3211591) (lf 3211591)))) (node (node (node (lf 172037) (lf 3375485) (lf 6174736452) (lf 172037)) (node (lf 32438747488267) (lf 109963645501456) (lf 32438747488267) (lf 32438747488267)) (node (lf 16309248211) (lf 13422559296) (lf 16309248211) (lf 16309248211)) (node (lf 136905775554793) (lf 936859779543466058) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 112710479093893) (lf 1116999920173121560) (lf 112710479093893) (lf 112710479093893)) (node (lf 93696104730989123407757334) (lf 927825091357048856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778319) (lf 13691125856) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 9003056017858387312648) (lf 2105583) (lf 2105583))) (node (node (lf 14429642887) (lf 112162669617210) (lf 14429642887) (lf 14429642887)) (node (lf 16980091037) (lf 1117002669220626460) (lf 16980091037) (lf 16980091037)) (node (lf 9076870068535266164902) (lf 860278798225293332) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227941) (lf 8707709970787567370278) (lf 3227941) (lf 3227941))) (node (node (lf 846764701413179532) (lf 117658683834454) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 129206509478091) (lf 1135020364117164078) (lf 129206509478091) (lf 129206509478091)) (node (lf 7852679251) (lf 1004413779524010034) (lf 7852679251) (lf 7852679251)) (node (lf 3211601) (lf 1098976173398622258) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13355786375) (lf 10939293760) (lf 13355786375) (lf 13355786375)) (node (lf 1941645) (lf 117661435084816) (lf 1941645) (lf 1941645)) (node (lf 65426915254295) (lf 1135024762163740736) (lf 65426915254295) (lf 65426915254295)) (node (lf 8255332411) (lf 1062972121699680338) (lf 8255332411) (lf 8255332411))) (node (node (lf 10035172900632860393480) (lf 981874339434151964) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524816023607) (lf 981896879154085912) (lf 66524816023607) (lf 66524816023607)) (node (lf 942187) (lf 117655261151318) (lf 942187) (lf 942187)) (node (lf 8658067521) (lf 846753701934104588) (lf 8658067521) (lf 8658067521))) (node (node (lf 101715094462601) (lf 13690757184) (lf 101715094462601) (lf 101715094462601)) (node (lf 614467) (lf 1116978477548699676) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 1062972117538930708) (lf 1925227) (lf 1925227)) (node (lf 3506479) (lf 6936777505910978658346) (lf 3506479) (lf 3506479))) (node (node (lf 1826977) (lf 136350381572192) (lf 1826977) (lf 1826977)) (node (lf 130305886871693) (lf 109963377115190) (lf 130305886871693) (lf 130305886871693)) (node (lf 16309182643) (lf 1004418177973239864) (lf 16309182643) (lf 16309182643)) (node (lf 3490139) (lf 101160975892536) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10268778629) (lf 13423370256) (lf 10268778629) (lf 10268778629)) (node (lf 133603213631667) (lf 138546787516432) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526963769369) (lf 113263120220238) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727329235005) (lf 6936642379230459625480) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12013756563) (lf 13691543598) (lf 12013756563) (lf 12013756563)) (node (lf 67623924949035) (lf 1116976278525444120) (lf 67623924949035) (lf 67623924949035)) (node (lf 8929278100447367282850) (lf 1004393985495842824) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 9002812830075578630164) (lf 3318163) (lf 3318163))) (node (node (lf 3959644171) (lf 113263120769102) (lf 3959644171) (lf 3959644171)) (node (lf 118211393167559) (lf 102262098051118) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941613) (lf 1004417077253636134) (lf 1941613) (lf 1941613)) (node (lf 3277117) (lf 945849385739649066) (lf 3277117) (lf 3277117))) (node (node (lf 4362346521) (lf 963853888912556048) (lf 4362346521) (lf 4362346521)) (node (lf 131405666967755) (lf 1117004869988712502) (lf 131405666967755) (lf 131405666967755)) (node (lf 8121147507) (lf 1044938474623066172) (lf 8121147507) (lf 8121147507)) (node (lf 3228003) (lf 1062950674377670712) (lf 3228003) (lf 3228003)))))))
set_option maxRecDepth 524288 in
private def p31128 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf661b283d887a70d941e943d186ca0f4255ac21115691036262840c881713142054411898a1042166c34d05990b461a682d085a70d34169431f86960c7a18cc34b06310c5e1a58316844f0834113428584220a12144c211051111161b38444872f0d8c1cb4477898611da23ac4c308e911ce261847285970d3416542cf869a0b3a146c21105190a1e108828685170844145424f841e093a1ccc36307310e561b1839487230d8c1c8439386c60e4a1eac36507a90f5e1b283d688df130c2374471898611c2250c4c109411276260849c8937130424d449f8982127a8adc36322b545661779158a167130c85941bf842206fa85fc34d217d45b628c85faa2d705548b4c7f10e4720d43915167822e05aa398c73103a945960208370a2c713bc2fd47d18fee1f423b6c8350ed945860c381b4a2bf0644845515d80ba01a41d3515b80d214f41cc5159869a185c09a82cea2af12e437584cca0df063c8375155826e45128a9c179034945460fd87f9034a1cb63c7872ca283081c8a0514f8cd60c62268c4b909a145361a681350595452e3f88833906a20ca8a4c6bd0d8a1a628a3c185016e06d28a2c4c30c3a0e1423a5143874e0eac1fe8398a28312e437584cd21c20d5289fc3650af613fa18dc34b063544f60eb81e102d144ee2b1808d09c2090c40187598f021d6229dd139041207840dc45378a7614dc36b5139841205a289bc66b063530b66288b4d064a30b2851c563219d202e29180530a9201dc405870b8fd61c2a3add0a30eb544d6066826a8b8b14a42e282b509c2087c3818802863b0d2c18e5133869619ac18e51318db21794343512f8a0e1522896c08d048944ae1d583a708020e62894c3ab20ee0e9a893c47d08f6326a1b7c50706dd449684e870ea2471b1435d8650a24332e466384a3197d447e36d8686a23b04dc239509186be15ac848911686db00f41b6511b83ae07840b55119869617442ea8318a22f024c12247ff8ba6112a3ccc7eb0f311d560eb81e102e11d2e28d86970bf51c863c087208cef139427386768e37107410286e7097216941a480cd05ea1fb43f9884b104a1cbc3ad88490e36208c88a826b01ca039c2db85b9047a1494028808d0066158c28182450eae1d543f5882f0dfa1ffc3a5801109c2087c094860903aa1ae40ba8655063944562d28349019a09a240fc5b71082210c40f51138dbe0d4a888c4b90dce107426746a3818602dc3518061005d443e1ad836d8a1a0db2886d09d0e75442e87786ed0dad44261b184c509860e62883c14f02923c0a882c093048505ce289850f209105be0b781d902e5440e0818444857b0d1c15e51018e0e1e4a86fc34321bd43fe01c836c850300bc83e8281059d43f604d83d294bb107420b8a5ca1f71e0c87cc84b0eb543de3f790f590861ca2879c6e70972168c1fd90f18b72428c3da50ef8cce199427f50ed8ae616b2875c09b07a943a60bd8492a1cf19b421f849ca1cb0cfc35050e38972081c86f84cf21c31e2c3fac7f70fe9437e1038356a1bb198c0c08306a1b717d434e41bf8bbe040c14441bd837a075c0df50cf89c2433c2c450d98a56015c1bd50d7842601d439e8707907a1c1a329c0450189193e32986bd0c9d4356409873ea1a700cc06e80aea1a31bcc3c8436986b60da2867c80f10761fea866c143010d0dc61ad8370a197158c2c25001854e4002864c36d0b12431e3ca8813905e204a37fc7990dfe43163a18212a1871e441b850c18532400285fc62102820b3a85cc09721711ea63d4883b0f2142f63d4883b0e7542ee01e8515042542e600e8015012a021c85bc16102b607ca85ac5dd0cea0a2a859c621028211ca858c1fb03aa1334397884b0fd942be0ea87dd10861cc2856c0b30f5220ec38750ab8c7e190c36b50a98e4a1fdc41b508b8cd212722c5c3652115161e2c584d50b0d429e0ae81630239057607981f302ba047284fc5610b11422e2bd80a507a94196339831881eb13fc2d685d10dad03ce07a80f303e51d1e2a4909f0e8d1a8e0d581af016e07cc07990648d431a8435d86a2a0cb0834062802f035606bc832507580ce00ba3a7c21120e9103e262840e8e071c0c3a747a58fd61e923a8d08b0ea1429635c85b91092428e425881c8f3b20ec3d446f38de61e72850c79d213f20ec402509d90761d4284dc67d0b1142663cf87aaa127158c84947cb826e07ca37dc6fb0f95425e2918378900f152437bc6f7100d1e7e37b879ea12b1eb441787c8a127203c2c45091876e423e3d88756a11b1ea4845c83b101d422636d85b88e9320f43a447b18dfe1ec23a9c749107a1d4a843c83b0e8d42164178754800f001c0028434a1071fcc840c8250e3541fe09d813f005d41f609e8139005d41ee0998131005d41e6334818909392fa606680e686ab0d0c1aa4ab581ee0a22554cab517d20b9c16d8aa897d32ad45f482d915912ad617282d705c62ad283bc39708460e6283ac0f70baa0a22839c1d903c206ea659cae5198211ec659507183b6078c0dd506d841a13bc13f8226a0d741b4838906aa0cf419c14e828f1f3d41c6150828f1f5141be36186bb048e0c72836c29d20d941ae835906d854e0a547cb506b9f120a647ea506998e6107452750679f1a0a547e4506580ca07ca831c6c10d76064c24e506185d604d40b7436b86b60daa82fc20706a5) (ReplayFast.packedGroup 6 0xd143b98701060e047c13682cea4b3078c24f52118dee1382900c3fb07f2148c90883b8a0c7064c9009062a4af10e4859525582fa0c1a929c7170f354946122805123bb1bf43ab410982124772927c549249b1bdc3c9524b8ce6092418e521986964862924c04721e600ba923d16709994916391878706ad46c633491b088b31e040bd865903aa11642485243826a05b2920c447093948c6123923088cb11ec09384d108ca48fe3e787f0a47b1f743f7523b86aa48e60d392378e561e2a91ac0cf01c948ce42184928f9b1f343f684d0a46309f4017520382f2480a917c183030a00ba901c32d24051cd684087348f6f1f743db522d903a16da915c187226548a61049227822e05b28b4c183022606e20acc4d122d20562912c23d04c5488e35e86c50d3d488638b8818a43f093c131521d8c321b5a90dc5a707f14866337831b0bb3176436b52178b4e09a290ac6f70e79484e3c587f509a148463d88736a41f00f4059520d8ce60c72905c439093a1b1423950db819a169486d51bd866646f2904c0cd01c9481e25492058dba133a8f0c33323c1480e32d8308a40306fc18d47cb89861f2a8ffc3550d1247f64168784821f0454087802e8e2302cc2a486f70e2147ee08b816ea3f319a48fbc1892361464e1039192a30b46142db51f5887244728f9c4d122d2055a8f8c0bf023606da8b8c6e722e244428f7c3ad07f1473637491cca37319a48dc51eda1f21c628f5c1e902d147a61a9918302ad479e83e82d0a3cb03541fd51e3a1ae03928f0c1f90952476a8efc675094147760bb81a4a3b710748c951d9826a0b3a8ebc3ad231f168c8c751d5819a47428e9c049018947461aa919f01c9473e2d291cda346472e8c385b68e6343d4398472d8e5a211a8e4c1810925471e0ed81e902d5471609a82d0a3870e0427f51c1877a126a8dfd171099d46f636f8354a3770ef48dcc439093146de2d183f8a36b14f41cb51b382f6129c32c8492a3630ef424f51afa1aa16228cac1fb232946b61048117036d46ae1e080a6a353209c2dc51a7877a46960c98675093d1aa61bf84110b771b3423a45b58b761aa42da51a383f246863748354a33f1c743c5519d8dd60d528cdc0a923330eb41f551978b2617e434c5195a22243dc0d351938dd60d548c8d0e1099d463e06783f8a31b097412d83eca31742040735189904616e28c3c78d105146168bf84d0a3071c943c55181899e45fe3fa8826a2fb1ed438c517b8b4e09aa8bcd0d70b7145de37d8796a2eb1964248517383d205c28b8c68922cf20b43f75143a22244d684180e6a2271d6439c5105805e04440b650ff8e021fb2879c05900b607ca874c6fd0e6d438e0ea8802a1b703942db90d78e3e20a2864c20922cd430e05c802ea1630dfc23a509b819e039a84bc1410c4242cc21d82d302060a2a848c77d0ff141de08185df05151c6e1a5871a8d470124351505f8a22430a5f4c36522850a061a6828090ab12e4858485386b64322428c03721ad213e285909a909b0d0c871484b882e43ca1b7c03906dd210e049909090830d2489a483d8686444a41dc35b21fd20d62b59104905f12ec874482586ba425a3fbc6ed21b50d5e1a1835684d30d2413443bb86be0eea3f5c20317d1133e25c84ce86eb0d741ba437b86ba0dea15fc347057d09ae1a4826a876f0d7c1db42bb868e0aea15cc34705710c161a283048fbf0d0c82f435386860d4a1a8c34306a10d3e1a1834e8f1f0d8c83b443586c210d21bbc35d06ed0de61ae837886fb0d741be443186c210c2219c3610865124e25d849287f312fc1fc47338f1e1cca3c6c78f0f191df63c7877c8ee31e3c3b847618f1e1d8238fc78f0e3d07563fb81d48e571fdc39547bb8fee1eea3c0c7f70fbd1c763fb871c8e4b1fdc39240118f0200423a2c7810e891c5e3c087168e1b1e0438646fd8fd61bf23f4c7eb0fd11f663f587d88e2b1fac38a4823904a208a3dcc8250f711d76412875c8ecf20d43b347cf906a1f3a416c84310811f7642187dc8eeb210c3ba476590861d923fec84b0ff91c0642587008fb7212c3ed47cd90961f323dac84b0f691dce42587728ed3212c3b4481b903620b23f3c81b0fcd1f5e40d87d68eff206c3bf47e5905e1f923e0c82f0f811eb641787ac8e2720bc38947d3907a1f4a3dfc83d0f7d1fee41d87fa8de320ec37847c590761f1235cc8510d71212642a86b89057213435c480390a61ae2400c84f0d711ff642486b88b9b20ac2e644e18ffa13823fdc7fb09c11ce640184e08e6f200427041d58e6e075239ac73503a91cce39c81d48e5f1ccc0ea47018e5e0752008c70100211bf637e80108df31be400846f58dea0042378c6f100211ca60fd84b9099e1fbc421872902f20694420865b0d0e1fb4425877305360c1a8b7c3d907ae0ff41f64303868a0c0a183c345060d0c261a28308892312ec2484467897a119a232c4bd08c911a625e846887ef12fc1fb43fb897e0fea1dac35f07690ee61af83b887670d7c1d9443786c210da266c4b90999457e260915ea2af081c8ab514f8696453a845c4c121154476261911ca27f083c89f5137869644da888c2052221437e37590dea22f15ac88b50fd86ca43f2881c5df220542d610890b4a1bb0d1486e50eb86ca43aa86cc35d21b1439e26090e6a0cb0d2c8324413898a104a24cc4c10931)) (q (ReplayFast.packedGroup 6 0xeda9bcc52525294dde2918548a21b158c109910d22594b0e31092c2a6eb0e441cc805f07554dce01d80371cf54dc6123818f062d4dbe28a92eaa6db45dc1b8536b8a2a010c10953698e921cf29b3c8390c6d4d968de87010f0548ee0fc923aa6c703c42e5843690731e3441c5361903620529afc8390f1a0d5a9aec6e506ad4d6e1cd855c9a8f421c10e4d1784da351c28a85131a2d4d6627784e70ab94d5e1b890c70b094d568bb8434a6a712f421a53518a2e15729a7c5630b120cb488b534d86960d34940534b802e007c0435349802e00940624d47a5d609b41a5834d2502345c1548d46a67b204c99e53478ac6213a9a2c08f090e0ee29a1c19d1a7d435686a8584a683161499fd32910314cf61dc80b3094e427a95bd09f0ac24ada99dc6310a914ce604783b6a66f148c2a353358166488484f53338eae1c5469f4d0585ee366267eccfd045a3412998cbdf05c2310a889c6f30f220dc2710c56b2226445a682cd050a121454710472f8eda1cba997c4ed0b3534166828cfca153049c95d90a902a94cb697d875b10814cae0298076a62b13d42fd531182864c42716c287050a13bc00f82269a2f0d2c1a68e2d1ac236da682cd051c4208ac68b80432656084a702c08d015d341670292eb0456341270bc6f70a8d381698a8e1725d63812995c7430f3220ea70bc52300a600dc99582130e761d0c39e86f30e161bdc1bd80770a9211f470b532b806e0d7437f836ea6531d14109424f8af602941275211a4221522993d2150a8d4c962b187fa88a71894080c453195e040456e532195ca32ce9908bfe88a7114c659847908fa2b82991c4ed07a94c8616e82e118a14c7e37d87a294f311f423f8a7094eb29d4503847b14f14c7625f80d503a94c6e3cf86f493eb27d416f89f6a63301dc98bc7070e7a084a98ac34d262714f40348226a56f023c95b80b2a607053c03b52fd811e1d0c6c8c7150165162e1fe858a9b0f148c1ba4d6f80be0e5a6b6c0930ad60ee2146c1030bbe0a326b4c5710b35359663482e117cd35862ea82869a7f02340594d1f8ac644b267ed3031aca0a5c1478295053234fc6b48d6d1b2233f43238d870a1235bc0d98d1f0076084c6b08d778e261cfa6b7c34b25f935861a581970366347c0598089011a023c6b08d770af6093a67ed3031aca0a3c6b482971a7e0d34179816519fa00dc9898743042614546b75313a606359414b8d3f051e35a41a682f302ca33f401b879906d635ba988c62505e54c3e291930d80a60dea985c04306d54c262988396a60f172c0788434a60b1b0c3688650a6070d2c1a682872502175469f82a91b214c06059867925ff065c1a052fd8bea0d0297dc5a50b6d119e23e8466a5f30cc441e52f7868a196c3fe528783b6078c94352f586560cc460852f3864e04bc307826f05ae0af441e92f18ed21e0a977c6e923a3080c8e852ed8f1a2122528d2ed14a231fc20d8a5494a3107420b8a50a5db295c640841919314bae02192e98dfe0da22ecc5dd0bb14b9e78282a91fed4b9617285e51fed4b8e2a09267074d4b860f084a0a437035490d52df826e05aa93cc4a30cb21b740fd9207066a49e2945c205019e4a2c268507583e603f483a52dd832619d424e52db8dda17d4326527b8dba49ea8cfd19f06ad4b660bc92d78cb60c1a96ac33b22654b4e36e84a3099d48d6102841924690afe307812f057d119e093860308cd4b463b68776a59f1dd441552cda2ce1a32965c4a319754b2630282e10c694b1e17081250c0a0afa962cad5224f449c64452c3828211da547c4a3151d4b0632c91be82af08040ab52bfa57a323423f8ad0a57b11e423d8ad8a577180c31b410188fe32ca07ec10101fa07ca543c479150d4ae621c846ea3e71b8c100847f23e54ade25383b8a56b07fc19886df05c60d4a959c34b030e07ca958c18706391f860c483c3093d124e32c86eb0302124c3f087db0f1a1df441f87df21ba0a4c3435289a3e24a2401752afa55e33b453e841919ad4abe957841d0836334a957ca79082e29b28d5c0d7235549c60979270a55b107464d52aba50241aa927d24f06e148ae19e922aa33b081c8ce51c98cc64722953d2a714cd4aa60c39136a54f330420e8cc4a54b0b5c51d52a38406445437490f90f060d5a8e1c669077a46c48cb849907c6078c21f858d23861032916c7fd24594a8606781f70832481c94fd08301c94a76097860f03aa1dbc15e529b8222046401750638d76418a39ac73501c94a6621c8472a1ff12e423d812721fe1342947d28f031a0a1294bc51b0bf54a56028821ea51f06fc9478286a52701448745291821607d40d2525fa4be0692947c5dd09394a360238086a5170fe43dcc7b90fe54a260c18113036d4a1e06181b4a50b09bc86e528384de0c1a93bc12f24ed4a0607b8284a4ff050423a527d826e11d293dc4cd24f3459c3435277897a0d14307826f057a1dc44245275819e03345de51bf8dba46fa937d26f24e710e4362849ca1870d9c1b2849a826307840998131235a47c486152718c1e0af2937c439093611cc1e2907ea4db0f140c8849ea20b44140b8816f023241ea882c07900fe41ec882526b803e0472932c3bd24c949a6097860f21c5499e03680e6a2fb45f407352658d761afc931c49f24c3078c207525f8e561dea394c4a90e51497609b90b0a4b7) (ReplayFast.packedGroup 6 0x365e1718ce982aa460c1a94b6599d22d9269ccd391a5d17ae33e85ea9ab30d6c9a390c706d93376019880a80eb389466e80750a1200ec10987430f320dc47154d4b804a047203ace2500ea272a6a2c05110a1272e28492eb1a9501d603a803b1c4a14244e590c51a7d272e03a85630076389428484c11a8a16243a5873b0e8642743cc8d1f05ea0dc470f83f5268e129c2548e31139636a43fd82751b75351601d8509267d33a667484a519dd01d603a8e25007614243a587430f324f2c1b88d9c99bb00ec71285091a8a1e6c1b88cdc9a8b00ec7128cf98a124ca267bc165023933762608075098a15c41ec8089007638942848e1f218a00ec05981a104ba37c2666d3270425325607b811c991b49341b84c07a7ba0dc25aac52500a2087257cc50706e12bd62df856b0ff51d2e01d93888c5f081c375835721c2455a03ac74b00ea11422b3cb4d094a33022b2c4c30982325464d8c8d257a129408b8b3e8997137c26d938e87eb130c26285250a460fce6b9915b1c1101d66a2874b1c4a1b04367864900ea38347188e1b0c520fd41f98d73099635cc70d81ed09861b3c2608cdd19ce2754224847b22062be46dd82d302ca301c1578dd489971494314850506be15921f9ce311c3618a4282835f19ee130c262915b1c12148c1f984cb0acb121c70a8d5f16aa16f490844cb8986130466e8ce708f6021457c43f3898612dc26084c507e50fd67128e311c3618a4047835f19ee1b3c3608649098612dc26084c51a1200cc2b28d7322b638241d383f39906326c64a8c8d07ea0fcc26584c9091a122c22e845b21c5159670d8e310c52141426184c10a4a01442a48805210e1bc49bc844906ce440c1388dba80eb1d2c6a28e2500ea15943148299279e371a2b2cd97199901d671280750a4a148c6a840759c4a39b401e850706e21e443ce8e4b1ab21e4c37b879b0e1a1bcc1ad8ccd0c5e189c3188deb0892357c277807506e61fec2b28d950ace449c117932b1a39159e11783a68acb0dcc26090d906f211e423e83af15ea32440b283a680eb33e48438e25098612dc2628d511c7a1fec2b585650ace21243b09375072244241ce804d1a3a151c03a91150439365e29285231aa2112426184c1098a0d9c8818d9722b60a646de4d978532359a6a8c4c3098a36548ad8e3c999b00f4283835b1aa2392c1b887910f3a35643fd85610ad639e412a8dae96ab130c26283af19a63334252847b16aa045c9e34d5f898613049d64d598986130426f85bd268a4eb47304d51807a141c1b887910f2e206c22482598a0e0d6c26184c106ce440c07c84450b7a17ac33e867f05321fec6e68dbf1b6a15ac12c8d969a8b1d2c7128e750a0a35146a88e1f06e21e4c37b8e650c5244ba6a8c03d1c3d351626184c50a4a148c6c2915b1c6d1d2e712874b1ab235440478d9f1abe352c283803d06e21e6c38b80b3034209746a24dad890e4d8a6cfc08f1c4a140c2b08d4b007a0dc43c8879b0f2a1e7438b933c8e9738942238e490e9602346d68e651cb2391470f83610ad6141c01e83710f221e6c84e87c51b3e36a46e580f10b9610d400887fb08aa013428f91091c6d36b671284471c921d2c72f8dad1c19397e2b58dad1c2a121c9a287b30f5e1d6437d93631b76367c6d44dad8a0e00f49ef83709b5317546d1c0f70515367e17a912c8e971b240f38d9d1b3e368c6d48507007a121c1b887910f361e4c3ca879d0f8a1c5c37b8813268a4d8c95b84db1b2e36b42ea80f705160c743a58625225d392622380a90d82130c36784c104aa0fac7248e5f1c3638547068e1f090e15846568cb7268a11ec23c87af15be32ec37d865105de4d8c3a78dba9cbf0d6c1b693df1c49392605483eb1c4a1b0426186cf098239247398e6b1cbe38ac2438507007a32b465b837108f611e43c88adf19761f1432882ef26c61d3c6e653e1834202ca9efc03b0dff142437f4e25a6de38929eec79b0e2e02ca929cd3f24a6443a9edc045010d43f626084c507ba43f21bcc0570a560de29ecc47f19994f5e093820108f61b748b584cca7ab1ea488753d38ac21f2437d87ad0f2e0ee4001910ea7a3017c88450ada15a0ee29e7cb0108914f3627a8444a7971304262857b814a15ec1ec53c98baa0a2a9e3c4c515da11e45784b01898613049d54afb8a1e4baa544ca8916022bd42548afa960312942538b00a78b1314213521781aa485a65ac4c3098232b42518cb4a78707ec9e0d17f099d4efe24187d38fa61e4a9dec7130e114eee37485a30406106c9dcd18906ad4ede373841d222245fe8bf85b8a76b1c4c37c52cf8cc64b3c94253b38dd20d428c4d1890f114ec610386eb0cb2128c19892f9275f47f434351278c4a130c23f9126a75b03e42224d39a75234e29d5c36722054ea602193a78a0e4ba29d2cd3122b634829d1c57107a14e8602f8392a73f1b74346539d8cea064c18e51ff8dbe19648ff53578ac214349ab51b580d246d2547d14b0c6d2a265448a8f15154e6e17582d094f3141c99d4a7594f229d29ccc05704394e5e3ba8306a72b0a641548e7ca727143c10950c58e2a43129c8c53107294e3e21a800b06f54e363148480a71719a424c53898a12084a9c3c57107a94e162bd83d6a707485410945858b6616129c0c30b05154dfe33e84aaa6fb023c1db537b8a46014c1bc43b78ac2))) (q (q (ReplayFast.packedGroup 6 0x1ab431b53f3821605529d2d3a519314fc617482dd18194fbe0f082d28e0f049477d46f58e0e1bd28c8c6eb23221f7a9f6c60308d14fae37384d0a7d311fc62153e786fe16b28abc32f22ad4f96295837ca7c705041684d479a8e1cea2e4c5c90ff54ea619e869ea73314ac9cc539581fe4ea23eec7dd0f09431601d90c501613a169ca8e85052e3a5285ed0bd07714f7e01f8212a7bb07240d241a9895241e487b81a88e531b743944ce399da2c0c23d8ce2a7a30b6c51953cf958e0b9c63451e983fe47a29e3ccc508f232c29e2c193063d4eb623f8a04a58f1b940ff92c698af315c20c8c62951f179454784d0a7530c3414553a588fe327a9cdc20108fe181409286e327354e8621c8448a73713443f887230eda20cc77d8155053618da9c8c6d90bca18da9c7c6e3040211fc26847538cb21ff210ec75304394cfe3a687a521b1484e1039212a5e3005499f52c7a58e4bc41a9537383fe4dca8b5d16b09a14dce23f9212a6af03cc08e5157a2ae43843ef52138dd6484c3ef40b581fa1112058c0b5000602c21cfc39f00be4e429aad14b09a14d0e4198820a67f0074043533d81f60a22996c05f07294ca607f82888d470834351505f86b6417a039c03700e5493e283924e9c430d7c71050a988fa42a294ec4bd25390566100815889270cc424950ff840243fa140c4fb0501214e2868852a19b18648664e4584063912993c08d27c117ae28585ea8b0b140c2c252c189464b02945c41925154c762d2932c8263076409851cf8dd2473a8eac20323a91ca619587289cbf14b472f48b383f622ca6c1c2051b0529ce2528a7288cf11e423353178076084a8b2c50722c929e62928a78a5b300f41b852bd8a1a427a95bc349263948261019208a3b708148ed4e51827a394293fc135273549360219372a40f0cb496c51bd83f246f283cc1fb240d0db61ad836c8fbf1bac3ef4d8b898241e212cc2591b15449e0c3831ea213141c41d5103811a158c12150fd8a220dc2866c4fd09f641fc017838708e93c8e310927e9dfb14b429786d69df7181415e4e75899e1ee41fd4e73887239960c4849c8727019c1c94e6183c207640db4e5f8ada145c27f4e5980c607ca728c22105a1392e20e8c749c930a9414a8efa9c8b0d3c87d88409c7b38f414b82a91f7538f679082991df138ce7198fc305523bf2719c299052e3c8a039d31700e538362ec828a9b9707fc0aa48b3894a1332458c8b1116613fa6cac1f9040607fc4f84d0d88f234323e4c7e50f91363e13782aa9b0b16a427f4d83819a107494f9110909b1bac4264d7f819e106c2d183fa9aa31bb43244d2f8b464eda539c17b1a5d29a6534841714e534e60fd81a49a5f07ec0d34d2185be0b7457f4d0d8dc64aea67fc7f90f1a437a3e6c4c119222ce42548c9688cf1b8c10087cd08cd32b626184c1094a32b2643c4c3168931be2518ae695a34f14728498388aa172c07893548dff1154983436fa7520dba2b2c5d308890dbe1b7837303da130c0ef84c10a82386c2b281070dfe34241d3816b02922b445698ad5257a17d456d84a31c3d1bfe37f85659c360dbc12c83730a8201d44e58d2f088e385422a8e1f0aca08ac1d34565898613046448c87098e121c70890fd1c19157e2ea85fa89971fec2af8db484b3360c6b9825906de0fd436086cf0a82141c0218c6f00ea272c69084cb1b02111c6c286491a1a1592265c35d098611544c1898506e21e4437987c509960dec3fd804d00a616fc2e58cff1b2a372c6b34c6f9b0a010c1b7850706e21e6c39087910de6041c12c83f50986077c0f384c11a72321c644837b094a002c026805318de2cdc0868cff036e02fc8664d3986de130c26084551b020d9c88182971acd09662608d5109860d9c8818d671ae6141c2a0804306e21e5c40d8d390f22096414b89ca84b30fd42238d851b2a343412c4d519ae6141c1b783f51b0211546a887c70df61e7c3cb837b1af700041b84d519aa236026b1c107089535461b784551ae6141c69c8d7b07ea0da43c886f30f3a0dec26580091afd34e62a0836f06e635446908d3900e9354687e83a29a7336149e58d6306de0dcc2a08d730746141c020837121fa1e6c6908717268534366ca86291b051bfe14f8d73045e37521f9c7a50e850dbe26184c10a82363c4e5836f1c660d9c88184471c920a646a8436f86c20fcc69c8d0d006e1bfc1b743f3898613141f94deb806e4e226c7c29f1c8a34e46868037052e39245808e3306c208a49c487430f320dbc6b94d75806e33e667c880c9a7335d426185411a72272c72584f10982363c88182971c91363e2a08d39139638cc26284c322b635cc283804106e21e6c3a287911c9613b46c790bb1c79363e3ce8db51af6094c6b1856b012635fe1dc84871b0934e626284c322b637ac1ce8d7f1ae6392c2768541020e01d469c8e3d1b1e36d402185b326ae35ea725d3d11ae90fd626992eb07e9392626184c51b7a456c6b34e33898613146c0915b1c6535d61158d749a1b130c2628d0d22b633fa722c4c3098a37648ad8d6a9c7b130c26293a49c6f00dc02893189be3421c3824deb898613149d04dcb80921b240f681e70d9e03dc6d4874f005e0b4404c8165063a06cc08e4dbf8e1a1e9a69cc07504be34e2160c2c1050d36d626084c51b5f026c1ec49cb939638926cfc5032649) (ReplayFast.packedGroup 6 0x45c0dc54fb88364bbaa7cc33f0b321a823b8c3310dbe4ebc95a41c3838607043b8549f8f0e1e0c3b68773293e0af2a7bc5f50d4153d611482d2a9e717d46a854f1a42e486ca56c7bb0ebd0dbe1b78e24a3971ba48e58350a7871b9c9e15473a95a51ca672cce519de129c5ae54818dc65202a15c6192855519637094648e0f0b84383540d8c3250328f2c5a723c953be01c90fca82b19b4a0a463d8c3218f29f1c62127c51f8633887e0a5530cf495452e38b664b8a83ac36320e9116625d8458a4df430c93751c38846470a894d4b1225144aea58912aa99b53349f54cc59932324c2528b3c997732ec66250c7a18e0da265dccbf08fe2b8a2b3c567197550f6a1e90b2832b028418880ff032914b629685aca9db0dfc79154eb83c21272a74c7e50f29539e05184970329539655e847b18915316a628c64a3031b9c8c085b6a9bf537ca6354e38a6a10042d654e1a342537e8c394bea9bb457c9c354db917626fc23d89daa9b3142482e54d78a12143c28a9044a9ab0144039545d864a51729e0c6e7278152cea598c76955f0b7c55750ed880a43b2a69cf15028e3f7aa68c03f1d01516e6ca945aa99f0ba457054cd8dce45fa8c4c6e92312468aa2ec17924752f8e1708be2a8b72a0ca2d413f8d9a14d409f945ca953081c0ff8ad4916f081c0ff88b69a433484a5482e91561532e0bd84a51a71532647384a5139d531e3748356a98b316c23e8ac4a98711d495f54c185be0ba455654bf8dd216daa5ec6e7230952ee23f8c3ea973081c37584d121c24672a5bc1491e0152d68c391a0a96711fc56654b186c60e9aa57c363074952b6a56832706662c9aa56cc35064a2d82a55c103089d480e32c817b094e1242848d0792122480aa54cd211815529e28d855ea7cf14d49f35329863a4ca418c54a58ece363aa0bc63d282d2a3e3718a8ea9471b8c23c93551a194e5e0f081e9014e41ea3b8d3971df50d161a2860505b609bc42487710efa528677d949f83920c1a8b3c189235918e62f28639256933a68b391308c7320e431c482b90724e423bac26f10561dd49034c1980ae087a51ec3311831283e23e8ce8941b2834507832d14794f76173847f27b94e5e9cb876a96670ca41958b328e431c8440654818dca5202a4ec0cf019a2ee2a4dc6a7257d1cb619a872c941b0c9c1998a0ca933179436c820305ca4be495dc8392575525e2b6859a97d70b6c5f54b2f89462cbaa4acb9506562dcaa49cf01052e3e22a48c20709a1523e0c38339063530661958c18a91b165427f53e585ce2aea9e8d3d1149a0b9c4fb53d185c60b945034b6f85ae2dba952d2a527a22932952c2e5254928ee20e8c4e9467015c9f249f5947627d417482e1146528ee5268a0705ba28eaa45c6dd1ce92866198832f1431506636694191b092f1623d8bc4a91311fc23e8bc094eb050c53a548781f21122a42d0771b52112aa41c38300d5214e2b188529e3b3ae478e8ff2a9031b64633539380764e4aa3fc329182151f612380a6a8f71ba41a9547984de2feaa3bc47f131551d63728352a8e72cc460b832d18cd51c62528c4a9f770a547dd546f9f3e0a6481142b9824a0ae2a35c3271645338e671946d28d62bf2a36c47f08fa337aa35c47915e551a68439378a8cf175414454658dc61b9463153f195660b7c5634d65a7e23592541c20703f608045415429897a50a2a31d04305323eca78ec1471e39518679192bea8bf1464a0d545d8a6a0e42962c021003a004c110907d00d5318659984a518c14afe95f92c48503394414046a7a8261a9a594c323065e0cc4594545b958a07d45984ce9824e33a2a2cc995131a11e44c2545785ca2fd2895d12b0a6a0e9aa2ac4791735514e23c8c3aa8a3145ca0d544f894e32daa26c1f9065e50cc91b81a2a47307e4197923928655116197832316111b56197833116391b4e36a86c70da61afca22544b812e02540f954498026005406d544784de49c2a22c537044d510e64f847919154e7e0fd939ea8830d9c224543fa8221122a1ec14128220b4a9e2c20f042225ac9e28938a877507c48d543982f60752396c659094e05ec3964855894a05ec42a47d18fa21e2a9bad375074550de3dd878aa86b00841ca543383f20cbc1a95431840a1064268515785ca455aa17c4ef09ea16b2396c1a50e5a44c2a16c5fb20d54f7636e810b09524f729b3c2e9256a17949b3542b887611caa14c60325ed509e0f0908aa84b0dfc2375423887e0ef424c542180920472a0fc20d04220b32a0ed14b0c714f760fa84cd0fe21fbc39190f527ba055292fd207065a05e492f541b8a5a1572a0cc37f281936162d58d84a82f504c27f5415887e3992674c1ff02160cbc674413f88e611bc09f8394a8270d9c1b1846ea82308441b385df09fd503e35f86cd0ab61942353d07f08e918f621d911c8c7318f43538638a81b10ec237540b887642caa04c189036d501e0fd8a0ea80b19640bd86870e5a06928f4c12723d1500e1d6921a860b196c18253f5906620b49fa537385d24dca9fac5e527e950063b682bca76b4ed405952cf89764b3a9ffc10b273d4ff637184d0a7f70504169415382160cd483c84a90fe21fbc39190f502a6072469c539f866a06a2923d247273d4fe637185e5259b12a483c833525994fde35f86cd0c914b3e1a392cea2a3454426753f58d0a)) (q (ReplayFast.packedGroup 6 0x1252731c6932ac512560f784bb097a12e420a8cdb083e3242204c233075507be93084bb097207bc20492610796105424a85d32ab5125693081ef097612e473184951392273420a8d85082207a465b83bf2a5e13fa731c3cb097612e420a85190746324224ac4b9097607bc4e489cd24c20f2c20a8e63092a555c20585d31b09398e1e584bb0972105428d83e3196d125625c81ef09764984204c37f192107be930841503de10e4aaa41efa4c20ef424a81e3081249cc0f74495877a498420a8e630d8e12542084e63877a498425c8415087212740f08e6308220dfc6395261897212f44dd89bd0976336c1e584152abe55a4a1183bd07c6146c6c292612ab955a625e84b9195d558e28d859aaabf12ec25c84bd19b6557c25d84b9097a336c20a925907023222aaed55309fe0f2424f551d86fe556a970c3bd07c539962e885d31cc9498e0c9867506351f0e423878d06a91f0630a90b088ef20e431a41ef83de07a425b84150dae11dc24ac37f2ab911de23b84950815125e1b2851b0f85107e35f86bd2a390f2e224956325c21f0420f84b7097a12e420a836724c60e9421c89bb088210fc6c2840b08220f2c24b81db03de4924228526386ce558c97087c1083e12f425c841506fe0e044dd9553087e361427f83c924c5559e0c6802eaac7558c3e055658ab6334aab1c4b9097e12f49d08ccaaac30f0c2c683e2879f10e4a0692b908e21b1430e81e120fe13fc1e784a0a5c312fc25c92e118fd55661e18498a5c31f049708439097a12e464452e18f8212f425c92e12ab2557e1de8caeaab31054aaa87c0a5c31f0420a955b2ab21b34363840525c211caaacc4152ab21f040f4840f077a557625c8c72aab31054aad838b06c61f0420f84b908e61b1430c9559081e0f244c584feaab3078c20384a08f8312fc25d84bd09721054aac8cdb199e556c3e08c90aab711c423781e90d9a1042aacc4bb0972324425c84bb139212fc66784bd19b60d9c20f84150f82506420881e9196e54bc85886cd0c32102c1df84feaaaf102c20686cd03d211da92cc40b081a1b1c92c55558932126c3639260a3bf064c8ef55538cda19c427f5551887232daaa7c51125b15536288954eaa871d149c95541a836157429884109cc71b342028476800712fc25d80029bf312fc25e84b9199515c62b7857109311f0e2b884fe8f5300f469b87a906e10eee25f84bb012615ac1dd47c1897e12ec25e84b919b60dfc66747bfaa8e55049bf45018f82398a210c2a71bdd107e3df8e2f1c3a107c71185011a5a145c71484bf097237e43e184209bf30374aa645018f7e38bc70e841f1c46145c714867d0a02094c6cd85630b12205c3f4937e8fcb158c8d747d586fe0e9220fc7bf1c5e387425d84bd0972107c7148e190c5212043ea87e5095619fc3e9c25d1bdd107e25f84b90b66107c3e1c7c30f831f9c9bf47bf9c5e14043e08df90fa60da43c987bf1cd212fc25c85b3083d417e6c386f320bd37e628087d3054e09746fc40038f421bcc3d68791076a000c1b847d3897a12e431483690fa6120269bc4bf0976550a3e0ce2f2aa234dc28b87c10a0220ec68d95378086443a3e0c7970fce1f0468d937f1a291f063cb87e70a0254dc9bf87c101ba0a9c69a825b1bf954de25d84b91ce254dc25580dd0cfe34ec12d8e009a6f140468c8e6f10761f043cb80dd0fce34dc9bf825f1ced554671795510afe08dc28e55518a02010caa7930b0f221e6c3ce87450de6554428b8e5d2aa655541548d5caaab13ac27484bf0976011c07c802f01120ed4723809b217634eaaa9c4bf097a013402f83771c7555467378e6726161e5c3f387d7097612f425c84810bca12aaaa7c37122ee16fa3e0c4bf097210843e08368aa6b0114a9a45bf8b7e12ec25e8430aa9b08dc68347c9897612f42df937f0f9210c29bfc4bb09724dfaaa5c4bb097a16fc8879177086155263eb87a2aa8f12fc25d85610765361e25f84bd1b0d55163eb8482aa87023c1da40ef897612f40778432aa831e743f14e2fa6de38baa9fc0f9005d54f6379930eaa77014c1bb55398de61e4441d5537897e12e498587c1084154d604d80c4a47f4274048824502fa1bc21dcc561077111a69f5923f08d154ce37384cea95b0354a565191840e4642636ca4f18e6106463655318bda17cc6c25385869a185c36b40a5814a4e121cac0690a7a0e52a97c61d08e9176e2ed85d70dad54b630c86d70bb611da3e0c7c10f2954ae2e885cf0dad4aee10186e525760d5aa11c66d284554a6335831ea2f703548bd4de78666532a6f1cde71bc607ca412c7870f161f3c3fa93ed28624cdc85088248c23184c30884fea91b163ca4655278b46106c2db519f8406467aa92c60308fa18eaa91c2ef2389548630a8648aa3f1854a8ec37f216207a4208519fa33e039a9f6c12708fa4fb28c1d183298d545e2a79516aa371b9ca88535f8dc60b949af8d0caa3308dc32755178aaa43baa8ac6ed0d31544e370841d2a221fc43f98833104618cc35985b8aa23081420e84d0aa1f0ba486f50c1a1823e3aa86c2d724ed542e2b883d8aa1314e436b55019dfa157297ad2f52a01541e88d81b6aa0b080ca70456588a21594225550384060d526bbd3931aee34faa80cc450646308aa56c5a7243652b413554ffa33e03920b4c13502d150d62799434a9fb) (q (ReplayFast.packedGroup 6 0xfc480e48ef905e566c47749b786ca0fac4b049af88fe11ec4db9597135d26262ad94b08e6304941a38731252124f61b28367127a477c4c455a1ab42278437389e8ab431b8437189dcab3f13ec27483670bf61122acdd59b13c95676016801b06ce0474225559b894a2762accc36506ce4e2a417c82f094e12a44e6482f91ca128c47047b7a36e1edc41755978c2a504a48ec36306ce1814301891d258625a2acad58912d9564e1b183672b2304dc238558f8bea5102ac6c93b0cb2477c4b6558b83c207640dc55898312430a8f6d23523da485aac3d3c920ee03fc845524385de490a959c209256550261049408a0473fdc14e9022a70f0ff49c3516186724582ac2c403289151f60c7947cab0707ec2529150a37f12a40fd91beab03028c1ec456d8ada15bc36b53dd866a4f72abfc385287b1884a1e557d85420a74813557b8b2e164427f55798c2e4b6aab7c6ed0ca14c5627293148207040c859556daada0b64ab755778276557aabac6cd0d7e19421e6c0d7079917ce2f685f309fd55ce20e8728aae32b2c1958ab6aadf0b5c5634c1b866a306aab6cab305c62f9aa05c1b32841431e8638586a75b0d8c1c2940b09fd31266268479189129de9d68a76aad7174c24b43cd879a103a577c41915dd559e83b90beaacb04dcaafc61508e5556e0fd84a5099d55163ed81cb0921550e1e79520a7fb08149fe53fb8c424fea999d3331a3d4b46195826f250a4b44938533b8a4a4ceaa91c14f265550e60289302885f014c1b086f30de210bc987508d8a7a08a485f8226872b0ff41ca4fa9aa8a1e8a6dfcdbf26553bfe77f8297054a3ea277fcf11052a3bfa1fcc0cf03f20d0c25f94c727761e2ca1c83f88e5f185ca9143f98f12208c3c587bb0e3a1ba410195270b46033c28183f901ca15840558589211a0ee2383c1250e5e1c1aa99c32523451d462c48751222d069e0bc832d034d48f60fd84a52a6648f424847ff8ffe17ea40cc5892a862062590cb2916662c829f0c08f27c1555628b859aaa7f1f9410951ef8f161eec20d85a3019e47bc067841b0f161e2438e882301ca549c054857f07d154961378f88a43b130c90e550b89ce166aa7dc41b29c152960bc8302831b0634220849aa943359458152d98a2a4b62074c0472a7d038e07181c501d11a0e1a381250e65178e2f185830d0548ee36f817b094e48ea9fac0cf29f545f6067917d1afd1ab63568306821b0cac086524784be06ea922c5a522ff1b9ca8d841d22fd48564b0895d005d22b645688a9005d438617282e315c943560ff92449c4f2af416c8be09c3f15442ab84fe9bdb083c1314db787ca542c1f64d998a2a14247f14d6389f213ac2cd4d4789da13942ae4d2b8c2e0b3a682c08502dd33d66828cf5052a37b267accf504a2096c12e8d991a56389c68bcd1f213a1cec9c94cf59a0a0d2c67a8d2b052a37b4128825d1b32389c28793930e861cfc38a88131a2e0d0433c8ccc9a2f09446cc803b032e34fa67ac25304b633d2682cd171b6d33d66828dec904b143c86a93928a8f14942a347cf83fe080c501450588fe1e1c41987cf0e460ba410384a10dc64fb409395251a1a055c2828053104933362b185888ed30234378476388aa4c3a390d36f1c3d148636f82e5107a1e1c9fa8784868b1b74923421d868a1354269821d04850d1610981c30e76136c84e8242857714246f5921526ed070e6a38212821b0b6c13786050cb61b642f287690ec620c441f8d8f0c6a1a14281810d0eee0c1c0e683450b5e148401f8ccc821b179432d86d904de0b6c3b4883f0d0a1a1c30288310c6a140c3b18d8f007e527c0e1883d0eda0aec3838efb0a4a074409483450b5e318c254810d0e42151a0e1c2db04de070a3b4c7690ee65282668d4a50eed1c9625481fb24f51286a8d90e1298d125630a846e879f17dc2f784fe879714c41c841ef83de0f2c25f84bd0972332c66883cf092a0e1c1c29555073e12fc25d84b9199e26cc4d89553097a332c3928aed094250ac0f090e68e4b10e44d989b1093a064494d911a894312e425f89b1136613fc25e8ccb0976333c21c90b318061504aa985e10d561c942508cd3259220c43b4870719ea064c1378c3099eb26cc4d88d62894310e425b86150c8e4a6467a81e1215615cc25054eb887253ac94c55578322559aaaac4bd097212fc0f78ccb092a12ec6678439079e0e1c4d989b1082a0eacaaa8191031a00bc023844aaaab12f425c84bf03de332c24a84bb199e10e466889b313620f3c1c28d63aaa612721e7c4bf097207bc1e78c7e8e4b0b7462a43cf897207bc25f8cd1136626c425e8ccb0976333c20a83a50e4a02041e7472583de12fc25d84b9199e10541d183a500da12f46658f23180615041e585e1038e07443558aed2aaa555c30a8cd3259220dc39281510872358aaabc4bf097212f466584bb2572333aaaac2e12ac949ce104816aa4c3554c24b849e9bff10e424d4cd1897e12e40f784bb0796105428d8ca707da33447388e2926161e5c3f38dff032e12b26ffc4bf09722d4425f84bb0972333c12d8253273a49cc7004cd183de12fc25d84b9199e0f2c28d8ca7082a0fb428c8cd10b6649845a8825b04a64e746ff9273865230c2930c0c3194d33460f784bf0972334224ac1ef097e12e463f41ef83de498420a841f097231cc20a81ef24ca) (ReplayFast.packedGroup 6 0x516404294b10a82568401181f9065e0b9423b94748e4f27840d4c77109e20e8c27d84e906ce11e40d4945911d6112422581070bf656644ea88f902f60d8c01186eb2b06105448241a989e20e8c0d4894111a106a647c81a906ce11242f0844b020e1c9c252817b1a7243d43f7958f13da444444a4727894a07ec36e94048353510449085f50bc20e8c1b3844b020e06a439384a912b506a60fd836513b220bc0d492cd015215fc1f589a0905f274420e88888e4f041c2f0836506ce477c86184991b5205d432a91591a721c9c3958773108a1a1c4ab9283126d1dc627883a306ca0d9c46e84490896178408389bd03f61dc42fa89c709521b7419a94051372477c4a38da924be456413789268ee313c446e83a3137a07ec1b3844b020e112427d84e9138617eca2c86e32b3226e40bd84a50ee223e48a84771882a2642278c4f1074513de2d194fa89e30d9c08b844a87470e8c4de959d1312008cac4836506ce112422585e10bea041c45c89cd13ca25d409381ff256a0b8c32c8331131a1e1c3c28723105a054434289a500da15fc1f194b10846150444689dd277622ba1d1c36306ce11242f088a709e211ec4be959d0bea5624461882f09461b740118207066221c442287f50ab60e8c26744f186ce11242f084fb09d213dc27888b108fe270cace85f52b12271c4dc84a30ee1229e4c2847b114d26461b18904931322e423e89e092fb11e423d88be915f26cc4d788ae92f30b5c97c49758dd61b7c4f24971866648ea4b6c413084d25a611b83a492cb08240da896183c205b21d1c4150745256e4cd8941810a262249ec2f11a09243e1a4890e92771ba42dc48998b4a243a2d3c5a7113124863758022922b0ccc948923725691dc63b88022920b02141d2445986861164480c78b2379238695b891491af07e40bd81a490e3196436f8686905f22d423d89cc8ee313ec27484f709e222c44dc89c70cb21dc2392c1e70dad171e021851526da36b2247c617059910de843802887e3061c18b43598e1e1e749a2415986b213ec016801b06ce0564190848f0e4a235c1f885e1134a112c083811d086e05944d6833b0516171a1f8c72506b200b400d836707e233dc2274725934a0cfc4d683391282196c0118321040e51042f0927b094656244d0448f82b2123c19f84fb09d20d941b394410bf6112c08381b3022e0f94acb83210e4a271c4f288c3024e080401186eb1b2d1c9620a95892b2e0c841ac806d06ca0d9c011872505c64dbc45a902f120240ea392c6df242626f48f488b8891f05641b28367091e112434b825b07d5171e9b78fdf051e3eca247c35909f600b4274801b06ca0d9c2258449020e04742f085fb02ca123c4cd85c70e4a205c4778799261640fa247c359091e02144c6448f86420d641b28367086e23443928871105e23841029055209a123c93d45c786b20d941b3899b0e4a23bc2e3903e8e4b126489183a12319171e1b2904d257a097482b443783f60d941b384a90dba1c941a2903f20aa4134a0284cd0b8e4f4c21b87ef21ea04221f8c4fb005a0d9448282a1051e3efc827904305164c2c17a830b0f220fc47c2490589f600b41b290c11fbe0a2c98582f506161e4484e8fed222e3daa0acc15926de403a47ed0b5093105660ac829d052a0a949b7835900363f7c7d98f1502ca325247cc32f004505661b288f902b24dbc81748f986ce4dbc81d415986b201b41b2958911f2121c4d0829d054a030c1f281bd082a27444e686e7022e056445a48f9a6de40fa43fc0370a1e4d021f8d09d222d0d661f8836306ce4dbc7578905258626141b3903b06ca40bc1b1902b06b2008c4c8887f11fa23e482082bb1bd6142429182e525761cec57a92a291f308d411688f91fbd24161b3903b06ca40bc27d802d12420a247d9826f127a2406243903e91f30b8c16b82e5114e24843978994919b1b1435d864c90f74dbc7ef43f180460d8c1d394af07e2277420a86eb29221fe43c690df0ab60b944f443f187e21ba401143f186c60e9ca57854107e2223443d84150046156c4f0890f0b4a16e4414878d05ca531a43dc20300450fc6a5784150dce0fc4a48802287e31b9ca578363074e150420a87f3104616e42d28901295e10543738363074e15043f988230b72168c2d28423120900a62958c18804725c41f8897d2b3225b449d80a912ea23e443d802d004600a400d8d83094a485406188cc927726dc1f8897d0b32258248ec0cd08c7081407243f1923a118c4b883f1119a128caca491d92e221ec20e8974914702a4072446388c615fc4b886dd11f226dc05488a310f5115e22b849088c7118c4ba48a3819a2156102929f099d118e4b883f1119a56244b684a311f2169443d845f840a10748c043f192e2118c1f889790db2247447c834906ca0d9c25c81fb0952117c26687ed0fea200c97b958c88c7406c47c445f88f211fc4b4959311450fc64b0893b11f20d244b884b90dba07ec254959712d20fc44b6817b0cb2118c22c895b104e21544b285a71006115c22f90af092121561b1836508460e8c205887b0a8216744ba841d0b71118e0bd959712d207ec25c88f90692133442a87ed0fb6124423187fd203716944ba493b91f2033443d43f192e20d8c1b2836723be126486186c703c6104c4b2893b065a12a40cb867906c60d941a087292036))))) (q (q (q (ReplayFast.packedGroup 6 0x22de45b896f04022282485c20929f9242646480c3127d241e108820d041e0c6418b86c527dd240e2bf826291ff008c10791711b0623ee2bf80a904c523d612085c491e717d432748f18dce168c8bc9234843b083410e48c5868e0844106820f1f3e3dcc79e82fd05ff0bfc15982b521c5225e101884490e725bc450847b12cd19d633a888a90b7107420d89b08d13476c8c98675882e220a27bc4a923250c0e108820f224d0a6ea6489da82b3080ca6340cb840613da011c0cb0046056446294f911fd056647a8911065e242c0ac91db10e505660ac890b020e23d419780cb122208440ce88ff10e64fd420e89031c7a108c47d415991ea0cbc0fc89110dd21a241a9878910461e0c3b987870ece008c10d88f302f219e40ac944d060e0aac18186af0ad2144c01d808d0486242c3ab909d0e2a203c7028ccd083a52fa10dc211041e0cec8a7415984de23c44858211041a4fec48388f5065e07e448886e90d120d4c3c387230046032c0ac88ff112e166409a914905a5069612e86988047032c47a8917043623140fc885b0f161e0c3958773034a24240c988f30682481c14d802312150a6e083829b0ce9069647a81f910b61e14416878b0f021cac3c3876d0d120ccc106817b094e19644779131122a06942488913112e0a6c216872f2aca23c493889068437086c344c8f5041a0b8c17282d7112e244c39788f08437245c488821b04b61a243c587f5122e23d43ef88f3064e032c48886e910e6242c8ed9511094624240c491ad112e11ec9d0890691d710541f44689922e23d43ef88f3064e4ecc488421b91ea1f7c4798327276623ac3ef88f30cb623d419386e90f0e1e143c48723105a208c34286890bca244c48584a3121223fc0c480c3235a06f48398873112e041ca938159120623ec3e0890681972444065821a908f211c3c691bc8437086c48548ef894e21c210dc8f5122e0cc427584fd0bf61784108820d040e086c46287df11e6196c42d87870f0a1d9c3b6882d223e128c48488ff018623bc47888f985da123a477c8f5031246b444b82e3024a09bc6c79447057a041c48385fd1cc24a6242dc8f506620844106883d256a0b5416b8897229a23c23efc211041e0ce41f8421b91ea245c8f08872819723d448886e911de23e448788c503f2032c19d88f312161f7c44b88fb0bc20834042821b12260876178855b0475086e47a8211041a0b941a987870ece20cc686890727f64b7c47881071b1d032e487891110e6231447f88f511f21ba4a81878b0e3a1cac108820f229e23cc0bc81f90cf2216c2cc8ded0152068c49392ef01c60324065803704360872493c41d1215086e01a8211041e0324065821b052e3d7a10dc5630436203c490c50f1999243e19f88ff120b16640618dec84370844106820f213a421c37882431e4a3d7c13c821a843b08341078f3f043a3dda47cc8f50422083c190914f064623ca477c91111ea084410781d72a5223cc485832311ea23bc4628209112e21cc20e93730bea244a477c211041e075ca9488f311ea21cc8ed841d094a54cc47f89090f1619a48d8849f0f76475c48147df8bc223d4108820d05c6042c3ef87870e461d9c0ac8d8f120e4fec47848eb841e15fc13180c311fd239610882991de91ab635682bc8ceb084477f4193832619d2011c333095207ec0118de71a7223cc48481750ce91a36372919e8d171a34352868a91c3006c2fa86c52a2e354246ec207082e23462d1884482b311ec0ac48c39f263e5c3148f8e917f026c8e948b9993a2cec2538c90916b149428485488c27184c29f48b38dbe4ebc1a848b186622d3a457c4a91099229e128831e913f3b7480f819d1e1522760fd81f903ee292233ac211041e19d418f48998872559244ac1f903ee21e2446c02b003248544ce893f13564bcc49148899b2a0d3a422c6e9277120fe0ff91831b9520be1028801883a436a22bc6eb08ad1dd62dc82150a8208ea212c3eb08491dc620984288ecb16943b2476f819e106489a94308ed71b1c34e4765842a09aa393c34302f64d9237ac61705a1133636e84cc8b4f094c95844fb8d8a1a72278c6f500ed13a60ff94c688ef10742db445799fe52421d1c20122d50d9e37188b286cb0cfc1b1c25f037906a619882e50fbd05660938dca805b081489a4023865a454a00dc159005a006c1b380232b26112c08e80232b2e567c01195932b2e0d8c1b392c309f600b414492a9155206a41b18367004611c4a0995930d9a0d940f48413115e1b1424c811f0bfa565c96183a3117e24cc4ea89530402060413782bd11c21dba1d1c1a906c60d9c01184712826564c366836503d2104c45784bf0d8a126408f85fd258611fc371889d116a227c1a3866304de3bec3b685a7100106a61b18367004611c4a0986bd023e1b14ac99597258600b400d88b913c224b4170844908961784083874f0352279408e92a9129a09bc77d876b0eca363c190869f04be41ca0d4c3670046565c22484fb09d219e42fd4023835227740d483a30046563c4f2890f09e223943b884bd09f600b41b2836711321b6c22b91df09322534145865522b224b4307877488af06a4011958f13ca1b6c44c84f111ca0cd41b384490bc2243c3b884bd11de27340bd8659223e211441f878108ae1ff2011c7710e4e180c0d484f107460d9c22485e111ca) (ReplayFast.packedGroup 6 0x21b43ef82eb05e221dc43a810d112122ee0e086df025a0b54108820f06ae22ec32a86af0cb60c644a7887711fe241e20e894a9177070436f812d05aa0d5c3c182350466008c1a484fd09d622ec17582f1066217ec48389131212244444849138046083410785a513ce17947bc82671e8124263c186df00460d2448489e7122318142f28e030ff924263c186df00460d2447f81ef0ffa24dc302860f12122702483c785105a1e0c36f8023120e24bc49885a511fe179434285b3205122ee0e086df025a0b541ab87830046244448a89071176169416a892706ad22ee45d8913125d249e01180cd0f061e2c1a48211041a23fc0f7841d0ffa07542fe811f05a624aa483c0230422083444788750b4a4fec48388f9110a21dca148890922b070436f812d05aa0d5c488878b124e24b443688570f061dcc3c5872b038204b411a82330662245443b81930fbe221c4378941894e4a42496c3570f06008c1a4892d11fe07bc49b87fc925b008c06683570f160d2445d812503aa12e44ed492780460d2435b85a5111e22ec066812503a924463c18773038204b411a8233004608441078175062e24442d2894f111e21a445d8327122624544974913842208349fd88f9137e279c23e9498922308441078175062e07340e58785105a1e0c87c81c10dbe04b411a823300460d2413582690ffa14a448989110c1e180c198891905fa3a3c94a9369124d246648c88f912a1249e36f803704260cc428785e90d0924463c190f90396008c1348211041e05d418b8885128a26fc48888fe92271e0c108820f02ea0c5c3b9820d27f6249c42b8877122621d2493c211041a4fec3c1802306921b7c0e687fd041e05d418b8773121224bc4a7886912270c9c48a49098f0643e40e5802304d223fc20d841d1211244619382fd1d1e3e9406e85b31d96097c7d34909842208349fd820f02ea0c5c4c589b1129624ac1bf832705fa18147cd8e8f05763e9247fc78910461e2c38e8023041e52fc47d9208838304b401183490422083c43c89730566169436d81c111fe07340ba8317127205e4465891704c615fc4b7841d037648b48c29181041217f44a3887291ff04b40e089730db6008c2d28879019a0acc1a48211041a23fc48d93fb11f20bac4b38977114212f4301812721c523fe09681c112e6008c43c80cd056608d4119890911960cd44888939032625ac25388ff12dd2446159885f00460d24108810d04de24544bb8db30ef60bc40ea81251141242636d82b310be008c108820f0fbe245c49c8263065609bc2bf89151d1e3b2c3bc80dd10464bea0e0c879112a07f446588a10fbe0bac1788939123604344bb412d80460d24108820d12122504096887912e6259c06685a50db6244425e848f1236183c09781c10566438c15ac20512dd0ace32a86590cb64f120e0c6db00461694108820f02ea0c5c49c865b02f249dc46582d9122e46b4450412d92820cc436f89090422083483589110bc2123c49681c1025a0b5c48983511ba21e2c3c182b3056a07e410181ff03c2078c4378877256621b2096c6df00460d2443a885d125e249406682032a0616943c587830f0a075487c882d025a44544208953124e1f7c48c49538ee6169432d830725ee090434285830b89070610682111222123c496906b0bc2250419886df12120084013820f038205d41aa83170f061e1441682b51232196c0bc8685118e15fc13180c311190ad6108820f062e41ac36f80230692083416b89131f123ccc7b3949304ce0ad422387fd0caa196424e894892832424011834904220834107897b13d6224c4e28911019a080c25e848f126a0b5c09794c70f0e1e2c3b681d5288e05d418b895492130844106820f27f62504496890902ea0c5c4a9893512aa0c8c48949538422083c10693fb128224b44848175062e070401186df06620d543c190f91222254c43a8919125e445417e81811f1224a417184392aca226a4a9c21120d61b7c011834900560834107801905ae3e247998f672926099c15a84470ffa55944a9811c925b084449683311b660a3c6e7492d8972278a484c941042208349fd80230692083c48489eb112624d42d286e904060b5ca63878b0f0624dc15987fd0646195418c895492132504108820d27f6008c1a48331121207e48de878b0f0a20b483589110bc2185447782b310ea24a40669299023e0752159c02306920844106820f05ae3e247998f67056609940ea490992820cc4108906b1282084410693fb00460d24484886f118e24b4066820305ae1e2c0ea8f8905663cca484c5e10dbe084410693fb041e1f7c4a687830f0a1dcc41689530d0a15fc13180c312120c1c137892292a7195432c865b1ce625224a6d19d2a06222a4a0c97b10f225cc48886151282232c3ef893912de0cac48b89470cb623fa4a3c4a312d641cc94c4941842208349fd891b005600640cb8335128204dc450811d05b2524a4a0c335042241ac94c847312d6111c25394931f460a4478749378f0643e43c58349019a080c4208933856e0752496c6df2a0646f44374927926a249c42388c6924f231c48c88ef032624a248bc0c312b923d618388f5061124560118211041a083c1378f5f1e5a3e941838e8f0482085c6f58037247e1cea489c2d72a49244627e821109d650b247cc211041a23e2487c1ef1bed)) (q (ReplayFast.packedGroup 6 0x186414444f389e614cc29889b980d600ba4dbc0e701ca014c019808f00ee4ef4059482b867e06f22a6d33f0051152e2a684d30a95110e29a9508820b110c2ea81048be70b9441592f88037006c2f949b3803655ea4d7c01b291926b600d954281d3006c07449a58036387a1e7c01b079d268600d92609337006caae49958036554a4c8c01b2aad263600d922e8c23006c30849898036479a4c2c01b2a6125f600d939692eb006c918495b803650624abc01b2589252e00d8d84928f006c72f410f8036043a4a2c01b2535250e00d92888263006c098493b8036470a496c01b249124ae00d91048d47006c35149278036442a48bc01b21dd03d600d80f4922b006c83e4913803641ea488c01b20fd00be00d802e89ff006c27f490986564a12356c7870f061db43b986ac919300d410d833f119124169a393610bd50346108820d01a2246a47fc33f11c522b60158021004e0064456847b13391c960f2872491f7080c1ab48ef866623ba46cc5a512752316034908c917719a434c44a1840e128217dc6e505f50a0627e8280916f1baca4847cf840e1f3a1e6c5a90799228e0f78d5290ff07bc707487383de344242cc1ef1ca5215e0f78d7c906307bc6e0482f83de37723adc1ef1b411bc60f78e548cc307bc71f45cd83de3932249c1fb22a10d1e253940482a707ec0a942fb85d2283a140c61b05010be636f9366856307d49ff4279868e4a72133c4a3092508761918b32838b0364a41412d85ba4b1a039c2e7273500d601a8881006a04b44d38203006a01cc01185a5234223fc20e89a2825b257401ac035120a04b2076d0f9108101ce039832300e60844107812d229e008c43b894f1296080c2d2841d11fe531c17282d71231034e373882e80e725cc43c807312de150401185a5019a0844107812d229e24e41a484b90dce107410285b9104e207487c911510820bec17c90a503aa08d42fe82b7287501ce096887912de01cc07680d28257021410e40ed806a045c48b81bc81a725bc450887308fe25dc30a94f280e7081401185a5019a083c20e951b297a1fcc2bf90811146098a01ac073119600d4108820f025a453c194893881a345344504073806a0844107812d229e01cc19188c880e70cbc01ac1c5006a01cc48d86eb025a008c107892f1246166413180a910ea10748ea4073806a04ac13c8211041e04b48a780731192099c49c8211041e04b48a7802301a209944a786eb0422083c096914f127e166413180a90cc221da068c211041e04b48a78023233a037c3c5893f0396033406980d10e5603b2133c211041e04b48a780230b4a253a039c211041a01cc1378f2c81bf467487d826a80e709e4011823f048200d409584b9025a19e41a4821104ce099410c80df0b9a1bac8ce878300e61d6c0bc83010b3221643fe8fa70c12143c8674073a33a1e2c1088023042e04ac25c812d06920754092812905623e24039859904be3b2c11a823300763e947478deb0e762184378407384223e9c287820f04c602a437582331d1e01cc43f8661883a47422e6c2110046086409584b9041e04b48a786790692217c46586f910f225cc373841d118a25742cc82631f4e02a41ee850f232a1cd40728f9d1f321a8486784a5025e04a415b871d27a6178432f84330b99037e011826504ce12e41a482fd01be0bfa095c20703f6232a06fc6eb0dce25ca01ac1c5125609e40118211041e04b48a7894b047e238c330817910ce008c1a4896f111622744ed9533019a4bbc3c581ef0e561c740ea81a301be04940958129006a13c2330c12d041e02a41318599134507160e2896f11c6268c108820d27f626ec25e81f9041e04b48a7894b02f2008c2cc888b019a19843c59503069e1b9416a848f13bd198609680230692084410681d5023e19820e2c211041e04b48a781c502ea1be43ad859904c602a48ce878b0e3a20c4464886f030248d446f91b111b120c60ba8211041e04b48a7817902f621dc4a492352362250a3adc211041e04b48a7893f02f2234a37cc93902f2232a0e2c0230eb6033443c80230eb60334437802304f21d6c8ce878b0e56099406880d3019a07140768023019a2202076c20d04223cb40968679041e16641318f3f0152158c28781a310ae1624076803f10261be23adc12d0eb616642bf895d11a6008c4d391cf083a22023adc8f90972084410693fb025a008c1a492230d420b4c166927f0bc2047c16a88b70e021e0c418919d12ce34344bb4661a4460b4a13cc75b04f225bc47180231116276c88a90fb2a6509e63ad8023041e09e443c88cb12e603340fb86e7222a10743af90f90e3a207407288fb25f509e6011820f040e09e443788e7019a169488a841d0ebe43e438e881d01ca23eca5f4279825a008c108820d041e0c940bc8f251ebe46743c190f90ee60c2435786610cbe09a406680d301a2215c13c8f6711020abc2cc887524460b323adc211041e04b48a780231192252c49c81fb10ee03344a785a5222a10743af88ff0fea1c748ce91110342039213cc20f04223d7c1068f25046a08cc7ba8e890a4a142401b873709c21bf43a48279252911de2d286e7222a1d6c23b41c1917612a40e048bb91be128c47141c1894e2722096c023025a0b540e0897b13d6224c2d286e904060d5c47f841d13c5070609681c1117607e410181ff10de) (ReplayFast.packedGroup 6 0x11762ad8233074d0ee61dc803488b700d4190895d115a52e217fc09308460bfa217c0350126268c211918c87730c848c9802b0042009c00c9214876303344de42b78762268c15b88808763105417fd18d00690ade20e89a6821321f420e898a81270adc0848093136a10644ed42b7911e042633a8093806a0c84011834913da169408484b90dce024c34480cd040a0ebc15b950525de467406f878b0f061e2438e90f910461fac88a88d9006601442b185030a4a1624407881710224274843870b0e2a1bdc68f937900ee34fc2a4817905fe1c1a1d7c205019a1b9c25c85a50f7a1ed43b0871f103a445413580e701ca4bec2dc80510066158c2818589101e205c84e90870e161c5468f937900ee34fc0bc8682856f27b4049868912c6042410280230dce12e42d2918f1afe0ee415b9181297a122c2468476856f008c2a683af07620d7c06682b7222226f46c18d2f0fda00cc02985030a461f6c2c490cf101e197491f842f09210ade011854d040a1294245848d056e48d422e90810fe64faa15bc35f040a008c06686e70972169401a832106920adc92293eb0ede140c3f6803300a643e43b987fd266623d413542b786e61b9c25c80230b4a0d24108820d0e6a16e48528827103a17f422d92b721f2047c15b826a8e6b140c291909f101e205c40886f30e2a1bdc69f8549000211e41bd454d8762081406686e70b4a44548f6875f21f21fd438e881d2ab6039c97d85b90066140c99a447786e6008c2d283490422083498e85b7245a209c2fe845b256e047c15bc2b705a611d4492445d840a008c06686e7097216941a492350e6a1c6422e90f90ffa09ac15b854c87731a244f6809312c6463c08480230dce16941dc875f104e445497d85b90a061d5a1dcc02312c60814066871d01ca039c37387f5099e546c25c8349231e35fc047880108ba07540cc84b30fc61e741dc8d6d08ed200606685a51002207487c911504d635b484c90d89003169497d85b90772426498746898d1221e23dbc43908e11a2604988931106042401189ed0b4a00d41908689233a081ca70878b0f061e243dd90f91046486c90b88d90a06283c43784a50eaf35b43ce9092812727b408486e70972008c2d2803506420d24049888310f21a24a5c919d040e5384251867b0f161e0c44387fd0f7617f48f2837308b64ae4442409393da042437380230b4a00d419080cd040a1d5c04985b7297a20049608827103a1c743dd90f901ce00cc0118af512c5024e4b18023019a024c25489bd0b4a41e43f690f904d601443b982050dce1fd42c184b9006a0c841a48e7506ba0acc4018b3302f223d2049c0230b4a033437389630f6e46a401180cd0b4a08143db875f04d644542c085830dce12e404987bd0e3e039c072805110be218a049c023019a16943db875f04d644542c085830dce12e41a4918f1afe0d7c0498057100e218c91a8d830e32128c33d87fd24021824303854c900f008c3af9115231e024c1af80cd0b4a09ac29285810b061b9c25c8349137a128c33d8d6d2402200c3d585ff100d218e3bd80350642008c1a48033266634fc32d870f100648fc47a47b78b0208143fa871d0f764b4c07380e50066463c04790ac8e23160c2d28205019a1b9c25c83490f161e0c3fa871d21f2546c26780e701ca4454135867b0066023429287110ff91d5e01189ed0b4a042406686e7097200d4190834923c2541497786892972467406f85830cf61e2c3c187890ffa1c7487c88230a521fac88a88d900660234388c6270e21042601189ed0b4a00d419083490212222c06687571362219c4b789e3097e1ba4a8292ef0406540c2c0878b0f061c743dd90f90fd6463c6bf911504d626dc0198051011e216c05981d5247e1c3a3abc10911fe00d22e1c33f11250426084888a8a4f11f430182e72721042601180cd13da169401a8321041a042433c896f23121ba4a8292ef2a06150428180ad0f161e0c38e90f90fd64454135806d00a23334292823b101e205c40881c1a10e1c2c37b821f055a15249888076821304240cb834100690426084821b13c504264f686db03260bd401185a5006a0c841a488950212220c4438879097e03540bd8659094e47fc1aa87b70b061e2c3c187810f7643e43fe917523ca485c29385c28213064c0cb81c105ea04244b745c38b863882084c023019a1b6c2d280350642541497795030b0202ac056878b0f061cac38e87bb21f204243f5911504d6014489687570dfa0d746bf8862966700d419089390326086c4b5897b02f61b7459949d78326086c4eb4b33a4f20aa4ac14af5a436479490b917b1ada1ecc3d5870d0f3e4cac23d90d893db223c4f688e712e6276c4da8a0f13d61b7401a8321004652e48ce919323aa1e2c25180a90f76273c90d8189075a126c8d6843929b5283e19f803493db008c44789db136a00d419089ed13d625cc375919d23aa1e2c4d380a90f7616648cc921a93db00d419084a913d3464c4b9485b824e04942a6467590b619d24f2c5a510892786489816a88831104089844a93bb019c72c49d98db61794172868523fa4eca4eac5f1087f10fc224489785ca225a4e8c1cb039e1ab20dac209227a06d24e6c7f90f1a543a4e3ccd12509271606c802e9277499449d490b8312242a4e1c439284e4a624dec41d040a450a4ddc46f1e46))) (q (q (ReplayFast.packedGroup 6 0x9e636d80230b4a0d243fe86590483237c8f089c8847f0544095800d029a00d419080230692279c49885a5047e09044a8819313a612ec4bb821b0dd24ecc4f78783126e1d4a120c23f02a2003449889e702560534049826f0046033401a832112ee080c9d982790f0627043b99285060e274c32a91bb135108fe011800d13ce16940a889310256053415b8093006a0c840e481cd02ea09044bb86e927661e1c3c1876d0536270411f895104de0af42fe925d13250ae63878d3e8537008c1a48211041e183c3fe94470caa0c7c4a8424180461694498886b006a0c8412d897705e64ecc9518e450f0e086410b876d0122254411fc1930fbe274c0bd88e8812302440e48023042209bc0be8241057a3e5c76486090a2600ec874415182560034011814d019a024c1f7803506420d24108820d27f6096c47c829b13ce21ac4e089770b4a12f410186e927664a8c72287870f161e0c11f82410e461d9c15c81d502ea0bf40bc817d060223a43fe85fd0a52181c93f82d3117a07640db810705560544289803725250ae6106821127f623e44e0811f024e0b2c17588bc85370ab401a8321004623e448c89e712ee064c3ef821b27664a8c4e988e913de07063c584a702f619643c0923282570034108820d05aa04ac247914d117a0b8c4bb412b82560b64171891a825700340e0829b0256256416b891e8537228416b889a838324c416b897682131074084812b13bd034691e896e801b003416a82e505b60b9c068400d8046053406682b7012600d415c8233046a097412d82f905361694370800d09b211dc82c81c126860f5a23bc6e100461694108820d041e15142a184770c4e3e14776905b1f7e3d5c13bc05104ed136676084e11d7d070677780dd0b71003601185a5019a00d4190885f1c8a13e40068eef01ba225a006c4dd09b200340e044f98d1a3b042d98ebe87af1b8401185a5019a0f5c31a85450a8611dc76084e18b66008c066802b0042009c00c868d1d762564211921488ef11dc248c051038111de0118349042208341078f291e623d6c1358d930ac637ac3ae873b0b921ae213bc033011a158c13b937904e209cc87442778e9a1d2437e827709c107066f580370e761d0c0e0873c87af0844106820f0c4e3e1c82e8ebf1f860f5c7ac429b806a0c8443489730dca540c3c3883308ee263c14d89bf08f2276a14dc9730c4a00d41908211041a4fec1bf82f313b60ea409b84152326432414d4477842208341078f851d7a416c7df8f570c6e0f5e287856300a2171217cc0350572096c12e82350bce1794108820f05320f5c23b82f91eca18a47b144779da218a476743d79f8218a47de42b98572179c2f282b704ca00d4108825d04b60c0e14c8f951d920be63f2939285730adc132814d01260fbc01a8211041a3e5c79b825d04b6401c76c856327261cec39f909d210e1e744098d1f26fa09bc7f880291fd60ff47fb80dd0b0a3a7411b900484cb08441078f5d05323dba0a6c211041a0f5c0a6889104ca21d49fd82cd229a22142fe886d08fa0b9c15c84fc84cb0994443888f029a224437080230b4a00d419082db0c0a4b3c43b803506421f7c10d887910de224c2f28659094e22ca132c14d11220f5c0c9826510ed0ae601a833f10f20be44494265856e084410682b910da0994173887527f6221423e90c085730adc108820d0286453443a82db04de3e5c79588c30bce08dca6a8e8c829b0f5c47c8875029a064c43b8265025621f2132c26f056e00d4108886d05b213f47cb825d067e3e54449867d1f2105361eb888708ee12ec47c8875056e00d419080230692084410788cd0c9e0c0c11b887704de4a140c087770ef61db48fd886d05b2049415c8e8d1eba3e3c132814d03a911de44388f910ea0f5c15b8477046e124427e88cd09f113f643782b700560064436811d0216239478344f9806a0c84108820d041e050c3aa816f063e041c43b826f138e3a34795851329a9124647c887505ae21e223bc3d7056e193a1ebc88f006a0c8416a823510f24ecc12e87870f161e0c3c2876d0e5620b41eb889111f20bc443a886d08ee21dc0c9821b0672221c449886f091b05ec4a0447790da04943c187730f0e1db415b8035064209bc94294470d5a221c442817910de1176a9086bb1ce50f5e43c86e905aa008c2d282b7006a0c841eb82eb10ea181422e888508ee224c19d8877259e221c45d86bd138511de01a810d0bca21dc0c98339110e23bc437445d80460d2425e94470ffa21dc0c9821b110e196444943d78c4a21e401a8211041a21b417993fb110a180c23e82fb05f2170c43743b9818646b215bc03509fa13ac1eb85fb067e00d41eb825d056e178422e848d05fe22044d488d308ee268c37080350642008c108820d077212944cf8193127e2574a8191d505ca4d7c3c3819d133a1d9c6c793fb1245123604980350642276c4f4829b8536269c245c42325c111de10281f711c5117627584fd07ae17ec15b89590cf200d41908023131e1694374887d119e264ca8291d5231202b417285452a7e4a8a1ebc5f507ae263c15b83d7131600d419080230b4a1b9c4ac9193129a081ca70887d00461e2441188d9132e12a4388445b841246b408b8960885f1b9c2dc43d7856e024c01384f9025610bc17f845b0f820dfc22e8615281e4ae40f483d70825) (ReplayFast.packedGroup 6 0x7b40ef81e71bc60c0e3a78301851e371a17fc2d917c90bf6023811c857b229c1a04193993a064c56d429ba79a0f6212cc22904b109e626184c50795096611a82591c4a08cc9b783f51a1209de28484908483115486c423f898222e43e684a509462d020e6cd01053234720e0d36f1c61069623c8c8e829b05345a0419388f6323a0c0c20708f2180c2f941559b8a11546de40d581aa05540d281810d92077c0f387f729fa069415e84c1032611e42b341a589820af40d281c1039a2b420d2c1550d920354360869f03be079c92341818d92130c13b415581aa0af40ef81e70982131410c8cb50372041c08b824108f60804093818102aa1c8c3f8912114ba4faa0c0c4c1057a060410c40d5857a130426283210536069419c833f04f232d410386eb01aa329465e8c2725e62fe411f83530f161fd417e824108f650c453042fd83da077c08b82ef02d908fe0d2833f09820af40c0c27903da077c16a82e3030103560d2833f098203548904181a44e090206ac1a506720cfc15e84a3185e060433184c51956130413c86eb196a0a6c19085a32a1a300415984170b461bac1a180d521fe037c12082150e5d069614d86c90d82069411f429b86420af4260829b056e159c15e81930382130423c82e5039a484a14dc321057a1304262833f04f232d414d820708f2180c17285f3242632ac20b9120857b1b240ef81e7057a30a417e823f0672169c0dd42fd8d921b040f3833b25aa095434f42bd975a298c17a82fd098232dc2628ca703da1b3c65f84270836393c2438e41295a0f441e9821509ea009414582bd1b850bf66268b0105fe30a42618caf06860bf419183011982180c37283030f060d42181c4c1196e198c2628ca7096e1ff42d18cbe86032c0417e82ff18521b241808cc30fee2c0417f8c2905fa0c0466186c90d8206962fa81a48603130465b8181098a329c2618caf25a22fec8ac8ae1024e07fc95a878b256e2eb217fc6c903ce0c6c19d8339047d0bf60f686cf05aa0b3c16b8bfa85f30b745fd42bd85a651e215bd47116590ad68708c5105ce2af2159cbb309462eaa14dd2cb199109e662584a318a509de3fb810084cb049c1d1424198de2b7a11fc4c1043708646618cb7094e2d2210cc1d1169e128c5a341d1894a12a465e41cd882e2d2c2528cb8838313042628ca5194e12945a14193995a321a0bac0c3037905461738638829b51ac595412b8b1a164c308410982122bc423c8ae8821311ec9ec40d198f611ec56740938ad60d649f0409181ae03644a2405581ee502a015c9bb027611c2011c78910461b6c2d2841d23c24bec38885b88043084410682eb229900360a680210046239c0fb8151125e08fc095800d056e024c1f78035064208444b9825d04b60d3c3c587830f021dcc015826500aa09bc9038f970a260c0a02ac94f0326086c4e789eb108646ca015c21100560064119823505e204747428e331aea152a011c151004224bc434823f0256053415b80350642008c4b9825b06720cfc101834f129e27ac97987870f0609bc32d89bf0eda1dcca4f8305250a0c1c359860d139e391410b80908043008437386e912dd00860688035004609742d2823f02a204ac0a682b7012600ac01080270032015448d921504de0bd401a8175067e1bb437c88cb117607dc4b58663021105d6137897b0cb649dc4b382b5021205d40c0896b077a37fa084c023019a00d41908349060e1ddc3bd87790efa1db43ae88410212074435a82bc821324cc424405581a20bd401a802304b609742d2823f02a204ac0a680cd056e024c190834904064ecc9518e450f161e0c3c28773105a04240e08341039a217449a865b1246090449484bb0302075497b805511ea17a44a941cd806a034417a82b7029a04ac0a8823f0046097419093b30f061dcc08481c106821e1c3b685a51c8a4a8c101825b0126086410b9285039a090417f8986848347dc1de86c50d760fa420a88450a8219220e6c03506424a1413782f506820084013899f111a21844d5865b060e0246048823508b9070601a8321067e1bb446392851176237a084c12b006a0c849d987830ee60bd412e8151056e065c1a086ed0212248c17f891e821305e401a832104de042418340d1806a008c12e85a5047e04ac006814d056e0c84068833b11921bb448c89390dd24ecc0e088bb129107063c18023069212ec0bd89370ffa042632a869881a3008c2d2823f02a204ac0a680cd056e00d419083490422083c068897b126a255410186e927661f7c4eb878b0f0623b425d817b126e07543fe81250caa230418f82f12a321d52068c12b029a00d436d80d112720d040cb89070381034611f81510256053404983ef0422083c0c987df021203440ba831f0caa1b1c0e6896b02f6232a0e6c1cd0db6008c2d2803506420d249d987830ffa183c12086db02f6236c0e084152a3e233a0e0c02325461694066803506424754a82919f00664cca084c0350642008c48d8929118e4ecc0e092a281a3008c3ef81930db6169411f812b001a0534066803506420d2413b82b312d6232c25d81f7094e49a4398896711425594216810901a109de01185a5006a0c849d982770d6a24da13bc03506424ecc3c3876d0046169472282190f064a8c36d80cd04f2074425d81ef057a237c43291d52a0a46248cf858304ed)) (q (ReplayFast.packedGroup 6 0x1f7e21b92968e5b042c39647cd8782103a3e0cc450bca310a390cc1d0e422fc23becbed159a01cc63b4779aace42ca3bbc007072d1dbe30d82588ebf12a49eb402b837e00aa3a4c74918cd1d762b7866f09fd1d4e90e861d09fd197632e8c648ea3181416d8a8e8e932b2c23d8c5e8e6b0e1429f47319be201da35ccbe50d723192390c10d19351c465088a5b13f24f7452c470f840227da2b6c67309fd0b862b682e117c1186e30f861b09fd035653a80d48e0f2654381c991093d1be62bb82588daf190432282588d9f0e7c55a41c1838230fa364cbdf05b6310a35cc2e11589051e35c814f028d18ae364862b205218b4812462b8c5618c4813439392220e4a364cfd51fa218a47e646c18a7e245a35cce7f02963a8a0a3c1471e191ad674b94b71f991a6e376869a8d5b078c0ed81b88c971b1435d864a8d47149479d46999faa0aa47804283850613fa0b3c693086d057e0b3815f03e51a26a1789468ceb26340f9466381ee00ba09cd3c9050e04e4304424d84fa0934017465d85b62f9232ac0a303e518e6053802e8c6f265424c460f9aca4fc4a50460d98b20b7460246098dea0b44297855c8bd71b2c24f45e9aa9212022f3c7d7090109061e782408bb7158485e43d78146027c1eb45d9a1ce0f62188c30d0622098a2e4c39f0511171e34085868b8b158c3a840b5932a02d22e1d077234a4eaa2d3c5a7053e0a3c77c45a79e0a0a5c7c643c5878a126a2c2c4a909462ce222ec18f018b062c01740658092056c0b0845d00ca03140d583508adb0b741748bfe8ad7076c8f5454d939a4e3a29bc0d7085114a621c955889fb10e496e44f9861641da032c00d08ba012408780c480c3019403081f289c3105c50144dd835607ca26cc0470989132e488811b1cc1028605081f287ab0bc40b743d387aa0f4c2bb849c800f001c4ee4443800e110a262c00726ad130e003856c8983001c95944b7800e54b2248c0071c1911de003950088bb001ca254455800e176a21bc0072a550fd6003938487af001c85b43a3800e3bf21cfc0070bb10dbe003907481fb001c07e436b800e24b21adc00724310d4600390f2860b001c29b4303800e1a8a180c007124d0abe00390aa8527001c85c4291800e429a07ac00701e90576003815c81e7001c0794259800e1b5a0f9c00703e502d600385db01690906308864c847f001c0d59356800f001c39041ed8baa4e020f3c47f18b9077e39e86f7266d07360bd9582838330ec23d8aba82ab4e0c2a440d5940627fc23c8a0680eb004c9354055808e021464a400784b201540038e2500ea142401f92e91ba901d602a82590d9e07b400381c106de08541688e250a120fd44e58075088e1d3c6938dd51bbe36c41ad83690b8e172c3c884cb1bb5015612c86cf03da001c0e0836f042a0b4471283f5053e272c3a783010c620a3c6dd8043249d01369d58448800f09640f684c30d9e131411f8155000e456c1cf80d505a2013402a81c1039a077c02181e7051e34020f3d3030609077e70d8d09029e00dc03b41cd8e1a1e6c985828f1b75070611f82a10381015626184c10605001e003823f00aa0a3c6de4055800e38240aa823f04b207b426181df0d9e13049d584490e9e0b44985829d0f3637cc3a2823102e2015485d8d3082ab001c11f84c309821594225801f160203546a782911b79035626184c503e1001e06a8007160208fc0aa829f1a810556147823e81ab001c580823f088e03546e382931cd9035611b81550482001c6af85bd088e2c041b9823f01aa079c1d283e1039a347473c814f0072443c880932a839b18b428883690f2e206c2f582931b9905561208155000e111c580823f01aa079c1f2835107424b6401e879b0e1a0732120c007088e08fc1508e3082ab001c6af84f50b7a1b3c12c86c1088e19340f68b01059e0dcc11f80d503ce4f2c0aa82411b763674718862d120a38ac1ed83a51c2208c42638d73055e302a120c0071602111c6af84f51b6a08fc1a892d904821e6a1a8cd3d0526348a120c70d000e2c042238d5f09ea05546da823f01aa079c01e824107da0e840e6d523039909061b980d503ce0f6c4b441559b6a4f2c70d8e6d1b4a34cc6ac954f007a39ac3cd8717264e09746fd4007800e4dbc70d40078896112411f8007045a09640f686cf05a236046b9874f2616260c6b340078892112c1b9825903da1b3c10a82d10e9e001c86c83510482055470a82af00521d343cc930a86a3112c22482590d9e07b410a82d10e9e386c6e382af06a20da421b879086a3145470d40078892112c3798791000e4c2c70d40078de61e443d186fb04b21b3c0f6821505a21d3c1b9835102aa36ec6e2836906d6135c00343518f4e1c0c157802886074eac13cc74f089108fe12c936f1ba907c6298839883cf0964261823f03ce350c260829706a236c20f3c25904f208fc6ec81e703e207b40ef8de3045a35ac36782d10d820c0c32684470e9e377c6d8835988aa090498f93068607096411f81e703e207b40ef83d71bc508fe116830306b20e8c12c86cf047e4b6c1eb423f898208fc08b8ad315aa128c56d43d783da130c0ef92bf046e05c21d1c2590d9e07b416884c305b22fc423d8bee86b3130c260829f051e35041a8d3ab08950c0e181829f1aa90c0e11682590d9e07b41688303054239b2182c25903e2) (q (ReplayFast.packedGroup 6 0x4dbc7dc4aef8be21a3c22189ae92d725ac577897692d70a944b54359a01e3ce48048f9906b2403257acd3f0166023c7b84093852a024c01d80431d99024e9b78ecd1f5a3ec47da80931ec12bbe14b8ae9a6de3e624b5c29526de3bda320c64112d5268e1538fba92ab255415382951f7d255681382991f411b4636286cd0da21d4a497c8bd12aa0cd4497486d934621b22bbc57721d52b765c982e7152906d619394b8814302840da4ad397d631aa568c6eb039927ae371935513a71b8c319435b86b627ac4e9465d8cba0b5c1728c0a9593244c0354ac18c364712050c0bd016e244c89c409d813a02824e9c35b13a5193607b84908817193455d82d917bd0366207840b01b20e5a558cc5318020b7457342f985f23132351c5230d4529ee1ee88be899b081426648c794f60b944634a7f854e3f9a53dd3e5188521f60f4887c94d329ec5348ac494f70b9c1718c6494df3134a678cc094d30b9457f4a65822606ac003802e94bb030c1f64a55894e339a50ccc51189a11fc55e4a0fa69250824f7c5f10bf213fa46dc0bd016e232a22ccae715ba2a1422c8ade914f229c46d49ed9f160a647f349eb849213fa4dcc0a712fa26e24f4ce9b02923c124f3d36f1f8926eeabe89ba93c736a48ec49df8a62104a4eec1dd03d605c24edc1db22e51dde298877693af186c16849d3a41a13fa4e7d4b318e5273630d82cc8af315d42bc82ae8bcf1e5c31485e69397108ca8f49c9854e3f224e3c4a325a626f43f681cb0fb645d24e0c5a5297926fe07f831c937740047e649b781f60a2a4dac289037e55da44ad2dd037e498a431c89510c5102e4a5840a9357531c1ab89a9a8ca33b24cfc99f188a0cd459549a7a0560de47a549a398f230dc1998b34933f0cc41978b40933b305c1958c66932f52748cf48bd917a265c53d841b19a9265e20b841d14dd264e2d6845493231bcc1bc430d85860c340f949418b1e2502458c8b118a60cd459648b1865e22c23b7c6930d1e1dba4c7c6ef0985262656084791591261e1c083bf09fd260e270841d15dd25ee2719162917b29fc677841919b103ee07d88bc92ef4dbc78441558a1205524b5c4c312d525d68d2907692e741dc224496b8bea558a37cd42f086d15ce2b986f8927325ac49c496fa6de3d1a4b6d3152ac525ae52e8a65083232a245accf91169259e5d4847b1759258e9b7903092bb03dca5544e1940a13844fe495988f629a24aac8db083a105c50c8a4692a727ec571841d15c1248e271932e8b77191449144b78b7612da49fc043127d25461fe93232659253e376869c929b0e744b6476f869a1dba4a4d01f1dd6066c78f49418b2a200230fc61f0c42186c1df8398927f00ec01f8ec29273298c653841b197d24de36286bb0c9124d628490c492670ccc608443f887e26ca400c6ed100124c68669145136524be5a98a1708322d72496c94b082124a65a58b43082e2d22493c61b1195249627a950a88fb27ec533847d14bd20d641a908f1ad9248e32084c3079d0936107824c84cb11ec13248f1882e23c2393c1f90e4d0e4ea1a8392875f10741d7491f807a494a446c5dd111914a63388528878b06441e2491b8836463a48cc08300fa241e006802e860b08541824459894e11621fcc41b07f12296452949a8e4f12ec3934905aafe3c8a2f1c6e10bc523fe104950691f308444ba48f5854a0a9c783428383160a0a2e0c5c1227523b69ce93aa91d33bc414b8f2e91bf3124628486190c24b9a396c1f50e59236e46d833111bd229e453832f066a514c63548e798a612a459648e5859e507c48a485f90be083416548e3a6de3f6a46fc3351661236e5b0832f18cd233e16582d10422186a465d41f1311232619d90770895231e1718ad88d931b2416b945691870b9416d8be0914b264ca3b88a48d73348435c48c185c60b5c558464d85ae0b8c55542f985f22b8200dc01b0c990a0e01a8283063922f607f81f2917322e41978329182d22e65988323164d22ce7248f0d052e3e82456cbd516d62f4c0868b7c8db31b642f286348e431c8464e428384920a0c18d421d843a306a453cb3708f22cfa450c91108e5226e1928c22912b4fa455d4219831a08622b2cca3167e1ca461040fd889603f42b248938c2a55ba3a9c75304b122460ff852186621482447c61129e5200630888010d1e0962446c30f050d17662ec84fe91170c3c24848878d8e1a7a182ccfd06092216730811b10f9161645c85851682129464b4883806a06ec0de8047131922064c8849a8bd707942f5487d83c2029c48a4879863a062c2e4831890ef129463948758752518225bc4b72a5e13fa421c61d0a7d04ee09d88428e6b187439a43d98bea5452051c0a313220f62437c387005d03ce489802f01e605b2436cc7318f22cd4254886b98e6464c61b48698a5e188a433c86715b22aac16f8aba90cf4cc416e82e917e92196a97822690c72b14a5d8c6485c34c8417094c115790b861708cb290c30a7c1508f2090bf186c167485d8c364762388c71114a921261df857c908710f4238477d954252245e9466f8efa31ca31dc6e10c7515b628c869108ed0c7e18f866f0ad9206e28c84370bf502d605a8258902f2d9425484a316b1204636686bf0c99203e33786731349040e08190be900f1b440f58474900719bc18f48018c2219223f2c4a9165d) (ReplayFast.packedGroup 6 0x473c5a6475d8eba0c7263bc09320d631be0df844898d7040443d4c5f884e24e443049afa2aa18f44d74c5d853e0a741508f108e0f248c6b4870697eb00341d38bf5075531268ae822698874dbc7f0428385120a0c1434c3b845a4f8a61ac22305a130be2a98c2d844608ea615d313047530a6a278cc2984b0e142374c19a9ea0bca60ac6af2395304e76f80dd1d4930462d185a5153528f64ce841d1479302e0c280a6947728ec5224bf9881e10342d5839697db035c4c7c94b081d227e837802e8b37263c2cd419f833e227a5e2c1b1035a0d4259cc2c5061e096259bc0d70821292e06b8426850b0d2c14247cd805e035c3e6488f911e292a577cf17052e3eda3c7c6bd167214e43c74a658d262bba4f0c1af14c9264e21189930891115622a84488efb1df459b89e115492cde3be9489178901ae838907300d5223e4478a48965f018c06d419f833e06847624b298d1e1a4c23b49a3a90e11421cfc39f13452c869e38cbe95932b240174ab9828210ec8594a5594aa33c255bc5a314d511b6236843a93c311e423f8a9c85a70b4c98949c5816e02f40174955816e02f4104810f13c124de60a8265156d10ee8a2843b136505761c1815c92670eac20183a6913702441c183fd28fa2512388c8b9185a237c23c83231849190683b8da9089110fe88c9296829b053444d893305ea0cb40a64359988232841998b3c81eb0dcc6bf40d3a6de0d62049c23301ea08d404983ab05da034c12a825d04be10fc4cf92f507e217740de443f846603d411a8093075609741148beb087e1b0a2ddd57106460cc455c443f806a300449b851f0b7626cc21f844917da10ec9d54093980203d43888645046a08cc176822904ba00d412a825f0b76190428f83db0d8224dc4b58447012524de9b790131e7209dc74f4711846a03d4176825d04aa1c423a4c32b06461d22388c71108a24a045f64905838a2fe210ecb2116520872447c417083a291a3b5d0211d420aec80c4711926e11240df83188d831d3c0df844a85a74eb48ad415d8236044c4c6863881eb09743b5815d046a03d4179892f111e034c12f899f17d629441f283bd120903d612e80350ed616442cb861b069a223c0ae80d30466095412f822905d61bbc360897b0abe03d416981e103b204f48d589430e211b0606982eb04521dac447815d0466097412a825f006a16442cb861b0e22065c83981bd0226112416985df20ee4e744aa8a511b6e2fac04486c08e23267c3888c0517d603745288c291d4525564d9895508891dae0ae825d04be0b544e281bd022e1daa4e2c0d302ba1b0c436495587163c8a447c0d3111e0f6c2c8859702ba097401a825f08522714179861b045208d4597897b0b5614fc1c592bf0892170c4aa4b2f806a16442cb861b1366508c482907305a6529c2ef8448938b0574069888f04ba0954175892f138a25ec4828b2f17d9271612e888f125e00d40ae842901a626cca118904925f045c0ba4905933e16145b0488f82ba10aa3efc41b18a913862708aed08362bf23b7c41d102d0576119815d1821064645e92af125e17945b2415d82ba164411a8233074e538c06986ef032217ae60087de832305742cb84490b220f6c114825d03220bcc48285c317d90646224825d05d606fc5f6415d884e034c11a823304ba24941d3840307fa0e0c1bf8035252e112422880f9088a170c2f589550202242c0b18945023206440ae44fba9021b743738cf28813302c12c40d781ae2712148c4c329c60962069c23504ba00d42c78595111e034a0c5cb2d0652304a069c40905221a4c12e80350b1e17c459b85990b2a08cc12a825f0afe034c179834d0ede08d4577894b10ea29444b140d397de0bac0c586c317d6034c27d4bef822e20aa591c3231645062e8a792d50316519a069c0d3186d2f7e1198c109087252c421476b939e3062204c235166e1022361d06918e91b069268bdf04264dbc15387431b223b9a27dd36f20650a461198b37182208d4114825d09f61dac224845101f20a4434e8bef0d821b2c33586690cca1244222838b185d0a4616a82330b322cdc6088c1908a2112412e876b09f608a401a82550d8630ac17981bf229e0a44617ca5113450a4608c811701f2024414894e7081d30ae93f89ce98534afca30838b28792cde2c785990466097401a8c29046a27bc59b842a985308d4224858f0b321654119825d08562cdca088bec81a7034c1918b2497db2c9c9b78bec8ed71afc3b54a4191da41da069c329034230ac6148b7701a62902613cc37065e2cd2610d4690f2130768e78b9698371afc29f44fb8d7a13ea60ccc3718ea31cc2508a4e982f53749d148438716210a182c305135d268e4d1946e982308d41d54c0b860a16b2602d36f1db530069b78cf497ff029c4884bf9a35600ba5fac4270c730e0c20183fd0c71070e29281c296671bbc5994bef806a165448b869c97db3e6414c90168bbb4a0455a85dd25611b0601a85950d812fae9b7900a862b07cc18a89b6922b245416946c18d3a1b1c3604bdf8a2a144c284904696cb4dbc80b47d18fa24fb25b0d36f2021226e44d8c44933b2674198832318692d6609b847316a71af459c4b3f8312126a3b8c3db0ee12cde1d58b37074d2ce636286cd0ea52cde1c08426966716441c293e7073e26ca597d39d251d2c9e14a82a71603)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3282311c57b062d087e292821e8baf11ac29c85d70c451c1e28788188887110c1cb45bb8b760cbc591463ba29618ea34dc66b0d3505ce28a81728df30834034802e8d130ef420745cf806a1d722e4cc41297232622ddd47f165515c614a82a71d29153e16b82e5181913ee4358b3510ee31c2262d1b5047511664268c4487031f3c1c044558f9e11540fe8a4888ab1f3c1c08ac488771f9463043d3804a10f4450402b9e4600aa1e8c95d05090e7e4478c57083a1f7a1c0c2050e1d0a1614285c886c70f4c24d4345867236a217fc31f06810be65578abe85b31d544ed80a685a736fc9bd42839d7a0a64749421984ba00c20e8c6bd1835031618b9371018906465458a87151905d60f883a482bb1844328854f0481034e7d1828f1f9d00c60498030810709f444f404d851a112a018c031009a146c12f8255001a020c2cc8591252e157c2e985d102ba034c11689cd02ea05bc4ed8755022e0464088849d137e06444f38b6117d64a943b7865c82eb0034026851b0062020c2cc855f0b220574069822d139a150494b85cf0ba6095421f825f155221ec4f389bf20e605d42398107133a03543a48ce30efa13ec20e820513ca24da0aec5990a36157c94b859104be0954115807d139a05740428aa9137e279a0aed07102ea220c36881dd0dde302c1e086f881a708ec1d583a708460b4a041c031009a00344b6858f010602d62a989ee81070134018896d0b1e146c12f8255001a0c1411d808501060ad443d89ef0be202d452086c112d604042238930816b163c08081151086270c1e840a386460cbc59240318062020c042807d0456156c982800d2aea2504026825f04aa02d42c883cf0c261cd41ce838107ca003489180a3063a034c223907712d5034e2258da9091e419c45e80d302ba279c5b084c711820bfc270415d917a26742dd8a3d12b1034e43d82d910f60a3c7d040b58062020c042807d0456156c982800d2aea2504891804d0a36097c12a8923124a35a405a82832ac64194006851b1ad2249449185e10afe1c1c069844712d5034e00680b52aea034c0ae89492abd05760069375081e2fb4063907128b608744f38ab105f2389c10c834505c61162069c94d073a41c410e80d2816b21f437a40318ab608ec1d3853d009a00340188591079d00c62ad91232aea08ec1d393130c2e45741d59305001a2504026825f04aa109c0189159127a226c6d440318756109c1d3837f0a3635a4ab1800d0062012c225870327560d8a018c93307560e9c006844702ba15c410584c5006222c45b081d1180a2bd438b87150f361d0c9859389202501364e4804d0b3202d20c8c3db073626e205ac25f139202d40428755009a16444ee816f04aa00343c7823b0aa610ec4c983a5023246b408886ef032243b422a41918dde0134006897d120a1a240c8839e93271bbc4c949c98ab6193a3c7c00d042a08b41158cfd22ba193c1d583a7016a013429e93130b22165c3c7912916664762182c5f10d1e1a4c18249bf887e087216cc5bb06560cc416c8bdc8c1b0a7453f434d869a368c835423f939218320f2c1e5047d268608a941683a307446144951873a254228bc6bb0a2d24c630e8c2491170f6c9c346638422198a09cc5d5027122160f488848adb1a542b6423f83ae08fa34cc33113b1170e28d89a08a2f1b1c44544d985423f120f5c42303d511b648c83a48877145c201c55309fd07ae4df87cc816b095412f804d016a2f7c00684510892100c21d846d03b207a40f5907309b20e92201d06b0bbe23b46d1411d8d322d7c5b384a316b502d602685990dde09540498423001a047404184032892046c1058c01089202d40df906a816b165c2c8861b157230bc2d680b4823b0f841ed84511346112408e907120e6302c49885c320d5290643e89d693930ba45f149bf87062cda4d7ca8309a125260f081e917fd090e0468d3f224a090a47ac0151a951b4608d8113005d1a6652a84a9094a33aa2cdc289137e0a1a0cfc19f12911306089891888070304025436390fa0b3a0a7c14b029e3a0a07fc289050e03fc899435b85d605a2181cda3156a04d4260404d81260132050c21519fa0c0a026c0a1124a0d6c8358da3009a09549588187241a5554362825f06c62ad21b2d36f1fcd0d8e83580f720e60b44115811b17e90d6e1b1804c869b317447a86988143024c0504281810206ee03d802e822b1af436840a1809a003483581bb010a028412a825f245604520ddc04d20d60d344dd8255245641dc95590b30201061604291fa822b04541048da325020a040c281ba869b0d94026429185220a8481143158736104a148c9c92045071603e8221027a0712026c09318ee41ac0268c5f29da0954520844c809b024c835835b041631dc1a68055009a139c2ac859504760eac1d386ef058e0b24213829108060c52026cc77012641ac02a8c2f069a26bc492859b1b460954310939d009926be2c7943e8e230814a03435b810a31dc04990610eaa095412f906b01ee046463d8c77010a4184049825520d61c4495389bb185e1d54006857f06b644cc4d78b208e2331dc0429061012641ac07b825f04aa1d5408c871118f715645fa471198ee0214830809320d626ec61782550eaa00341ad858f226626bc560822d0e2218aa1adc9250dde525c1ad8da29643237c3888b211762) (ReplayFast.packedGroup 6 0x1bc008480787da0fac211857a8ebb0bdc2e2426b8b4a09aa388d57721660a22367c0132519163e9a686ce8aeb00d42c7408f8a1e023a296c5750a59004e600801287a7005c1e9406598020192149cc0105251b2e2cc89128b131b342c442d185aa0b42344c61d0eb911561c084548a2f1b2c28b44dd835e300426e44b7840e1c4206cc94b01b1119e86f89aa88cb10744e341398a3204e21b7c04913c10d2e1a5887883b7201c25b4131831200348fc91f7077a328436286bb0d8e1b2c59f818d19321a2436e842d0872076c52b8c8b082608141b981310412119456b4131991610b400691f10eee07cc1b7813101722b5c0db8467088e192464f46898312105452891f7077a1b1c0c6868903b7076c8f880d692b34dbc769495585da55e21a3c3471879249e16b8a34910f221c8f946db85e2193a201c5590805164e37086db1945006e2c984770746006a48fd06d09fe088c14449138432244c48f86c3186e31d44938b350afe3072493c00f04be116a48fc093064230dc63a86e90afe309c0078c730d86081c527825f172e08242d285b7104e033438e907301ce01b40b84913986e31d4374857f149e080c16a83570f12208c36192fb172d241607390d7085d15562fb85550c9d236e56a89f9083a2b5a462cc3f083a3102449c5090a2a40d2432c8650dd21b7c6634865989e1b6c6294825a24655d42be476f806e084c6a2873b0836264239ed54114a1176e11b823502dd121e243875683fb16cc2849393104a1cf426d8e16811f023c9c985db0ac22414253870683bf014c01b876f0426214415d81df03fa1cec37090a92a79214e1478b0090334dbc78d481781ba2142400c05326364c3a3a3c1e303b606da389c81719c90b368ad82cc8cdf506c4ef855c85974c4c432413d827a0b2a32fc74726f109ee32f827b24a9195627f864b84462b020ddc51b165106e600689548307082400681b9037a446c04b8183008a06ea0b6c209022e0bc40b68209001a0ce48b09147017a244a320c11724e604cc104800d12aa45822eecc79066230da18bc1870bba0c5a2cfd5751001165601d88b481f7083407d82c70caa00ba2c7c45d2265162635e82c505090b7e374834305be181497681588317128450940a38146062a26fc9a50c9512d6054922489672d4c237448983b607a40b64473918a46d213bc52504ed118612e906a83bf14240ef8dea887b0bd497f44358a12014c3b741e58e2a434a009c07500b2004c0f281af06a107ae04690850e26204c68f80b3065a3332058c65b065a46fa007c58f05a2092c018833f0cf2065c0f58de51ffe37847ef8ffd0a1a11cc76b803d0a663fb47fd81bd088e362c7fc836d123e10f43c8879b0f2e1e547b58ff30f8a1c5c3f388130af602cc05884b3096a16242c383fd001e546c24486e709be167c7f487ed086a11843fe447385a207ac7ef824b1ffe19e41298f6b0086214a21ec50d0b66431a0f5c03108e6224c0f580b7017a030c125833f006a488c35388a1087a00bc37c838727c61b0c337447384960cfc91181eb018600c4ab7810083d7163c1258031067e00d491186bf20e606f4ab7811b0226111c6c5847302024afc1f581eb0af6098a2c7c24b21c914ce04792bd2442483a182c3a707fa0eaa168c2d115520cfc12594f685a3092c19f80350d4217e491185f51ca20b4411189170d3e0c1406182b4862b2b7417282e315490c1619f824b244600d4415907302360b3c041864085a3236c83982d08497166410c842b04be20ac12a922b049608ac10c92f10b321b0c049858f0b2a0cfc01a8047124e4a04833424b867e00d40188599012608ec10c86c308560c1414840a584a648aa018c33f0062029435041dd862a103a052c031067e077429982631056111c6c5824b014a15ec3e7c42307d9092e19f803503ba154c018853320e620ac91182630ab608d411682d117de27bc08d8aa904961f3c1f58c6a8a6708d42994725a71e11fca0e4533867e00c4911822d11b614cc01a81dd0186156c392895915522062072c0e508c611524acc0b7017a1f3e22388a08e4b0cfc01892230e4a14cc01a81dd016e02f4061855b0f9e22ce353886f87a621ba40cc1011031229651d8c4c8f9f04044594725845a00c419f92230baa094c11a88db01fd14ce19f803503ba02dc05e808512264322279c7cf06ad07762fa85190aba14c4299852f1a8e00c419f81dd20e62fbca618035046a275c554881883bb030c361842b016e02f428c855d067e094c11a823703ba48ac2798da920cd13ceac584f303710776298852f041222944b14031867e00d42ca858f12b21a4c34780310bda4d44a2884770a5e1c940ee92468bdb17b44d24959867e166401886c3012610ac148494d8dca18d2279c1e3030613ca4a4c66b275125064ab82f2926f53a41b8490580764bf498b48c19a7e488466648bd9e820a64796489f94ee29f244dc1bf25ba4a3a447c3ad07cd221e3f981cf23151416282950e82eb05d41d54883a83e0b342ea84fe848b158c1224877807a301a435d4b511b104ae46c91872339006e376812b0b1a006a421cc4d05c62b8240ccfff15f63f7a35fc6bf110d131698484c48fcb15544d647df875a246a3c7d08301c51dbe01b93188ebb0e2c23a47498716268239ac5a529c114d629a90ec8e1f310459e8c9312e2)) (q (ReplayFast.packedGroup 6 0x34dc3d9871727c21f4a1ddc39102ce0eec1ce8d071bd62a321ddc73b0f3a0eec705873f10261d0c3f48715213a0e746838033151a142424b83db1c5238741ff8def04a2366c0468ccd1a7e10f412244978e761e741dd8e0b0b16366c0468a8d073a341c28487430e2a427439f8033092e38a42b18245137e07ac69f82f50cf24bfc6f7449787fa00e428d888b1ad24e8c223915e82cf381c0b3887e87ff12ec25c81a10d0212c20b3c039095e14642b787a70e8a4e4c71485111c160f6c6b4868f0d2e1a4c01a83a32ad6125c60b83ff02cd15be240837d1ae208c468344af895e13e627c8e28895f388c6c387a30fce14442578e0a8a231e843d683ba895f0f6c01c851b097612e46b486790d2e38746f781a1095d13e67118d870f4e1d142819316877712fc1dd937d1b36095471444dd9b0e0df468c44ab888e00e2210c5cb01e24d4a1c8d36f1a590dae520916484af15bc1574113897a12e40a48fa906f900e60898e2f06d600e440a839108421f2412b84f9147638bc53d81b3054e3802210c36b022600e440a839109f228ec7178e710eb6390c53d81b31479095e717851106e21e5c3f387910f3a28ec25d84b90f9212ac723867f0776380412b8daa87230dac08980391c5e0aa451d8e2f1aae1f246ae436b9c5e28ec7148e1d0f7e382c1c88d2d09f2114453d81b30841044e00684f9072228ec71781131a5a38a470e8d070cfa1efc70583dd2a6a0dac1548d4886d712ec25c8197035606bc25783510fc61e743e287a90b7e03a4709423980b6016426e4113909e003427c8a3b047239c468a862d1aae010c3ad8e43013629ec0d581af02260daa11cc239147638bc02187c91cd108e651d8e2f0bd2346c02185e71cee08e41508de88bd317a4717484f808620523e4c5110f9120567178511072228ec69d8d350f9324dc9bf47a98136026453b47958072010467d475ba7aa551a2f4d37f0a171f9c3cb930a87230e4427cce2f14761bc442c850b0b9a4dfc3f38815054e4d1c14c890f0eb613e4418450b8f9221621c8ce2f0722142c2f4803d2a960dc43cb87e726fe395c2f48e2f072200f428583710f2e1f9c9bf8791213a0a9c14c8dfd1b9241dc27c82f51a3e369a316c2a91c5d17a61c88e2f0bd2384c3e48e1c8bd338749bf87e7102a0a9c9a382991bde366c27c8db889b712ec25e84b92aa232ba240c4bf097a28ca1c8ca3b1c52136c51d8e2f0a2200f473485e70f5239dc72384811c760e44aa68e5c890328ec71785e71cee12f425c90fd0f221e5c37987d706fa120468d862d0a0308e46f44391897e12ec29883fd072210e463e44db9476136c714803d0a0238ec7348a3b1c5e179c87e8e770f220e843798a7c89b738bc28584bf097a17a41d0839b09b6341c703805306ee1e9c3a2931689b717a41cd8e2f007a443c3cb87e714fe00f4887879510261e443798e2f0bd20e8425f84bd06ea0df426d884f1a2917a671784bf097a17a4711803d0a02443c71c87910f2a1bcc409837509b6213c73745e9950e38bc25e84b9155e341c1ce8e070bd23862557ce2f1bd612f425c87430fb24e3470c4a8d8736388a545ca41221d2a1e2808e2f007a28ec543905f1c752a1e01e910f0f221e5c37987e71b0e29fe9bf8e3494fb0df468d45019c5e00f451d839b21fa14043cb8e770fce4dfc73745019c5e00f451d90fd0bce1e5c2808e6894f3361c1be8e5b0742344a2f4c6290bd2361a53bcd9b0776382a532c4bf097a1eac3ce879f0f2235ec1bb45e7897a12e42f34a55822a4ae2520d0d11b0d179e2f390fc9477097c7178a3b04ba0864717842b148128ee12e8a3b14830a9c4874a3b84ba0f6c0498a3b1a520a746924a3b9476108251ec2a71bf928eeaa787910f3a0a9c69b8df492a3361c379879126150fce1ee895086fb12fc25e953a80af148c25f84bd00ae084c1f9837c93cb00ec88649e1897231324efc25d037927769b78e9893b30564a1b8d7e8307045c0c148ff840653fa33ac00d00fe01e433a41b9822e23fa099c11724e623fc09981b893af269489149c78bc245224dfc50f235e084a4dbc22b24fe021a00dcc010035057e600815e81f7300407d459f9802167a0ddcc0103750f5e60083d6935730045e244b3980212ca221cc0108850c36600830c933b300459c436f98020dba4c9cc0114c910266008408932330045ac464d980219324c7cc01136d1dde60087768af330042bc4573980215ca07ecc0101f91d4e60087528adb30042b6481b9802206a36bcc010dad059e600816680c3300403040079802001a261cc0109851246600849088ef300423b4437980210da3e5cc010f950e8e60083a286d730041b5435198020d42180cc0106010abe60082ae84b3300412c41f3980207ca4c3c21904c507ee20e94b8834f12a40fd907921ee069a07fc0ff229d25c6126920c829f053c78e4201840207d45a441c38a12070a0fbc1f703f229124b6c2d7155921861718e2681e719442ab8240813b300404e80f28ceb300410486748b4f21846b085a691cf239c626496b8c2a4a62472c7690571005e00b827d11c910f633c843c92c7261c4c7495d8bde269237cc04907d9197e292865e8207040c37c4819a1aa372a17cc2a1103108fe11f82f915e1244e03c807f005d21e66468a7886db145402182130e861e641b640118156) (ReplayFast.packedGroup 6 0x3ac685800b007200140a582331bad03ae00580390292001201cc0031c0e00e4683800b0466044a01cc00b007203ac711810f0c8e044e14f8dd2821f00e4074887e81d737ac0058149097a12e43a187d90905002e9b78d4926de00f401c80eb035e002c04d809911ea058c3d48dd31c16366c3d98759222e0bd41478da91b71002e01e81af001503ae9b78113007a059c006819b01d606ac003810e81d74dbc0b3803d0336002e01c91d3088e21fc70980eb0f5e1bec210800a833700f401c80950136025c3e58447097612f425c849b19b5059e01e8167016e23d20b3c16710fe00f40248039088e32545078e131b7212b40754167822600f40d9803506dd044e0018e0681df0e7402f93da81d31464298935a80af00344a24005897a12e49df930a80070014001805701d21374379879101de344c8848e5a81df12ac07480570f2a000c26e86f30f220dc42838e671ab6044c68c40e98006001401c80e901de396c2238d5a81df254402b40e980ae0dac001930b0f221bcc240822b1b11015e70c8039000a384c0f7887f0006388c6c387a10f5a03ac01e87a9000a384c006865300ae352411c80e880af00147098e190006388c6c387a30fae00f43d087ad0f5221fc07580ef1ae2142401f805681df00f425e84b9038e3524241814b045e374a001c16703a6000c07587ab0f3e03ba001c03d02ce074c1ee819b04621bcc3c882610f421eb425f84bb000613541d94261aa6e391a118c03d02ce074c1ee84bf097612f41be848106ee0dd4004800109a60dc43c8879d076a343c1188d7883a7059c0cd887f0de214340e983690f221bcc240823110ad066e01e84bf097612f41f083df10fe19840cd84d509a60ecc84c8374833712fc25d84bd000629941bb80090769059e01c819b02ce174c13086f10432095e12b8697071600d44a342579ac6248c12b438b83761a3c15742618072059c2e9803d07220e2c1308035128e095c276852f1246398c347825884af251c28c935104ae13fa1c5c19b1cd2059c25e84b90716346c1188d8d09021e8c3eb84ab1aba120c0a585008717066c734838b02cd0e460b3819b074208647348d1b071712ac0898d5c82cf066c0028166833708dc2a080050072066c7098e1903df341c22381131a91066e0e980050a1a066c1b487910de6136c53c41d390fe21cc286953906f9071e07c80a123a5066e01e80a903de1adc0e381d30d5631d452791e30b71059e01e825f1cb903ae01e83e107ba38a4aa38e0a800b03ac3e3879f000a03be6c3856f1c4503ae00280ef08423524005c039071636e2002c4bf097612f407584330862001400540eb897e12f43e386fb0f3e1e5c1ba837709a635ea005c00b09ae444c1bb403d897612e401e8c91097612e4258803d895e125c075839102ce00f40f786b7097a12e424c842b084e08646578b49197e27841bf84f9221e1e5c3f3819b1aae35341ff83ba83370e440f786b7033a066c71a83bb8776462227cc4970a160e4224cc4f9077a1262285cd5d033a39c227cc4af0072178435886ab09720fac8d2857f0b3251cc27c850b19de318c42386848a1707bc35b91cd007217840f786b70d621aac25c8c67103e1a1227cc1ef0d6e12e450a8b5d2a0a2cc2257c49713be03ac25784f9084612ec25c83eb077a324227cc4af092e07bc35b81c703a61aac25e84b9037a0c846578a6313c20d543c587890e3a208c639837f197e16dc97185b8895f12ec25c84bf199e12666fc84970872112a24bc4f9092e00e40f786b7097a12e422391a52716126424d8b3f0d8a078494c8caf16ae338461983eb065a29c466f857f095d13e627c84bb0972324227cc4bb097212c625f8ccf01d6108c65b44ada12a108224bc0eb007212ec25c84470962125c1fe846f08e21b140f0849d196e108c64844978072111c25890b3097e12ec25c8ca71806333c4d892dd0a5230c425684b3097212fc01c8447096212ec66792dd1862329c29489b12166300c27c8385079e27bc24b44f9885203aa258c4bb097a12e46fc8caf077a336a256c039097e12e42fb85f9092f334c0868cd4871736a43a784bb097a12e4223849681d70e2c4518167007212ec25e84b9088e173498587910f8a10cc9b180eb10621d3c9e48497a166125a1ddc39102ce00f4545438b8722059c25d84b910b2067428584ac82cf0eec1c584f906fe21fc211839102ce12c473084db08e113e61c8816710fe0e2c2588d4903de12fc25d81c703a61aac25c8ccf14d606f4a04832115da3154a81878b0e3a039c0a48e188963352425f84b909f212c45a844f98972108c5a484b1833a38721ddc38b096221fa1c5c4bd097232240b38d4910fe0e441c58e1d033a0eec59a438b90fe00e425f84bb097213e46488c7f131639940c483fd0716170c1f58c7289f3381c0b38e61072200e425f84bb0972324463f898b1cca0624288851b0a3213e2288c689133512c66fc84232ad112bea828c5a877712fc25c83bb08462d4224bd2dd19b50eee25c8b3a872b08cc417416790fe0e441dd803902ce125c714850f1c3a041c2f081ef097e071c3559393011e1cec3a18e0b0fd20ff41ca83ff130230e45cc8c811ae237bc1aa886b04a21e1c2ca85251b361d9c1728d9f13ca09d41554497807600e428d81671c3a125c70583fd07b635a4a1a8992892f))) (q (q (ReplayFast.packedGroup 6 0xab42728896800716940668abd04060d0c57286e511560b8455681592546467c47f80030f161e0c0468569006643e4420821700ee13c43828129247e043a272c5a5019a1b94318854302b2467c47f8783006643e442080510e624a52271ca3717f610745fe415f822e1ab204cc41507c624e204ad535046e097c04a8653013208cca6b8fef20063f8c7b6936b01be1cec39f909d1026096c9a78fd0812b194c04c8095012e139412d825f02be138a272c65325e2086404c823304b6138e28480df26de279c7ec8f691fca028c17a83350b891386283887889bb249c52144db819a080c374950310d61e0c2a090f90eca08ea26bc5a50e321c7487c88270eea09aa26ad3cf05c60b9458144bf8a9e12fa269c23d1205130626082e516dd13065b482db172512fe5f382db18d112f61aa91a1135112ee0b187f88973156c1d544b190ca2e5c61b8a4f18ea31cc2ee8c790046540a00cc11b02320b5402381070032037c25882b50972156c6178555075623cc3278415084e210c43288b1088e0c140e6863714c232e4625821b23b512e608c82b50962046c361895510d912c6713886112d912be1df842a887b34fc21e8ccc895b185c2ab83008957092418c415b808600ec770404182b6010224cc21d0b0a034a24bd3f70b5216ac1e744918c2e232a241c5ef12960aba081d3e302061a9a240d2bf10f511d63fa92d288bb1b7c3e18870860f196c137832b060d10de9ac916c8867019426091d288630a7c4bb440f80f20f4a1f9c3f312fa103c5fc942b12951086aba8612882325dc14f949280b3017c02c43ff885210ac1e0841287e7024424443f1831a23f21f0cc212211053e78e814f13d10f7e3b8841087af1bfc8bb930a87a70f5c4a243bb826a4cf2040c07b010211721dad2ad193d0ece25b889d16610e862878fe4873b260c27041b190f60b9c0a489dc835b06b40d881f287332aa417982e6872b082408b92de87231bb445d430d861a263a1c7c259061e12421c6c25b2b150e2e150885286fb02143aa4377949227dc23f8a4c86eb08144824357866613da12bc2570be2249217cc00d09c613b432542e7a6de3c0a166c76321424dda002c63f0ae600120f2c0dd0a1e4c5c428874300120792100d0bf073214e416641f5836e488a09ec2210279062e0fa82e727e5037e17c8201168a037c5968b4908f2062c5a542f9965a0b9406f4201966a037c5098b49165a0d5c54282e908fe12845a540df969a2d241008377150a11ec5a28615166a037c16a8b4b11a6284c20e855b165a0be4a79884d06ea17dc228437781be0bc45a642018402284a181c4e309ca1f92100c0df05aa2d245a584a11659037e5a58b4901be2a141818b1f165a0b74274878b0fea0804a8d8a1284032cb406f8a8516962d241818b1f05ba13a43c587f5166a08043738b4d11a611ec5a286150aaa4b6c1ba84cf082a24a44ad951e86eb086ca75843912622652181cb4b16920c0c20e8a1286072cb418180df150a2d24171845686d3203c89143039692037c542820116962d3423d8b45166a3c8c859925729da55e41b9842d168e2d0c4948b4f043619642d192d3291655143f640df96962d245a68a13083a0c0c30b872f165a085458785a5019a037c42090f9103a22c446c86ed0a821942181cb2d163e0b5c5a68b4b166a24f42ad810711e60c0a1b1c4792a350d5e0428b2d06ae0d8c5a64357965a0b943728a1304060d5c3c587bb06d20dcc1bf8b431afe2d2a1b4c6e51426080c1ab878910461e2c3fa878710662d2409b927d0f6e2d2c888841d04360da41b5c541074d0da62fe85b50c6a15fc4e3436396960bc45a483630ff21e3450986e92a06028c19088d50e362c3a1b1ca131692185488891f525b6086a181c8b1142605643c38767166a02142ad86db0bc20aac1d3826d22b230aa17cc55b020e0b5417682f1163e2cb45428125107e0be454285f50dda54845a2847b16910be61788a85165a041c16a8a1311ea22c43748b49083a09948ed8b450436185494c8439284a07841b142df83ae2582130c37300da0ea2126d4cd2972313a11cc78f27f908c629c838f07a600ba02cc059082508be20881e908e9011608b804480cb01943674211806e53420f7c0bd0095079e14f82f8838f0cec6d488c883374abc172839e814b0cfc2fc85f50baa029483881bd0e9e36a418184471b1642cc00781bd023648ac4a48083003a41c418186bf2446065c1088679045208cc11a81e7049213fc8b78389071a0fac0e3819a8107084404141e78422250429f824d09fd0756841951a814b0294a4241d3995e297c20e8cb0838f045c95f41b784be2fbc125419b9272109c8298ee9209614cc818416b8a76562c356867482cf53144c4847b03cd000e00182de82c7000c34141138006496a087c00303a903be001870081d7000c399405b80061ff2022ce61041205ac0db81e30ce9010602d928c807b24646b74039a5ea0fc44cf400b816e0dba002c519086e13fa001c005000600f457d825f1cd1001670c80038006002c0758005053e340a002c0eb000a000c11a8d18800b002c01c804115f21e6c3a2850727bd000e001803d008a026c1f9800b007200140a58394808b000c02f803d008a002c01c804101de19843ad80050de2050c10c808681df00f4001803901de050c00240038006) (ReplayFast.packedGroup 6 0x3411a8d470aba4d6411b84370ada2b0429889db0e9e02742148a7b0cdd0276006892d013329448334097846a146404b807b0a62157411b816f0c7e190c0068241079e17bc22386730ae6559421580d90795025e11a825700f608d404c80970d9a4b6ca2f4097813a01ec04c822d012e25bc00682350a32034c560874f0145034e6a38667055d028e04c8237048208d44ed875500f600342f6856d0145026611b82350eaa045c03d800d045a10dc04b872f03520abc0cd8098813b01ec11a8215013a08dc0b78755022e034c21b872f033606a6363874f001a0af42a8824104c615e41e7419b846a08dc21b85510482190c4ed800d000a104c21240d3846a034c31f92da81a701ec11a809d046e05bc4ed8755042a003428c8d47283606ec2b68ac10e9e028e89b83ff243d027603d8215012e003411a8519046e05bc3aa8117013a351c56082410e9e111c21b856d226e0fb484580a309f5027611a823702de18fc321807b012e00341208551013a14541f3409da5b6045c43640998aa2090432185190d8e245c00283e710d9025e11b8415046a14644ed86c314a255042a88241001a025c1df83ce812f10541f3840d18d901ee006851901a6154c48b8235046e276c116824100f6156c33684470352045c2a092230be227bc35f908b238a1d3c89b80970afa12fc13188bf07ba0efc04c88b920ce066c2638c4281332fac0cd89e6812f094c89f880703ba0264051842717d501ee0d4866d001a08d40eb81e103c61d5403d8047128a027404b8986835308d41be8251046a156c28c850d045a45342a081a90a7e310a0d4c55b0a321434336811704b608d4116914d046e276c069844721161a5434883a3001a17842a08111023227bc0d4839b2b22155c4dc41a9a31a159c06f88c303ee238c27188a5023b181433040d38ab619b408b800d046a14642a9837d0abe034c12882fe81a708d428c866d0ab6157c116914d06fa154c11b8241022e003406984470bf64c5433f90e7023a1bbc10d87132902206c2ce81a9074a0fb41f18405013617620d4c11d046a150420a839b0b720f5c414865d0ade1e340d4843a81a7156c336823501a608d41be81170a3219fe2fd821d0ba20c6a1ebc87b1f963e247e283d71f8d19ce1e7857307d519b611a8d048367108c0d94661929a20e49ae465595da18b457f461fa57e273c52a83e31b5e0fb2057c61f07ba0e92004c009015d194e4e68aa883f3080c0fc8a168c5b168c316464b819e191e2d190f1236d18de74082971d2118d62d2862d8dc216e228ac573079d0e8628a83a08c47030c41545e986fe0ef492c43f787ee0dcc1d345e78d4a1abc2dc458f933a163a2eed0351e8e2d5475545cd970a115c5cf45bf8b7e024c2fa800d09be0cfc4a744df8cce199426f45c3822e25922dfc5f521c916de28185488b6b0cec89b44c38836426a235d1e101bd0ed61da8a58835f06bc235886e84af08dc0b7424184ba09020b5c11702d5090610c8257086e190c31f84c3006a154411a8519048116ae205803913cd095e2cc825689cb06fc83b93e311d9133637282e5247112d625184cc892f2404236c72b0f02139453942178432085a219c1ff0fa24d721f0c78b09b61c749334269a1f212d413443a994b6327423f8c4505d216aa17ec66d0ce2275a043d34b251a26ac17e4059810e016421443518a1e53620a3c1470d6906ce4b1892c835f04ec23641ab846a30ea05cd1bd0fba46ca030c84124a209a2005c1171279001e05b81b3006a0dbc06180b7000e002c215855b08660e9a005c0c3016e001c0d98035035e045c02491690da210cc1798a4b12ad001e0038235036600d40d581af022e002c15682ed046602dc368836f00c221d475c8f5520a20f84818400b836606bc8b480350356002c1a889c48017045c1798625000e08d40d98035016e0dbc1d4876b04a6097c18b94f725e9001e11981b3046a00d4003800b0751001e02481af035606cc11a9169006a045c00386d101721b0a003c035000e294459b80d7092e25022d5c4a1194116a621394ed0855162e8098f3904ee3a7a2b7cad305ae0b94607456987fa0faa25fc87b254a19742609245097d155e27a88690ae5153e1e0842307cd14fe952865d098212fc2d293b68a770bc44e445398ada10da299d5810c4513e627384f889d7021425c448d866a1232181c4eb0605144620e891c8a0f143c86540218042141a255c67309550e462fa83908a1b071c2af40a5836e0292108c0430421005e012801685f30bac17c420d841a247a285c35d1001119610284648a0f0bac32a438b871627b2280d443193105762aa815c818b00d40624285850a0b241c744f989ea175442e418d801a105452883bd031a165c1f1418d877a0634a118bed01820f92040c0810ea911d623a877a89cb02a444791b2800727ec55e8ae115c6000c57384e500062b9c1988abc89cb46740118a98849702b42c1880a800727ec001800f01be2b8c55e86e9065e468c3c587f504962b844a984f9135d092e2728acc8007254c55e82d515c2437c3c587f515c622dc28080df067e092c35089fb153217d40014501957a2b8416a90df0f161fd445b878910462b8c374955b15be19a44fd8a9925f615fc1ec800289f3000c54c44f7836e1a82272c6cb1152085e47083d88007169455e8ae50006)) (q (ReplayFast.packedGroup 6 0x316c632860328ca18ca05ac455016a168c31694cd0b721ba463240b5816a315462c9513148d02d6a5c8cd305d2195204cc41502ce338c08086e9084611548d08789104616e42d1810915da0ba466940638642009420a807b000a08d42a0887b02ce338c9d98789104623643be402780f614e2012c027004a001411b824100c60f8c05a83a506e6034c1df9561022a0b4404c820b02ea2cbc03a80fc822b018c12083e301a60efc11b80b5074a0dcc012807b000a08d42f0854110f62774471839d255e0e7c08a8a7528da11fc21993bb1995045643d8455001a0e74957839f0292198417385fd0df222ca069c0b50aa6009c05fc00d13dd02d6006823700f614642ae85311a8e09040028235118e21ec95f81150c3d018e120823700f6001403182b501690266006823700f608b400282350a824f8c08a8098816b01ec6a3800d004a001411a851910f627741d28003020206ec1c3814912720b9c7ed8ff50da2474c1b68ed480c7009c006823500c621ec03d8005016a273a031c07b000a0ad2013c237001a04fc03d80630a3202fc013850d0bf609441a0942b03c2200a05fc23513ba21ec013807b000a096c8c688e312b2037423e40a3823a2aaa031c07b086e08dc013825b001a0e94013802500c6028c0d680670da1028e03d85190ffd018e03186d10e8d009e0518237045a009c012807b000a08d428c80bf086e00d41d2836f01a606c205fc14f0146009c00280bf03360e9456a419b806a009403d80050a3207c205fc035029e066c0518027004a001428c81a913f2000c1d2838306de02fa0d4c035022a028c013802500f6001428c8541035207740f8c53106de15741c180bf000507761d28ad8822b01ec28c81bb074a351ca0d8115045d06ee298837f0ab906a62f09513006a4afc1d2838306de114c05fc035017e4a1c4c6802f2b1604140d9419b8482053c03d80050bc215045818afd160a28140cd8ce315e6180c4e98003106e4b843fa84b515ed066e00287d515ad053e05180050482053c52e8002829f01ec21b80a3046e09040138035004a08d41d2836f029e297449c40a3814600d409fc07b000a08d428c8139845a034e2af93150ca5028e013825300f608d44f3821d223245b2013c0a3004e00d403d8005046a14642a0822d0abe4c544e68101097d028e03d802712f608dc03d8005046a14642a0855d074a0dfc0d5837312720264471402784820fb2012c0a3046e0e9403d8437004a009c28c807b26b208b46a380d3000a08d409c84770cd60a2c3294139800a034c03d856d0a3208b46a38027046a2aa44e6906f0271034e069823510f6001411b80a3004e01ec28c83a51a8e090430f40d38146009c012801500f62cdc4b4945e814701ec00282350a3214c42ae824101460dfc069887b0202036605d854e81a701ec28c85310146001411a8027079a08b427f85d50ca5028e03d801d03e206ac1b98005046a17842a0809910f6238c957839d073e115423f84670cc21e2c30287bb1812300c6bf8a38813308fc4fa860f019e212c35c407b813200342ad807b0146034c361407b8ab608dc03d80f3000a04fc20586430c7e15cc27a800d014610542a8855b0a3206ac06c8a50827f00344ae40a381320034051813f01a6112a079c2350361034e32182350c7e154407985f5045a156c12080050ce6096c05d80c30092034c03a86630b5504fe2ad85f50961028e321863f001a08d42a880f30ae617d404c807b045a08dc2ad8241088e053c21583eb04b6030c0a384e50956087204cc5510c7e190c11a820f0af203ca03dc55b000a236c00685510c7e190c11a807b0ae603ca03dc099001a066c09f80a3037608b42ad8241000a08d403d8139035101ee1028241000a14642a0880f090601ec2518003234a2bac1f480a911e106ee2ad800513f104fe051800d01321544116855b048218fc3218005046a15040dd85f51412081407985790ae606a409c880f25622b2c190813e837700342a8863f0c8608d40798099000a2a0c0cd80a3001a08b42ad82410c7e190c11a85190a8215cc96d81a90272203c241807b234a2a220d4d06704b60f9c001419b800a156c56b40a3801a02642a8822d0ab6001420a842903522b1c0cd9193109a0c84051419b8a3218fc2a8819b160a08d425181bb15ed06a62ad80990852105400281a908aa150400289f30b4a10bc41387f50a3218fc2a8800d0336282411a92d3140206ee17e84828353156c04c84290a3218fc2a8800d033610ac20a82370482190c00282350a822a5c10286e70b4a033492293c1085e135c40e851121f202a488a823d04c60c8409581c11596128c561852901e5066e4c28300827f2c144358aa681a715e411a85190c12123c0f0920d0271028e31f82350a3255b4304848f1106078409c85792419027606688fb11fe09a43c140998ab6001456a40978b4a033420e837480f730449e04005846a095c11b807b0a3208b404e872f0e9e18fc08b809704a6003411a87550aa20c7c00282af06020bf412d8498800b001403d809d0132111c09f40998d8e003428c8482800b0014363809d0a3201ec04b822d0e5e1d3c006825b0132120c21440998d8e003428c8483046a0262002c09d00f6025c11685510e5e1d3c11a800d13b6190c002841304b610a404c409d80f614641168117012e) (q (ReplayFast.packedGroup 6 0x6c06883311941034600d832114ae32640c686690fee327c2a68ad712160cbc59e401b94ae32640c694b901a204c46508c75077a4e2c21c8c8b0a0211ec00d8ad68263034452b8c99040a1bac1aa878b0fea063483c8b3d026231d2068ca571932081437583550f161c743fa818d297232042149235015206c46509079167a034463a41b19932295c10286eb06aa1e2c38e8c81246a02a42148c750d960fb20c6c18d1c9500be1f183ed013611444d184490df200bc1c1829a83534dbc8094193a6de3b82068c1a9031203449058e730872076436283c523e20e4c95c40d181a20fb48b392bf282a1f84049864f04ba00d44d240d181a2111c4ef83ec81a3459c0e092bf0bea064c36f94a9035203440c492dd09364bd41d683550f161eec0c6921b1742246c51041a9877a0f92068c97f159e31fc23f80d11906066e0c4896b24de07648f8401b801a295c64c820500362cf40b685bf022e082460f92f51942464c251924319262fcc44c92f31915006e64c8197065e464c63a84a9198a328433486ed07b2465c049801b0b1a167a0ccc203019a0f841aa419185ca0ed20bac00d257e4bc448881da82b703dc142414f89de088c55a414984321b0a09fc2dd057d04e6208829d02570a9417341239422290c52d80b914a504762898350822b048409186fc808b030c022410d946a296451f810d14b5043e1a0821d12ed042654a810b161503f61768c3481e7231c24040d386761a6a05ac3312325029e34c83311829028e29b80a6813b045c168402581463df41298ee104a2402c0129035013a034c49a409d81463df4129825101e640b412782f501fa009481a80e9206e3b849c9873f1026161c2d885af013a034c805409d81d240dc0518f7d04a63b849c987410efe1cec84382512016009419b829d1fb6027405a82290bb903f60518f7d04a203a407e903681e703a481b80a31efa094c770808f206502d614e82331fb500960129039046a02d2074c0a304aa3df2051c0a3206e03a412e900a81d3028c81b8093021d034e0d090328147034c805810f01d2028a069c0d30a1e096c770815b221903a60848ee101d203cc087c29d1fb503ce07981091dc2096c805810f2072001481a8deb0e76421c1148f4726f20ab43a782951f5d043e0848ee104b60a9c8054109806e034c287910c81fb042480540f381e63aac78980d301fa40d46f5873b213a347c77080e91e2603f481a80f31d5637ac39f881312420426340903281fb009408440f384663c4c14f8fda81a703f481c80b501e6034c77082f5021e03dc00382eb2501043e78980fd02130aa481c40fd81e60bd428780051b52175481a8f13007e03f47ed82c1050e3d1c15682130e76421c9bc80a281fb03cc17a8da9053e3c4a079c0d31dc23ebc17b80e984b6402a069c2f527261d0c39f87151026034c046803b26022482069c0a909a502d61508fda814708cc7554099811a4774881407b92361ee488840638aca326a018c0c308b500ae12f8ed304aa3da412e8fc500560a9c3a58fe7000a3f8a015c7430e2a00ec9938fe0804f096429a849e800f001ca10400580f600c401280630432009c074940d22da0014911846e800b018c018807b004a03a411a8219000a08b49f18aa9074208dc4ee802b0146111c1cc814926de38dc4744031814601ec0028ce302ce00c4a2d8025082a150404c82e3108a16943be409999c6059c20a8191065e0262018c0630432009c012807b016a108c01880c304c61bbc296881a816b028c002807b0201028e11a887b000a009403d841501460b44a2d854109aa29a4a6685a50629028e11a887b004e00d4002851900f604e2031c23500c621ec03d8005118d018e03d85190aba14bc6a38027006a0014012823701d217842a0886328c24afca6184b3088e562ca2d806301e6028c56c4063a8c2219a013c027004a01ec1168005046a150410c806327c602d4069887a816b08d403d822d00c64f8c0128219082a00142f0854108aa034c05a810f084603f46318c09023a33b207ec45501fa042455b8844821f2864660811d17f5042607e884527761acc3308cd281fb31545628c6517ca51943169343259102d62a0800500f6009410c8235045a018c9f180d3064210542f08109232628641bb80b5084634bc07e41098a82001403d8025043208d4116806327c6034c22a800d082a17840848cbb016a0d0c86f878b113e043c2a6811d1565043e38e807b004a03a4a068423046a001411b89dd045a4f8c10c8cd7181a2c0c0679235024a052408780a905ce06641f5844708062d8c23883c7099504262a0800500f6009410c8235045a018c9f180d308aa10542f0810906ee237442286b30cc2299c2118a6c8213045412d8108822b08d400280250a8201ec10c822d00c64f8c0698321082a17840018a190e4a04ac5d84109899208d400280250a8201ec10c822d00c64f8c0698455064210542f0842307d60eb432580fd02562114359866100f62ef207ecabf0e4a3162069c4150d72183c4fa82e10dce108c11f80cf11e2466c32340b5958e183c634872518c50266435877c80c7018c1908025082a01ec00285e10a82026405a842308aa29bc12694b90d6627ac62840b58a82001403d80250642018c04c84150642178426a8455016a2084413882910661fd43c693eb097a) (ReplayFast.packedGroup 6 0x41693185328207024c13140fd84322972074c1b7032100460388010818b188408140a38aa20e6a044c423072501e613789d080c710740ea8462809b227425b8281076501069b78fe280730b6402b4001812600040268460806b3b8c82085951e9500063658001006a086428d85fb0ba6010437784290bd610043648088806b000410c851b0bf61744020804d04aa097418c801b0e420ed420e810c80030014049957502921894020804d04aa086412e8001079e4c4c01a877113b616aa01ac04d012600e43b5803513cd01060a4804d012642fc28d82190b220cf442f82af236a07840f48063008201e2044c219009a024c12a825d00720f5a03cc219012603ca020c21901261894020800504ba01e4aba83df0ee2294497a876a80c7146c02680930b22018c19e407989ce13bc044404d809a01e4a338c6e8113097412a85ce80f3024c02680790292007c1138e2d0da613bc12a859904ba166c35d83690bd60f4203cc0f701260864000804d037e0f3c226404d84320132031c223051501360268149012616442cb82a900c608b430493e3238a07840ec81e90eee01e440883df0ee2294414840798292165c049857f09024afc1e984d514d20c5422a89c080c705242cc85970b22097402680930c9e01e4111828b282209fc85980f302d64bd4315806280f3024c000823a809b00040a48093000a1754616828a8003052404983e5000a0104000957500f201fc026841514a20c0408883e5000a024c000912304ba01040b581490b3209542bf82df063a05340c6404d8082024c12e807f0112052400083e5000a448c12f8255009a0f6c12080c505be028c1d481050b3604e2062c0410126097403f825500f20f94044874f018a00140009123009a05241ed835102d6166424c404d8082024c12e808900020f94002912304aa01343a79066809b024c16f831d009a0f82044c001008208ac3974001812601040a485970b22000411582e08003024c00086c910f500060008a51082a010403f807901260f940a485990b2e097c12a839707061ffa000c04100fe08ac049825d02d60f9400281490b3215fc04488a700020632044c25d008205242cc86ef07ca00142cb859104be04dc17f81db088e08fc1b68231085202240c980e91126067c43b404184560f9400281490b32165c2c8809301fa4a3402f81750dde01020bac42104ad03f61f2934b0292095412e825f0b2e16640ba80050126448c07e93c907c103f62cb8591049a446418c831d05160a240f080fc82eb024c21f855f037a087420840418082011c94688cf00be2aa40ba887a87cb024c12e825504561124272906a87c3024c09c402d883a00b4a8d414984320524215936f01d10ed697a8bea832b082c0ca81f280c70ed403143d3882a1cf2148c09304ba0a421e7c00504750f364ba83f0806b00d426e43cb8692033407543c7826e471c354428184062852006c00d050100be006802e833700340cd40af801a02ba1e2c00d11650ea600689128103003404041af801a06ba10bc00d042d0e8e00684de8743003427c42fd801a0bf21cfc00d1591040e0068102873700342564399801a103a1cbc00d07e50e4e006893a86d300341b44383801a0f4a118c00d04610dde00689c4836700340d94375801a100a1b7c00d12290db6006874886b30034368415d801a05721a8c00d0e050cf600689cc863f00344404301801a1f3206bc00d01ad0bfe006899085ef003431c42e1801a2b020edc00d03b50b0600688a0857f003444242bd801a1d4a15ac00d10f90abe006885c8553003430d4091801a024214dc00d11c10a2e00689b2850f00344d64269801a269212bc00d079d09360068610848300344be423f801a2682117c00d12b5087e006894a841f00344a141f7801a49ba0f8c00d125506ee00684fe831f003427684f5072e24b42578412807b327461f845d192100d600d88c5083a0b5c5f84001835208cc0dd89e70a3618c41478001008600d42708f2c806b011c01a874f0baa36a407b93e326161e4c37b912f0a3e1a8c01e84ff00be063c4b840018c62142479c8f9926761d3c40282ad210e087c00088b48377405479f804309c208cc7e9418d92ee06340dd829f1f8906ee4bb803f274e06a20c6c1a901261424975901481bb4dbc74f4009806e037400488168263328c1d48ada81a3221c9c740b999d2481204ec3911739006e04e80b9003631d419f892f0466003a00dcc751932310400d8b3d198a02e42cc80d101520cbc0d891928173006c098870f015202e463a4131994231041988c990036324c2518c41040e47fc8c98c750afe105452e409d98ea0634098809c83234aa419e80a50d4102760c68a5719323104375801b1926027459e8cc50b320cbca8191930f161054609878107d20cec1d691c9183d02760c68c41193216fc0dd8191064206f404e8457082a07760db8a5c832306342df81bb0b9231040c8841510f6024c1f641bba74a06e456b418d99323104103801b19263284251818d066247fc8c9857f036310541f6418d803602a4061870e8173326400d8c931942128c6208207167a0d6405c91ff23260eb42bf88ea81a3326462086eb00360342098cc9918821bac00d80a90186034659e8cc501a2517464f8c1f0bea166406940d19882006c6498b3d198a05ec266401b9882))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc1d88ba480ef000403b858518f204ac03b811500da296c00d841d0152038c8408789188a267c8ce407780ee116c0618c7880ef045403680e717ee01dc00d86e714b6107416a812f188a05b486f919f18464bd403c411581ce2fdc08a8131028204bc08b838d219104be03b8b410b0a226463c812f191d0506098811501ce01dc52d801b083a47ec3aa816f0b0a31e444d81410852096c8334141877a470424f8447119904c608a80010372161463c812b87da04ac1f5412f825e296c00d82d5188a437c1fc8787190a1db48d394471845045652d801b083a045416a8458822b47ec00d86e714b610741028999188a464c190814d02ea2e92073c077026a0bbc8ac92291682045464b80e7000231e41e683ed02570ef421440e7988a006c3738a5b083a02a44cf91d517490176177872f026a185c0b8924300ba011c4db40779946039c03b81a5026205048598439192e04545a082eb2451039e3648ba51946006c3738a5b083a08144cc85a5019a3114233919f108a153447f94df25461e0c2a1854521f21dcc122826a80ef296c00d841d19464ff43fc878d00ee437c622407785aa0ab452d801b083a328c9fe87f3104642043f690f9040a2e94066826b0a2218d4073821500a24de401993e30e9a323c3858c450a0a01da094c605083a4ff403187f1039e500208aca5b003626645d2841d0dce556c3f9882321021fb43b990f90ff205ec25282050692169406683cb04d6445428883b125f64edc0278525011a02b4281811503d503e61b9836a81b7306400740b385aa528a04fc4a71a7d026e2b880dc812b027c06d408b8672082a032c0cf019a49d4a4e854d153500ee02691fb08a900ae015823713b900ae4ee8d99025200ac7f2803b032e0194769808b05ce06747f0408b93ba3664094802b1fca00ec0cb80651da63f840d08fc504a23da42b193170e0e1cec33e84a7213a1f147f3912d05ea111c6d48fdd26c63e2a032c25304b602547b48fc507ba3f647f082a50d020b9c243875d0b8a1d5c7ee8f8b05ea121407c828d0bbe08ac9f1844480772774094803b1da6096c7e282531ed200ac6cc8fe3052a3e2c1158f350a4a022c1ee809b025603dc48c806481173f147f28fe10d023f641af82a50b8a428c17382f50b7a36a41a6403b9fc2058c1288fc5025200ac7f28681007610546cc8fe3262e43143a187410e7e1c543bf88130166171c04585b1233e0cdc152860d052a0bd41738da91f15058e01d802b1fca35dc7b4412993ba3f8c0948025003616cc0158fe4825308ac0128fe304323f942d98d991e6a151c0fe88091da6204c12985071ed103ae26193bb086a276204bc03300de4ed2048cb87114a313c5228c4d040a257c1a480cd0122000c09480970e3e0634073814501d5025e6268091000629144af8c4f114a04a461b94e5012e1ef40b1418d989a02440018a4512be313c4528129186e539450c86150b4a033437382050ec21c7c88a884101ca039c04680510066156ca798c53031a1fb440e907925f64ccc0be93b4831b31340488003148a257c62788a5025230dca7280970f6a058e6bf8c4706fe08c2094c5a5019a0d2410293eb005a270492280630fda1fe4037807121f244544208563011a045491f8061057104560b180ef26f204543a64061819a0182048cc4d114a09540a18c4f0b4a29140668c4d0dce2294102895f031a01b404884270856087409484cf10aa4edc126845e843b045c1ca816f05e2237a0c6c097114a313c5228c4d040a0ec48be8c47048202442158129043a06e2094cc4d0002239c15b839111be04dc1bf87b6812f0dcc0c680970252109c1208090812f29146268c4f031a0dcc12f80970a8230dc04283a684bf045c1b9806d02de30dc11a83a6831b0dcc62785a5148a03341a48c4d114a08144af8003031a08c49f5802d1382018c3f6806f00e243e488a88412666239442d817d01dd08c66278a45189a2864a728615092a30dc95c842d1896156ca798c5308ca01b41d3418d80060dcc52280cd189a313c37388a5040a257c0c68a1929ca185479192b917c2312caad817b097506362d280cd069208149f5802d1382018c3f68071015643e488a88410ac6216c077806182f205dc030412987de29140668c4d189e050c094802d248a018c01982d282530904048842b028622946278c4d000229140948625031a08c4473418d8b4a033437389bd10aa4edc0c6845e8253050c06f8a45019a0d246268c4f0dce2294102895f11be04dc2d487b717c2312c15b955b02f626f442a87ed01de00cc02980ab025213c2048cc4f170e22946268a4504aa024461b8c470972237c1ca80df04be0dcc1d2425f8b4a033437382051afe39d425483ae84ab313c5c385a5148a03340a1820512be4fac01689c1248a018c126c7ed0a0643e43b9911510821494122c05103d7158c046803300ee13c43828709213a1fec0f5827b048902461208c370972237c09b83c701221aa2120c085186d08fe06183ea84630a6c1ec4227a2fe4fac359863a843b096c0c141e9883a11e43018469039e018a0edc6b31089075600085f50dda4524a8a86490cca199c13441b784ea433a0c9c1930bea024c35041938bea1bb41d1869c83230b8c426418d8a0633720bac71b099d05ae1fa8259069609241264149884617a2086c58f0c99) (ReplayFast.packedGroup 6 0x4be90991910efa270c09784a5163611fc540412f979a11fc54f40d1800246e421c80d10362270c49880bf229103b60008bab084603661208bb681a3038c8dc40b1814e01145ca8bd9034201145ca80a717b210742a68aa7000211e403b8bc7010a04dc86482e5163a1b5442684a517662f3c1208149177d029e5178045146228b43708a1f05ca029c505832f28661e2c51187f51442034423c80b1144d0346516800124260d9c060c41503a60912058ca2d000202c420a824507da547406c80c1035d02c651686e1271e556c01780831451029e5178a1f05ca081c0228a3100024d7406d833f14421e1c05b80bd09ee488c41983c50bc234345134045808a28bc5168a1f014e00bc23f8331112205442d99372814f01145178a23143e28b42f2818105ca4ec45138a29029a282c45782450292288202dc207143d011602d80b1014e01145d840a780b62ec4053877d00b62a945c98bd7083a02c40c48bcd09460642053c05b154a2e4c5eb82e30941016e053805b15462e44174850508fe15343178bc30486006c2518baf02922f2a02dc0a7040a107402d88f7152a11fc9c787f10fda20cc3da83150ea2149c0688227151e17345b48b8b0a8a150c35985ff297a160439b87a5261a35fca768b8880b7029c18a805a814f02c41028117025e107405380ed0912546c3fc878d02d205c4260935c82e305a4076875116d105a608b8209026a19d40b440a7825e107410282d50bca528c02d8b85171602141ca405b8bca107410286dd06864d74250884d014e06943c1867b0c4e016a097cb91003606040428395178503b60c280ed28a902c60588b1b161a037c33c8b0b163210742a68a810daa0004097824108462c42097c08507562f7c00292e480b716bc02d40b1800202c45d78b9106ae105405cc0a3048502c68f0809123c22e4c20e88f7095205c488887ed0ee61fbc41680b116e6081419a93dd0bca4fe405c812f0b06195c0ba807b234e2e22058c4a90dba196c19681a7212202c490386870bc61702097cb91025e2e32121c41d048509365168a21048a11ec0a08a26848b105c20e8a24848710645dd4241a33a4fd43c580a90f761f7c1f5423186ae47848de8333082a105c3c5846d144a074e9708a2882ff129c0bf41ab8dd628b410184d106ae556c23c8bd91796020c5e140a3a37a0ccc3c5846d25c22f2a011c55b046a001440885410036102c0d580a300ee11540e9833123420b8c0178ad500462a5a0e9c01b14862e1461f81c12489019e2ad822d046e06ac37a80670989049e001809110ca0b8c27988190f16049c3fa8caf03a622da117c11d0425087e1238358843b0004350407594620cc450f406b80d601d210ac21f2891076e088839e834b076c3304189834a06240ec920a83ef00040e783ec83eb0734083817e8257000409541eb884603f20bfc6592406447c21685e1089d05f62d19088812f072c0be817f00c6025c016414188460502029c6b30c1653342db94bc809f13c4027805308d10486090850a839f10ac2b484288373209412b409580d2101c04a41b188520ef4215412f883a49e206ac0a5255102d6000842907d60dd41d683f6805f000c501802f13e227dc19780b51402000406a8a09025e105424b412f865e22bc93c82a315a1035601789f113ee0cbc09780d5042e236c8c9412f93ee035401789f1016a28040bd8a0727a20cbc26680a90002280c0d8919081ab02d4500802f13e2129450140b5816a00041ce812f11b502d650180b5141200bc4f8835713ed02d60018a03000219a41ec89f713f202d49e8845701aa270c29493a10c3a02fa05ac089073900be4fc802f016a16fc50489f70662280c00089f3233a1e2c00187bb091608fc4fe839d280504be2458002816b00bc05a85bf141102d65008a03094604bc50180b513ed04be001812f13f106960c481a4805f281c0178a090bca280c4fb93d103024ec44ff8a010312482c00181d9034b47c40fb402f805e000a0d0c2e50941067606785a30dd2080c1a1878b0f061e2438e87bb1046130c1fd952700de148c2c185812422152432b880500b61bcc303837a8107455421c8529017e1122040c08505d61de483094ed1e4618849f190bf010219ac925811908120e1c04140db867e13dc05281f517de41cc06d418d819e1504318868d04c22762017c33f018653e40fa9073125e029406d400d884603641d283ab001a00140174183a246001446641758b0205c437387390e6e1c343d881752542215406483b682eb44443f990810fda1ed410280ad267235fc99584c282e3150c2d093c282770dfcac8400d86fe04ec00683a482c70cfc0c1414d83120ee20a2c61503364a6421c94eb028a41cca12857681db04dc91440998b4a080c37483550e6a21ac3c185030cbe03b2019c1590f161eec48d856100664eec4ec852300a6140c06787830ee60264121883503d6048439383f8828b10e44b581e1093505064e5841f060608ba098c00107c504be20a80fc822b0a3c9b784351f5503be9b78f8104ee3c9a073c3bf017d038e1e183c9084d02360368079a6de00aa03bcc9d00c331141a1807715b6006c3738a5b083a08144cc82e321be115c3c587830f121c7487c8823174a169406687eb11b24a8c28892fb006605142818563011a03bc03088c080ef296c08a806d0036)) (q (ReplayFast.packedGroup 6 0x1b5408d81ee8017016c01880a30326000c2ad82d505c627242aa940f224617bc00586171ca20fd400b8075154e47848378a8106b20ddc0de407586fa492c010400b85c60b5c02d80a3032600c45488b7100164784583405b8146064c5158a31016a002c017807500b502d60518193146228ac50580311446086411840b186e635fc5dc40a3842e028c00180b1016a0ce405cc03108d62eca05aca230163085c0518003067202d451880b1141502d619082170146000c10c8339006209048c68423177e2c44058c3210146081c2ad821900624784058947b256a25e416a802f143634144e4808505f2185c8ac8e510742111c3889128816300c48f0878b0f0a1fd43958781105a41e402e80c081470c8410b821900621ba45d68bd51456540c3c587850e561e043dd882d012e2c5c02e8bc909162ee49fa919b1235025e3c48823121a28ac3128031001607ac07e8aa1177210540ce817c80bb129c46b810702fd00c602e8bd903aa01745ec8bd10dd60004516820300e62f5c172803106420cec19f835301d22c643c3878b0f06006c0bc88330e561eec3b98085175e025c08394cb289a2f2c054808907da27541f582431776038c06780b4812f02145e884511a0a41842f0823516da34341d59285178603445e5403180ba2f645e8807300622c6408b808182be562c33a90c880632f5c018805d17b22f4437582e528661e2c3fa832f0002556c9098bcb08f2488c4e18bc280bb2f4419886790006017458c8339030e492c02280811546025c5b682ed0c2e3944171801b011a05740a3906f06b1025e022862500ba2c6433c8003067202045518a2d04060b7441e87870f16006c391876d0fea156c0d4854b100a421c04b8bc3017a4b4c0a28bca812f0b74092847b027e2d540ab405d866628b40008bd1095201748c94031975e1054018408180360214040800b163212e420a835717a1020633c806917a100c600d8bd1145a00c458c808117b20cbc8ce878b0e561fd4000821707da01cc5eb80a9035629cc1218089179502065e88001145a00c458c80b906ad00c6061800107d9000e0748003172a0c8c00180e9172a00c458e8bd900d246743c587f500ee002c55380f517662f64518800100d209040a08bbe80632f64518832523b62ecc2528bcf174a2f6451880010482122c5df4003800201a40748003006228b45c88b190e52017620a824301462eba018c0e900620174ab98b0a80bb478402e80810946037c58a809715020bc417e926d03e22c340eb853b248224f204bc47b16262c3430a92b929d614a42ad83850d760a1a018ca1f141a282c2548a2306ae00c4017824d228100c620a84eb1441000e07480690006287c1938a2300b600bc178803080b7288c02d8a2d05c64ad43c587f5144207ac122921325a611ec514819b144d000e0348003175e03a45c883270002025c00d800b047e2a8c1d682e304ce484c5e5847b03362f0a04bc41501fa006a040c32723b5000e03480e900060174048949501d2017447b951b0fda1dcc0cb808105da0bc45b48a95012e0c1a040c0c301d2017447b951b0fda1dcc10281970cb600c454a8097060e4b5c1848b6904da08f430b8e51022634ac06781e103b20afc5c483c1041d017620e81b480071074074806900ba000c04080910c2a0c9c8ed84a317562e5c95c94eb0ab60e1435d8671050d020620e805d00060814074819b065602c404091db09462e7407680fc81630bb43bc4003800600040748a9d17160c9c5cd8967048207ac5da4003800203a423d8a95152e0c9c001824103d62a6a02ec20905e2002c08b805d006210ac2d34069816201a207aca31178e11eca8d40e981d22e0407a80b116f903d65bf80e917021b8450e8b7d083a01cc5b982e50342056423c878b16ea2de43fa808502662c24aad8b7b01062dda074c1d517062dfc50e8b7d083a2dcc8f0833103f6464c5848b7709462dec0cd8b7908f62a4c0058b74817b1074121801b02822eba040cb6916e62e3423a890880d301145ed401d832608ac0398117014a000400e80690222488c05e8479045208b4074813501020b3c5c593c9288a18aa074d313074d02f611480bc80d3007403980a50002488c0348229017a515409b8779059502f643d89bb13c61302034c22100d203a200ec073014a000400e8015017a0884034922301d3130493e9455045221ea05ec05700e5007600a801d043a01cc02b85f90be2088411280ff049206ea00ec0bd002b005400e82470ae902f600086a100e60f3c175874f095616d40f1811900ae02fc1c481da814b02945d140b7877a46e2052cb93014e2f5c20e8073000202140998b1b065e464c252814d176101ce18a80e90292029c09786e3152a11fc9c780730fe21fb45b487230f6a029458581090316099408f8b8b170a18845c890b1171203d479140a580020cfc007822909ee036c91180a5016e02f41b7412f972603a609780e916362a945eb86eb0292029c000810b065e2ec40e68ba3029b09045e68089177903a60a480e8825f052409780e9801e0b4411484570efa03a484b82f2825f029c0a4854d154600045408315065e06844268003025e1df425282410d7a1b14366861d0c322a7c54d9197057a212489f91b88293029c20a841d04862f5c5518baf003611fc0448b911796077458c84a522ad) (q (ReplayFast.packedGroup 6 0x7545ca800d143e2e4420e800f00060ce458586e7064204240e68b8d152a23dc5c284fd1716107483c87f310461fbc41686e70952124c0bb81c905621894102847b0ebe054c16a8011139220342f080530d16447c234858326ee179a007c00d001e00540058a1f1722107410280a90cf2000c022801d152a05b458584a9066a41e49cf91950fe6041c0e5908101c201b41ea401d8016287c5c8841d01520ac458580c300410056006800f0cf2000c0228015003a06f430b82ed1ca20da410f92b0803b002c58584a9066a2d8200ac00d001e19e40018015070200040058a1f17222a5420e8b85003a2e3496987ef21ea12345858021037a201c18b40218016024200ec679112a000a00ac00d001e011433c800305e20da400a801d0c2e1cbc728822b07aa1d5408c88f906390076006800f008a002c17886790006170c585800f066a00340058b91143e107483c87ef105a1fb43ed84a90dba22540fa8b8c802b4dc418d81d703e1003e000800b001e03a45ca8193002a036c585832901221a8400e8b69098235841378f8907d6093c081401d8016003c5ca8001001a064c0398015143e036c5858b910d7e488c35085f10bf210741758135004249fc72882cf003a08ac83b8d05033e15ac88e818f08510056005800f001a2e540c9807301d2000400a8117003a488c585927f06522da4940826f15d10056006800b172a064c039801501022c2a00ac00b001e02a40068b95032602940398b91143e107410280e900020ca40bc9195094a1a849118b8d0bc247d4ac38b8b016604e2007c00b172a0054054800d032601cc00580010d4217842fc85f12446003c5b482eb026a008416783112495003e005800d032602940398b91143e10741028001055a0b6ca518b85001e2e2a00ac00d032601cc005801500622da417580331716031403f811920c100ce0c9807305d6002c05280151722287c20e820508f207a4031823906e6031c036895700ae34145c24031801a064c0398143001602945c88a1f083a081447b8001055a181416d8b85001e2e2c23c812900c608e413880c9006e013a007c66b0c7a4554994824906ea06ec05f851c801b2e3c005c04d00160034171803109d21e2c38e8143002e07fc58b8b9f00ba01840078323066203a403a80d529f1003e005800d0286005c5cf878b0f761e1c007805b0065018651584c300c1016e0058017145600c43be94ed01623c8a019c00b0186016c005800d0286005c018803314562e7c486883305c607fc29385f302a214842ff86010a8a160439b87a5261e2764030c1eb1771003e005800d0286005c0198a2b10660b8c1798b6b00f2003c302812d00e201bc5ea81c30db10176005800d0286005c5d6405b81b601d2026c00b001a050c00b8bad001600340a18017173e28ac000810b05c600c4274878b0f761ba40268bc902f6513405483eb0f9e0eb448d8bb8809b002c02d8075001a050c00b8033173e0bec51582e3006213a43c587bb0e3a07fc374808900c201945dc899711a203941fc804d1afd016e005800d0286005c01982fb178219e43968bc909fa10e485988ac809b02ac0568120801b002c02d800b001a00ce5e980a500d1003602e8001001600c41728033014e01a420e84a108f200345d48b97009a109c5d3818d11b90136042925d06fe04ec8a484470bb60e9a006c2e50062002c05381590f161fd4250841d08f201a400086e9009a025c04280890019025e58694552ab602dc5ce404d8062002c0538159009a00043748097085247bc5cc40978062002c05381590f161eec3fa8069010a025c041809d1622237407c8d7e813b00c400580a7083a1ba4197955b01b1025e018800b014e2c4c5da832f048100ce02e82e5009a00c45158b9f162e05643c587850e3a20b45d6803317aa17944778bc9012e03ac5dc40978002122a030ca2b000200c420d848b177100ce02e8b9f010a00cc074833b05ca00c4515804d000201845dc8423075604c4350855301cd01860ac878b0e3a03aa019c67905ca00c451581590f061dcc3c587bb0e3a017458b832f173e24340268bad00c22ee420d80cb27ea246c6bf909b277600cc2b085230a8a06dca524061962e0cbc0428001084602245e4928521ba2dac13683ab02620fb40e2813505d60b3c2ac80ae80bb0174005806100ea045c3118b97001601840b1807580d22f52030c1170412002c33c8045173e02141ad864111590176005805b9542005e03980688017005c000800b0062288402d8b0d23c201842fa80d30b76476c252809c80b7002c00b85bf00ee016c2518b9d172e030c095405b8016005c2df800302da2a5c0188a21083a064200bcb9f0017005c0058bac802f002c2ad803100b6080c0518193043218943748bd5121a0cc40d491a10f161e143c480970e561c743c087bb105a208c58b805d1792122c5dc841b2a4e426c6bf819d04964fd2005c03100b6028c0c9821900061074005801700ea02d444a80b90566213205cc187249607ac11f80c3020a040c44d8806816b00c420e86d50172090405a842317d502d60188b1123c22efa03ac0170062016c20e800b109a028c0c980030ab608644e48555281e448c2f7932902d6094c8318075100e086a03ad48f0e9e06f200bc00b0146064c001855b0c2e0bb47288651002e0234837890713ce) (ReplayFast.packedGroup 6 0x3d4a009c009046a08a4001936f0015003e00482350452000c008936f00160a947788f1704ee3a02005c0110b15002600580030012004c3a780110006000400480f7079e0284131822102360082005c00b001e1d3c009400f80060054002822d001e010c000817313760044109874300360a74153836480371e6438580dd29de3d04a1c8fd4802b004c008823b0442088c0058da90006004400a8755003601241298663273a4b5405d821b11622d8200dc0010006098c08c8020802b00046d482c701ee000c008820b28423254188844703e6492c859944904ae24cc079401380064dbc007c60d09b2405a005c0030013003c17382a513cd000e0098003037e09e2001c01f0026004411a8003074e2f7c1768009038e4c54a7186ef0219002600a8001003e08d428e80090026007c17582ed0059000e00f801305da0bac07b851705aa041c190826d000617840e385d51b52111c1559395067212743b3945b0f0e006c03b88890b260d1c5954003802a007c12882ed055a08a411a801304b6041c136800300130cec4b9400380060044926800129ae084c3a187990e2a1cec84e82d506420d0417a8077261600c4013800901de1f0468b90488013006c00094d700161e1c3b382ab0bca29640048098805b0d0413f8c950dde082c08682150619007e00f8001000a4dbc017401f803e004c008823b005a0e9c1d58033038e4c54a7186ef02b500ce9b78001005f096c128802f05ea25ca017c023054241247738d171f0500b6009802d003e071c008823b0e9e4dbc16482211b520c3c17a85d5272a4c5407b81ed0002096c01188c700ae00348d586ef081100b6009801f00024dbc016928105ea0c2c364825b004500b6000851d002208ec00f825b04a20b24110936f0026000407b801112e60bd4106833b00461bbc46385730071008e7b48fe51a2e3b4a00fc01f0642008c0df80050891008e2ad8001000a05cc116854100224f8c033872f0076008c00d89dd10f607049b780031e6a3f5c3b7886a803f004c0c1800101ee0c84008823b0c9e053c2ea8da90e9e07b49ca822104b60ce400f802b8c9e06e422390b317d1007e008800129ae493410987430f32007a013ce7b004e3ad200fc01b002200ec32785e111e655d40dc844704ae4c2c24e83ad001a161401e812300f621248ed8c388027096c22886c100221144015823504a2007c1d583a70096071c009931512f614342ea9395290a09f417b86ef0b5a00ba00fd36f08a21b0422881c7002209742ea802b046a08a40099315005a143401786c720c20844a6b82130e761bcc025897b0b5a0fbc00f827d0672035c105830c803f4f2484b801f257e110c4d3402f858a26741c782590682110433b402d88a2071c3778013805608a42288251046a175412e80110c4a0bb432294671ac206fc44689b5003e0bd436b912b08864dbc12d80110422535c109873b213a00c401a80131a3e3dec7bf8e8b059a3e02015c25b08a2001400881c7079e00ac1d383ab005a4c54360948504fa538c3778284805b114400883cf000a00ac1d3853d07560974128804b02de17540168427060a06e2016c3a70a7a45741f59129012a26d43bc808b01f500ae190801102de00b4008936f005500b600d8011157600bc46d802c806300447728e7b04ee3b1a015c02b13ba3abc0a58e80805b136c001402ba20e534a013cd1f1d15005e58086291f6d004e78c90451ea200fc45a40118466004403680790026003c03e8027002e01f402a80f706ed009e0368079053a0a845b2806d00f2003c02389870042005e9b78016804336a447c874e80270044042801300da01e414e822b0006135455493d127c6033453486e7083a00b40cc8166802b0ce44b94013802600442ad864f0c4a096c0368079051e08ac00a936f003b3edc76685951e5d00561a280548027096c49f8011043201b403c81e7000a535c10987430f320a7c115801306e23c5c3188f1480274dbc7618f170b2a3bc2008c013002205940b08015052607c200bc06d00560a741478f98802b004c008800107324dbc1f5800c8023004412d8233001e0232008c2330022004c000808d001e08ac1288015229a1b2200ac08d001e079c14f85d50776071c914810f05ea0052008c22b002602340078251046e1cbc14f828f0c9e00049b780111dee0bd46b04013845608cc11b800100da005c043928d0026098c00e88c700f10076946801300be011c04392f10002193caba84910bee17bc309874f227e01641f586c320cd005e119808d118e08cc046829d053e25dc12d822b002e123c2054017a69608dc119864f27920bd4000829d053e25dc1288015a6de00467618f191a2e3bca007c29d0861003621586c30049002e1a793b303f1000e005800d001e0c845c886e700062e4c0348017067603a40488011010a00540838d0508a241848e3911b089608d434886950be217e45b483a7036618142eb8b89004e168c9678b8c802b0044006800b00062e4c007832100d20cfc585833b01d2287c5c886e702f2024400b841d040a00040e68b8d0106122c5c58b8908f20d8c2d1928b0fde0eb487a83eb0152068a008c00b1709000e005800303aa2e52001c00d0016287c5c8841d001e19e40018339161641e43f687b5002202445c2855b010a0e9c25c8373084635fc5c440118016)))) (q (q (ReplayFast.packedGroup 4 0xc47488eb51d0e3ac40fe8525011e0094754800f1d4e0ff400984471d59004e3e283610b964d8c6cf84850af63a2a006c2350452001c00680930012004492694d70006084c9b7873b00623edc7a78051088e40f41b080f10ed209447c0400fa10e1bcc1ae939906f200a429594f104e64c92006c2350126004492694d704261d0c3cc9109046a024ca6b8229000e002413b82d5020e17840ef80311ea23d0c0f28025039e08a47a1802501263d447a6808f1e8a0ff40018f2f046a535c008924d04261cfc40987430e2a1cec3e28427001a111c9b18f48801b3d447a68011249a12144038f27013e2482004c00926de000c00886368013000c004827726de2bba004c00326de23a2003c007045208d40018011001208d411480930022493411787430f320034001936f002a0a6400b801c801b024c08e800300220a0c41d94628013096c04d81a904ee22f2003cb270007002411a8229001e004c15380030e9e4dbc00a400380260a9c004800f01ee162408382350452024c001801105da0bac003936f020600546d48249048e003406a811b06b2111c160806b25ba45bc1f58101024d003607b82eb000e040c6d4831304920b0c11a82290126325422392dd001a2f7c1d39585032900364cf80bf0d3e00340fb81d0802b00448238eb704ee) (ReplayFast.packedGroup 3 0x2412d800f249a4e243a1879904a21424001800d002604f485f8223088e00541d3912917d2080400c82b5063e24cc0d6883b01223ed41728566802b000c463847302860452009d313074e1b22007c00326de0e2a004c0070012004410893890e861e6400740098012000c00889dd053e39f2007c009002208442848003001a0a7c8848ef6801b0dc47c54009851e0a5c1734007845208d400180110012096c11482350006004400380098012037414a936f1d210026001800903520a54005d36f1f6d002613b936f0006002c14a8f2e800f001c1148235002200349b78eb30022024c004924d29ae000c109936f0e76)) (q (ReplayFast.packedGroup 2 0xc12d924d27121d0c3cc800913ba0a3c1b88e908013001c008800104b649349c4873f10261d0c3cc871504a21424004828f0022493441d89591ed2008c21e8fe48013001c2a0801104760024000825b249a094400686250576055428f801322ba00ac6244013800611cc9b78faa801b001c2a080110476) (q (ReplayFast.packedGroup 1 0x1c0048001001a004406e829d13b900360068295051e279a006c0371bd61d0c3cc8003001a0a747cc910f1f4d0036001936f1f15002600380110a12) (ReplayFast.packedGroup 0 0xe0004001800f000a0104147800a8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31128 : (runProg 6 (evenMask 217) (s31128,get4 s31128 0) p31128).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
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
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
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
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [44, 47] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h38 h82 h84 h86 h88 h98 h106 h108 h110 h112
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u90 := (R u26 Z1288 26)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s31128 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,(R Z7681 u108 108),(R u1 Z3 1)⟩,⟨(R u15 Z765 15),(R Z4746 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2009,(R Z5624 u38 38),Z2009,Z2009⟩,⟨(R u63 Z3023 63),Z6527,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z182,(R (R Z4014 u38 38) u72 72),Z182,Z182⟩,⟨Z1277,(R Z4906 u87 87),Z1277,Z1277⟩,⟨(R (R Z2263 u36 36) u42 42),(R (R Z5765 u36 36) u120 120),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3197,(R Z6738 u98 98),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4336 u38 38) u87 87),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1467,(R Z5053 u112 112),Z1467,Z1467⟩,⟨Z2541,Z5980,Z2541,Z2541⟩,⟨Z3327,Z7107,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z634 15),(R Z4559 u36 36),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1797,(R Z5452 u87 87),Z1797,Z1797⟩,⟨Z2755,Z6272,Z2755,Z2755⟩,⟨Z3613,(R Z7450 u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3828,Z7715,(R u65 Z26 65)⟩,⟨(R u84 Z951 84),(R (R (R Z4803 u36 36) u72 72) u87 87),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5670 u36 36),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z3063 127),(R Z6558 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4078 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 (R u18 Z1303 18) 26),(R (R Z4962 u87 87) u112 112),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2347,(R (R Z5787 u36 36) u120 120),Z2347,Z2347⟩,⟨(R Z3228 u110 110),Z6832,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4432 u36 36),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1500,(R Z5127 u96 96),Z1500,Z1500⟩,⟨(R u49 Z2595 49),Z6040,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3420,Z7157,Z3420,Z3420⟩⟩,⟨⟨Z691,(R Z4604 u38 38),Z691,Z691⟩,⟨Z1863,(R (R (R Z5470 u36 36) u87 87) u120 120),Z1863,Z1863⟩,⟨(R u63 Z2811 63),Z6323,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3645,(R Z7583 u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R (R Z7760 u98 98) u108 108),(R u1 Z44 1)⟩,⟨Z1038,(R (R Z4840 u38 38) u72 72),Z1038,Z1038⟩,⟨(R u106 Z2116 106),(R (R (R Z5714 u36 36) u96 96) u120 120),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3101,Z6604,Z3101,Z3101⟩⟩,⟨⟨(R u86 Z292 86),Z4118,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1369,(R Z5006 u96 96),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5812 u38 38) u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),Z6883,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4480 u38 38),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5156 u36 36),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2647,Z6120,Z2647,Z2647⟩,⟨Z3493,Z7352,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z726 15),Z4686,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1901,(R (R Z5495 u87 87) u112 112),Z1901,Z1901⟩,⟨(R u49 Z2921 49),Z6423,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3691,Z7630,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3939 u38 38),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1122 86),(R (R Z4871 u38 38) u72 72),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2203,(R Z5746 u96 96),Z2203,Z2203⟩,⟨(R u63 Z3139 63),Z6672,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z375,Z4172,Z375,Z375⟩,⟨Z1404,(R (R Z5025 u38 38) u112 112),Z1404,Z1404⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z5859 u112 112),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3269 63),(R Z6994 u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z602,(R (R Z4520 u38 38) u96 96),Z602,Z602⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5189 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),Z6234,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3543,(R Z7413 u98 98),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z747 79),(R Z4716 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1966,(R (R Z5599 u38 38) u96 96),Z1966,Z1966⟩,⟨Z2965,(R Z6473 u108 108),Z2965,Z2965⟩,⟨Z3741,(R (R Z7648 u98 98) u110 110),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3795,(R Z7688 u98 98),(R u1 Z8 1)⟩,⟨(R u79 Z785 79),(R Z4750 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2019,(R (R Z5647 u112 112) u120 120),Z2019,Z2019⟩,⟨(R u63 Z3031 63),(R Z6536 u98 98),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z194,(R Z4032 u72 72),Z194,Z194⟩,⟨(R Z1285 u90 90),Z4916,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2301,(R (R Z5775 u36 36) u112 112),Z2301,Z2301⟩,⟨Z3201,Z6782,Z3201,Z3201⟩⟩,⟨⟨(R u26 Z465 26),(R Z4350 u87 87),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1471,(R Z5090 u87 87),Z1471,Z1471⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z5992 u98 98),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3353,(R Z7118 u98 98),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z648 79),(R Z4572 u36 36),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1801,(R (R Z5456 u87 87) u96 96),Z1801,Z1801⟩,⟨(R (R Z2778 u22 22) u38 38),Z6283,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3617,Z7567,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3832,Z7731,(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4808 u72 72) u87 87),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R (R Z2081 u72 72) u112 112) u120 120),(R (R Z5676 u38 38) u112 112),(R (R (R Z2081 u72 72) u112 112) u120 120),(R (R (R Z2081 u72 72) u112 112) u120 120)⟩,⟨Z3085,(R Z6563 u98 98),Z3085,Z3085⟩⟩,⟨⟨Z247,(R Z4086 u38 38),Z247,Z247⟩,⟨(R u26 (R u18 Z1308 18) 26),(R Z4980 u96 96),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2364,(R (R Z5793 u38 38) u120 120),Z2364,Z2364⟩,⟨(R u63 Z3234 63),(R Z6840 u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4450,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1506 26),Z5137,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2609 49),Z6059,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3452,Z7306,Z3452,Z3452⟩⟩,⟨⟨Z697,(R Z4614 u38 38),Z697,Z697⟩,⟨(R Z1869 u108 108),(R (R Z5475 u38 38) u87 87),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u127 Z2846 127),(R Z6336 u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3661,Z7587,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R Z7768 u98 98),(R u65 Z66 65)⟩,⟨(R u86 Z1058 86),(R (R (R Z4855 u72 72) u96 96) u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110),(R (R Z5719 u38 38) u96 96),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110)⟩,⟨(R Z3118 u108 108),Z6624,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z302 15),Z4142,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1382,(R Z5010 u96 96),Z1382,Z1382⟩,⟨Z2466,(R Z5816 u38 38),Z2466,Z2466⟩,⟨(R u127 Z3255 127),Z6959,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z580,Z4494,Z580,Z580⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5161 u38 38) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6131 u98 98),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3500,(R Z7356 u98 98),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z731 15),(R Z4694 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1911,(R (R Z5499 u87 87) u112 112),Z1911,Z1911⟩,⟨(R u49 Z2930 49),(R Z6435 u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3701,Z7636,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3963 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1153 u24 24),(R Z4877 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2214,(R (R Z5750 u96 96) u120 120),Z2214,Z2214⟩,⟨(R u127 Z3153 127),(R Z6683 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z379 u24 24),Z4182,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1413,Z5030,Z1413,Z1413⟩,⟨(R u113 Z2528 113),(R Z5867 u120 120),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3273 63),(R Z7017 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z612,(R Z4532 u96 96),Z612,Z612⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5432 u87 87) u96 96),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2718 49),Z6246,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3572,(R Z7424 u98 98),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z751 79),(R Z4724 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1974 u110 110),(R Z5606 u96 96),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u26 Z2983 26),Z6487,(R u26 Z2983 26),(R u26 Z2983 26)⟩,⟨Z3747,(R Z7655 u108 108),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3811,(R (R Z7693 u98 98) u110 110),(R (R u1 Z18 1) u17 17)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4758 u36 36) u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2028,(R (R Z5653 u36 36) u96 96),Z2028,Z2028⟩,⟨(R u127 Z3045 127),(R Z6544 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4042 u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u26 Z1291 26),(R Z4953 u87 87),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2318,(R (R Z5779 u36 36) u112 112),Z2318,Z2318⟩,⟨Z3210,(R Z6808 u98 98),Z3210,Z3210⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4358 u87 87) u120 120),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1490,(R Z5094 u87 87),Z1490,Z1490⟩,⟨(R u49 Z2549 49),Z6003,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3373,Z7127,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4580 u36 36) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1812,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1812,Z1812⟩,⟨(R u86 Z2789 86),Z6290,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3632,(R Z7574 u110 110),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z35,Z3858,(R (R Z7749 u98 98) u108 108),Z35⟩,⟨(R u84 Z1006 84),(R (R Z4812 u72 72) u87 87),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2104 u42 42),(R Z5683 u112 112),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3091,(R Z6568 u98 98),Z3091,Z3091⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4098,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1349,(R Z4987 u112 112),Z1349,Z1349⟩,⟨(R Z2372 u38 38),(R (R Z5804 u38 38) u120 120),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3239 63),(R (R Z6844 u98 98) u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4462,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u26 Z1513 26),(R (R Z5144 u96 96) u112 112),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2623 113),Z6068,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3462,Z7331,Z3462,Z3462⟩⟩,⟨⟨Z709,(R Z4634 u112 112),Z709,Z709⟩,⟨Z1886,(R (R Z5479 u38 38) u87 87),Z1886,Z1886⟩,⟨Z2870,Z6404,Z2870,Z2870⟩,⟨Z3668,(R Z7591 u98 98),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R Z7824 u108 108),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z4860 u36 36) u72 72),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110),(R (R Z5723 u38 38) u96 96),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110)⟩,⟨(R Z3122 u108 108),(R Z6636 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4152 u36 36),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1392,(R Z5015 u36 36),Z1392,Z1392⟩,⟨Z2479,(R (R Z5832 u112 112) u120 120),Z2479,Z2479⟩,⟨(R u127 Z3259 127),Z6968,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z586,Z4506,Z586,Z586⟩,⟨(R Z1628 u24 24),(R Z5168 u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u84 Z2682 84),Z6140,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3517,(R Z7360 u98 98),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z737 15),(R Z4700 u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1918,(R (R (R Z5503 u87 87) u112 112) u120 120),Z1918,Z1918⟩,⟨(R u113 Z2943 113),Z6452,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3722,Z7640,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z152,(R Z3980 u72 72),Z152,Z152⟩,⟨(R u26 Z1238 26),(R (R Z4890 u72 72) u112 112),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R Z2237 u108 108),(R (R Z5756 u36 36) u38 38),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3164 127),(R Z6695 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4318 u87 87),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u84 Z1440 84),Z5034,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2532 113),(R Z5871 u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,(R Z7058 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4540 u96 96) u112 112),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5442 u87 87),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2732 113),(R Z6255 u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3579,Z7436,Z3579,Z3579⟩⟩,⟨⟨(R u79 Z755 79),(R Z4733 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1978,(R (R Z5613 u36 36) u112 112),Z1978,Z1978⟩,⟨(R u106 Z2997 106),(R Z6496 u98 98),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3760,Z7666,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3817,Z7698,(R u65 Z22 65)⟩,⟨Z935,(R Z4767 u72 72),Z935,Z935⟩,⟨Z2039,(R (R Z5660 u96 96) u120 120),Z2039,Z2039⟩,⟨(R u127 Z3056 127),(R (R Z6551 u98 98) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4064 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R (R Z4957 u38 38) u87 87),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨(R Z2342 u110 110),(R (R (R Z5783 u36 36) u112 112) u120 120),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3224 u110 110),(R Z6819 u98 98),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u106 Z500 106),Z4422,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1495,(R (R Z5099 u87 87) u120 120),Z1495,Z1495⟩,⟨(R u113 Z2569 113),Z6019,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3392,(R Z7135 u98 98),Z3392,Z3392⟩⟩,⟨⟨Z680,(R Z4587 u36 36),Z680,Z680⟩,⟨Z1817,(R (R Z5465 u36 36) u87 87),Z1817,Z1817⟩,⟨(R u86 Z2799 86),(R Z6310 u98 98),(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3639,(R Z7578 u98 98),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R Z7753 u98 98),(R u1 Z39 1)⟩,⟨(R u84 Z1016 84),(R (R Z4834 u72 72) u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u106 Z2110 106),(R (R Z5709 u36 36) u96 96),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3095,Z6591,Z3095,Z3095⟩⟩,⟨⟨Z282,(R Z4108 u112 112),Z282,Z282⟩,⟨Z1362,Z5001,Z1362,Z1362⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5808 u38 38) u120 120),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),(R Z6864 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4470 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1534 86),(R Z5152 u36 36),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2634 113),Z6092,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3467,(R Z7343 u98 98),Z3467,Z3467⟩⟩,⟨⟨(R Z720 u110 110),Z4676,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1896 u38 38),(R (R Z5484 u87 87) u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2884 u24 24),(R Z6411 u98 98),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3684,(R Z7596 u98 98),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3903,(R Z7847 u108 108),(R u65 Z115 65)⟩,⟨(R u86 Z1111 86),(R (R Z4866 u36 36) u72 72),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2193,(R Z5730 u96 96),Z2193,Z2193⟩,⟨(R u63 Z3127 63),(R Z6660 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4158,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1397 26),(R Z5019 u36 36),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2512 49),(R Z5836 u120 120),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3265 63),Z6981,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z591,(R (R Z4514 u36 36) u96 96),Z591,Z591⟩,⟨Z1659,(R Z5184 u120 120),Z1659,Z1659⟩,⟨(R u84 Z2689 84),(R Z6156 u110 110),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3525,Z7396,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z743 79),Z4708,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1923,(R (R Z5507 u87 87) u120 120),Z1923,Z1923⟩,⟨(R u113 Z2953 113),Z6460,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3730,(R Z7644 u98 98),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4006 u72 72) u96 96),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1247,(R (R Z4899 u72 72) u112 112),Z1247,Z1247⟩,⟨Z2248,(R (R Z5760 u36 36) u38 38),Z2248,Z2248⟩,⟨Z3177,Z6712,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4328 u87 87) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1455,Z5049,Z1455,Z1455⟩,⟨(R u113 Z2536 113),Z5950,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3321,Z7100,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z621 15),(R Z4548 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1788 u36 36),(R Z5448 u87 87),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2744 113),Z6263,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3594,Z7443,Z3594,Z3594⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4741 u36 36) u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2001,(R Z5620 u38 38),Z2001,Z2001⟩,⟨(R u106 Z3008 106),(R Z6515 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3764,(R Z7673 u108 108),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3774,Z7685,(R u1 Z4 1)⟩,⟨(R u15 Z766 15),(R (R Z4747 u72 72) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2010,(R Z5628 u112 112),Z2010,Z2010⟩,⟨(R u63 Z3024 63),Z6531,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4018 u72 72),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1280,(R Z4910 u96 96),Z1280,Z1280⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z5766 u36 36),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3198,Z6741,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z452 65),(R Z4338 u87 87),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1468,(R Z5054 u120 120),Z1468,Z1468⟩,⟨(R u49 Z2542 49),Z5983,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3328,(R Z7108 u98 98),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z645 79),(R Z4566 u36 36),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1798,(R Z5453 u87 87),Z1798,Z1798⟩,⟨Z2764,(R Z6276 u108 108),Z2764,Z2764⟩,⟨Z3614,(R Z7452 u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3829,Z7717,(R u65 Z27 65)⟩,⟨(R u84 Z952 84),(R (R (R Z4804 u38 38) u72 72) u87 87),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2057,(R Z5671 u36 36),Z2057,Z2057⟩,⟨Z3068,(R Z6559 u98 98),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z238 65),(R Z4080 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1304 26),(R (R Z4963 u87 87) u120 120),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2351,(R Z5788 u36 36),Z2351,Z2351⟩,⟨(R Z3229 u110 110),(R Z6834 u108 108),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4434 u38 38),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u26 Z1501 26),(R Z5128 u36 36),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2597 49),Z6052,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3434,Z7171,Z3434,Z3434⟩⟩,⟨⟨Z692,(R (R Z4606 u38 38) u112 112),Z692,Z692⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z5471 u36 36) u87 87),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u63 Z2814 63),Z6328,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3647,(R Z7584 u110 110),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3875,(R (R Z7762 u98 98) u108 108),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R (R Z4849 u36 36) u72 72) u96 96),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u106 Z2119 106),(R (R Z5715 u36 36) u96 96),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3108,(R Z6615 u110 110),Z3108,Z3108⟩⟩,⟨⟨(R u86 Z293 86),Z4120,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1370,(R Z5007 u96 96),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5813 u38 38) u112 112),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3252 127),(R Z6891 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z565,Z4482,Z565,Z565⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5157 u38 38),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2652,Z6124,Z2652,Z2652⟩,⟨Z3495,(R Z7353 u98 98),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z727 15),Z4688,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1905,(R (R Z5496 u87 87) u120 120),Z1905,Z1905⟩,⟨(R u49 Z2926 49),Z6424,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3692,Z7631,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3943,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R (R Z4872 u38 38) u72 72) u112 112),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2205,(R (R (R Z5747 u96 96) u112 112) u120 120),Z2205,Z2205⟩,⟨(R u63 Z3140 63),(R (R Z6675 u108 108) u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4174 u112 112),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u26 Z1406 26),(R (R Z5026 u38 38) u120 120),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2525 113),(R Z5860 u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),(R (R Z6996 u98 98) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z603,(R Z4522 u96 96),Z603,Z603⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5190 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),Z6236,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3563,(R Z7418 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z748 79),(R Z4718 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1971 u98 98) u110 110),(R Z5600 u96 96),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨Z2976,(R Z6474 u108 108),Z2976,Z2976⟩,⟨Z3742,(R Z7649 u98 98),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R Z7690 u98 98),(R u1 Z9 1)⟩,⟨(R (R (R Z810 u72 72) u96 96) u112 112),(R (R Z4753 u72 72) u87 87),(R (R (R Z810 u72 72) u96 96) u112 112),(R (R (R Z810 u72 72) u96 96) u112 112)⟩,⟨Z2024,(R Z5648 u112 112),Z2024,Z2024⟩,⟨(R u63 Z3035 63),(R Z6539 u98 98),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4034 u72 72) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1286 u90 90),(R Z4917 u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2303,(R (R Z5776 u36 36) u120 120),Z2303,Z2303⟩,⟨Z3202,(R Z6783 u98 98),Z3202,Z3202⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4354 u87 87) u112 112),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1478,(R (R Z5091 u87 87) u96 96),Z1478,Z1478⟩,⟨(R u49 Z2546 49),Z5995,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,Z7121,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4574 u36 36) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1808,(R (R Z5458 u87 87) u96 96),Z1808,Z1808⟩,⟨(R (R Z2779 u22 22) u38 38),Z6284,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3618,(R Z7568 u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3840,(R (R Z7736 u98 98) u108 108),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R (R Z4809 u72 72) u87 87) u112 112),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R Z5677 u38 38) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,⟨Z3086,(R Z6564 u98 98),Z3086,Z3086⟩⟩,⟨⟨Z249,(R Z4087 u38 38),Z249,Z249⟩,⟨(R u26 Z1311 26),(R Z4981 u36 36),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5795 u38 38),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3235 63),(R Z6841 u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4454 u112 112),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u26 Z1507 26),(R (R Z5138 u36 36) u96 96),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2610 49),(R Z6062 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3456,Z7320,Z3456,Z3456⟩⟩,⟨⟨Z702,(R Z4618 u38 38),Z702,Z702⟩,⟨(R (R Z1870 u98 98) u108 108),(R (R Z5476 u38 38) u87 87),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u127 Z2849 127),Z6343,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3663,(R Z7588 u98 98),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3881,(R Z7798 u108 108),(R (R Z87 u82 82) u98 98)⟩,⟨(R u86 Z1059 86),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110),(R (R Z5720 u38 38) u96 96),(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110)⟩,⟨Z3119,Z6628,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z305 15),(R Z4146 u96 96),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1388,(R Z5011 u96 96),Z1388,Z1388⟩,⟨Z2467,(R Z5824 u112 112),Z2467,Z2467⟩,⟨(R u127 Z3256 127),Z6960,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z581,(R Z4498 u112 112),Z581,Z581⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5162 u38 38) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6132 u98 98),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3501,(R (R Z7357 u98 98) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z732 15),(R Z4695 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1912,(R (R Z5500 u87 87) u120 120),Z1912,Z1912⟩,⟨(R u49 Z2932 49),(R Z6436 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3703,Z7637,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z139,Z3967,Z139,Z139⟩,⟨(R Z1154 u24 24),(R (R Z4879 u72 72) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2229,(R Z5752 u96 96),Z2229,Z2229⟩,⟨(R u127 Z3154 127),(R Z6684 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z406,Z4184,Z406,Z406⟩,⟨(R u84 Z1428 84),Z5031,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2529 113),Z5868,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3274 63),(R Z7018 u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4534 u96 96),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5439 u87 87) u112 112),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2719 49),Z6248,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3574,(R Z7429 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u79 Z752 79),(R Z4726 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1975 u98 98) u110 110),(R Z5607 u96 96),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R Z2986 u42 42),Z6492,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3756,Z7659,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R Z7694 u98 98),(R u65 Z19 65)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R Z4759 u38 38) u72 72),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z2029,(R (R Z5654 u38 38) u96 96),Z2029,Z2029⟩,⟨(R u127 Z3049 127),(R Z6547 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4046 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1292 26),(R Z4954 u87 87),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2319,(R (R Z5780 u36 36) u120 120),Z2319,Z2319⟩,⟨Z3214,(R Z6813 u108 108),Z3214,Z3214⟩⟩,⟨⟨(R u106 Z492 106),(R Z4362 u87 87),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1491,(R Z5096 u87 87),Z1491,Z1491⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6007,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3375,(R Z7130 u98 98),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z660 79),(R Z4582 u36 36),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1813,(R (R Z5462 u87 87) u96 96),Z1813,Z1813⟩,⟨Z2796,Z6291,Z2796,Z2796⟩,⟨Z3633,Z7575,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R (R Z7750 u98 98) u110 110),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z4827 u72 72) u96 96),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z2105 u42 42),(R Z5694 u112 112),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3092,Z6580,Z3092,Z3092⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4100,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1355,(R Z4988 u120 120),Z1355,Z1355⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5805 u38 38),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3241 63),(R Z6845 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4464,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1516,(R Z5147 u96 96),Z1516,Z1516⟩,⟨(R u113 Z2624 113),(R Z6084 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3463,Z7332,Z3463,Z3463⟩⟩,⟨⟨Z714,(R Z4636 u112 112),Z714,Z714⟩,⟨(R Z1892 u38 38),(R (R Z5480 u38 38) u87 87),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2871,Z6407,Z2871,Z2871⟩,⟨Z3670,(R (R Z7592 u98 98) u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R Z7825 u108 108),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4863 u36 36) u72 72),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2189,(R (R Z5724 u38 38) u96 96),Z2189,Z2189⟩,⟨(R Z3123 u108 108),(R Z6639 u110 110),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4154 u38 38),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1393,(R Z5016 u36 36),Z1393,Z1393⟩,⟨(R u49 Z2509 49),(R Z5833 u112 112),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),(R Z6972 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z587,Z4508,Z587,Z587⟩,⟨Z1629,(R Z5169 u120 120),Z1629,Z1629⟩,⟨(R u84 Z2683 84),Z6143,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3519,(R Z7361 u98 98),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z739 15),Z4702,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1919,(R (R Z5504 u87 87) u112 112),Z1919,Z1919⟩,⟨(R u113 Z2946 113),(R Z6455 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3726,Z7641,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z3990 u72 72) u87 87),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u26 Z1239 26),(R (R Z4891 u72 72) u120 120),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R Z2238 u108 108),(R (R (R Z5757 u36 36) u38 38) u112 112),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3165 127),(R Z6696 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4322 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5044 u120 120),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2533 113),(R Z5872 u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,(R Z7072 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4542 u96 96) u120 120),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1765,(R (R Z5443 u87 87) u96 96),Z1765,Z1765⟩,⟨(R u113 Z2738 113),(R Z6256 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3589,Z7437,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4736 u72 72) u87 87),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1989,(R (R Z5614 u36 36) u120 120),Z1989,Z1989⟩,⟨Z3002,Z6500,Z3002,Z3002⟩,⟨Z3761,(R Z7668 u108 108),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R Z7701 u110 110),(R u65 Z23 65)⟩,⟨(R (R Z938 u17 17) u20 20),(R (R Z4800 u72 72) u87 87),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨Z2040,(R Z5662 u96 96),Z2040,Z2040⟩,⟨(R u127 Z3057 127),(R (R Z6552 u98 98) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4070,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1298 26),(R Z4958 u87 87),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2343 u110 110),(R (R Z5784 u36 36) u112 112),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3225,Z6822,Z3225,Z3225⟩⟩,⟨⟨(R u106 Z503 106),(R Z4426 u96 96),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1496,(R Z5100 u87 87),Z1496,Z1496⟩,⟨(R u113 Z2572 113),Z6023,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3395,(R Z7136 u98 98),Z3395,Z3395⟩⟩,⟨⟨Z688,(R Z4588 u36 36),Z688,Z688⟩,⟨Z1850,(R (R Z5467 u36 36) u87 87),Z1850,Z1850⟩,⟨(R Z2800 u120 120),(R Z6311 u98 98),(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3641,Z7579,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3866,(R (R Z7754 u98 98) u108 108),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4836 u72 72),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u106 Z2112 106),(R (R Z5711 u36 36) u96 96),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3096,Z6595,Z3096,Z3096⟩⟩,⟨⟨(R u86 Z283 86),(R Z4110 u120 120),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1363,(R (R Z5002 u36 36) u96 96),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5809 u38 38),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),Z6868,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4472 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u86 Z1535 86),(R (R Z5153 u36 36) u112 112),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2635 113),Z6095,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3488,Z7344,Z3488,Z3488⟩⟩,⟨⟨(R Z721 u110 110),(R Z4678 u112 112),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1897,(R (R Z5485 u87 87) u120 120),Z1897,Z1897⟩,⟨(R Z2885 u24 24),(R Z6412 u98 98),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3686,Z7617,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3915 u87 87),(R Z7848 u108 108),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4867 u36 36) u72 72),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2197,(R (R Z5739 u96 96) u112 112),Z2197,Z2197⟩,⟨(R u63 Z3128 63),Z6663,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4166,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1398 26),(R Z5020 u36 36),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2514 49),(R Z5853 u112 112),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3266 63),(R Z6982 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z593,(R (R Z4516 u36 36) u96 96),Z593,Z593⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5185,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2693 84),Z6159,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3536,Z7397,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4710 u112 112) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1953,(R Z5508 u87 87),Z1953,Z1953⟩,⟨(R u113 Z2955 113),Z6464,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3733,(R Z7645 u98 98),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z176,(R (R Z4008 u72 72) u96 96),Z176,Z176⟩,⟨Z1254,(R (R Z4900 u72 72) u112 112),Z1254,Z1254⟩,⟨Z2249,(R Z5762 u36 36),Z2249,Z2249⟩,⟨Z3185,(R Z6721 u98 98),Z3185,Z3185⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4330 u36 36) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1456,Z5050,Z1456,Z1456⟩,⟨(R u113 Z2537 113),Z5959,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,(R Z7102 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z622 15),(R Z4550 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1789 u36 36),(R Z5449 u87 87),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2745 113),Z6264,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3595,(R Z7444 u98 98),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4742 u38 38) u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2002,(R (R Z5621 u38 38) u112 112),Z2002,Z2002⟩,⟨(R Z3013 u90 90),(R Z6516 u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3765,(R (R Z7678 u108 108) u110 110),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3793,Z7686,(R u1 Z5 1)⟩,⟨(R u15 Z767 15),(R (R Z4748 u72 72) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2015,Z5630,Z2015,Z2015⟩,⟨(R u63 Z3025 63),(R Z6534 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4026 u72 72),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1282 u90 90),(R Z4912 u38 38),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2295,(R Z5767 u36 36),Z2295,Z2295⟩,⟨Z3199,Z6747,Z3199,Z3199⟩⟩,⟨⟨Z455,(R Z4340 u87 87),Z455,Z455⟩,⟨Z1469,(R Z5055 u120 120),Z1469,Z1469⟩,⟨(R u49 Z2543 49),(R Z5990 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,Z7111,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z646 79),(R Z4568 u36 36),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1799,(R (R (R Z5454 u36 36) u87 87) u96 96),Z1799,Z1799⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6280 u110 110),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3615,(R Z7482 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R Z7724 u108 108),(R u65 Z28 65)⟩,⟨(R u84 Z953 84),(R (R Z4805 u72 72) u87 87),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R (R Z2079 u72 72) u120 120),(R Z5674 u38 38),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨Z3071,(R Z6560 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z239 65),(R Z4082 u36 36),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R Z4964 u87 87),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2352,(R Z5791 u38 38),Z2352,Z2352⟩,⟨(R u63 Z3232 63),(R Z6835 u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4446,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1503,(R Z5129 u38 38),Z1503,Z1503⟩,⟨(R u49 Z2598 49),Z6055,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3437,Z7296,Z3437,Z3437⟩⟩,⟨⟨Z694,(R (R Z4608 u38 38) u112 112),Z694,Z694⟩,⟨(R (R Z1866 u98 98) u108 108),(R (R Z5472 u36 36) u87 87),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u63 Z2815 63),(R Z6332 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3649,Z7585,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R Z7766 u98 98),(R u65 Z62 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R (R Z4850 u38 38) u72 72) u96 96),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2135,(R (R Z5716 u36 36) u96 96),Z2135,Z2135⟩,⟨Z3110,(R Z6616 u110 110),Z3110,Z3110⟩⟩,⟨⟨(R Z295 u72 72),(R Z4130 u87 87),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1371,(R (R Z5008 u96 96) u112 112),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5814 u38 38) u120 120),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),Z6894,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z574,Z4490,Z574,Z574⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5159 u38 38),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2658,Z6128,Z2658,Z2658⟩,⟨Z3496,(R Z7354 u98 98),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z728 15),Z4690,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1906,(R Z5497 u87 87),Z1906,Z1906⟩,⟨(R u49 Z2927 49),Z6428,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3697,(R Z7633 u98 98),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3955,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1141,(R (R (R Z4873 u38 38) u72 72) u120 120),Z1141,Z1141⟩,⟨Z2211,(R (R Z5748 u96 96) u112 112),Z2211,Z2211⟩,⟨(R u127 Z3151 127),(R (R Z6676 u108 108) u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4176 u112 112),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u26 Z1407 26),(R Z5027 u38 38),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2526 113),(R (R Z5863 u112 112) u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3271 63),(R Z6998 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z605,(R Z4524 u96 96),Z605,Z605⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5191 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2712 49),Z6242,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3564,Z7420,Z3564,Z3564⟩⟩,⟨⟨(R u79 Z749 79),(R Z4720 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1972 u98 98) u110 110),(R (R Z5604 u96 96) u112 112),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R u26 Z2978 26),(R Z6475 u108 108),(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3745,(R Z7650 u98 98),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3800,(R Z7691 u98 98),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4756 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2025,(R Z5650 u120 120),Z2025,Z2025⟩,⟨(R u63 Z3036 63),(R Z6540 u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4036 u72 72) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1287,Z4919,Z1287,Z1287⟩,⟨Z2304,(R Z5777 u36 36),Z2304,Z2304⟩,⟨Z3203,Z6806,Z3203,Z3203⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4355 u87 87) u112 112),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1479,(R (R Z5092 u36 36) u87 87),Z1479,Z1479⟩,⟨(R u49 Z2547 49),Z5996,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3359,(R Z7123 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4576 u36 36) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1810,(R (R Z5459 u87 87) u96 96),Z1810,Z1810⟩,⟨Z2787,Z6287,Z2787,Z2787⟩,⟨Z3619,Z7571,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3847,(R Z7741 u98 98),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2083,(R Z5678 u38 38),Z2083,Z2083⟩,⟨Z3087,(R Z6566 u98 98),Z3087,Z3087⟩⟩,⟨⟨Z258,(R Z4088 u38 38),Z258,Z258⟩,⟨Z1341,(R Z4982 u38 38),Z1341,Z1341⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5802 u38 38),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3237 63),(R Z6842 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4456 u112 112),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1510,(R (R Z5139 u38 38) u96 96),Z1510,Z1510⟩,⟨(R u113 Z2621 113),(R Z6063 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3458,Z7321,Z3458,Z3458⟩⟩,⟨⟨Z703,(R Z4620 u38 38),Z703,Z703⟩,⟨Z1871,(R (R (R Z5477 u38 38) u87 87) u112 112),Z1871,Z1871⟩,⟨(R (R Z2855 u87 87) u120 120),Z6344,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3665,(R Z7589 u98 98),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z88,Z3882,(R (R Z7808 u108 108) u110 110),Z88⟩,⟨Z1069,(R (R Z4857 u72 72) u96 96),Z1069,Z1069⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R Z5721 u38 38) u96 96) u112 112),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R Z3120 u108 108),Z6631,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4148 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1389,(R (R Z5012 u36 36) u38 38),Z1389,Z1389⟩,⟨Z2477,Z5826,Z2477,Z2477⟩,⟨(R u127 Z3257 127),(R Z6961 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z583,(R Z4500 u112 112),Z583,Z583⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5163 u38 38),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6135,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3505,(R (R Z7358 u98 98) u110 110),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z734 15),(R Z4696 u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1913,(R Z5501 u87 87),Z1913,Z1913⟩,⟨Z2935,Z6444,Z2935,Z2935⟩,⟨Z3716,(R Z7638 u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z141,(R Z3974 u72 72),Z141,Z141⟩,⟨Z1235,(R Z4881 u72 72),Z1235,Z1235⟩,⟨Z2230,(R (R Z5753 u36 36) u38 38),Z2230,Z2230⟩,⟨(R u127 Z3162 127),(R Z6688 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4186,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 Z1429 84),(R Z5032 u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2530 113),(R (R Z5869 u112 112) u120 120),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),(R Z7030 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4536 u96 96),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5440 u87 87) u120 120),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2727 113),Z6250,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3575,Z7431,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z753 79),(R Z4728 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1976 u98 98) u110 110),(R (R Z5608 u36 36) u38 38),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨Z2992,(R Z6494 u98 98),Z2992,Z2992⟩,⟨Z3758,(R Z7662 u108 108),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3814,(R Z7695 u98 98),(R u65 Z20 65)⟩,⟨Z917,(R (R Z4764 u72 72) u112 112),Z917,Z917⟩,⟨Z2030,(R Z5657 u96 96),Z2030,Z2030⟩,⟨(R u127 Z3050 127),(R Z6548 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4048 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R (R Z4955 u87 87) u96 96),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2338,(R Z5781 u36 36),Z2338,Z2338⟩,⟨Z3216,Z6817,Z3216,Z3216⟩⟩,⟨⟨Z496,(R Z4364 u87 87),Z496,Z496⟩,⟨Z1492,(R Z5097 u87 87),Z1492,Z1492⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6015 u110 110),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3378,(R (R Z7132 u98 98) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z669,(R Z4584 u36 36),Z669,Z669⟩,⟨Z1814,(R (R Z5463 u87 87) u96 96),Z1814,Z1814⟩,⟨(R u86 Z2797 86),Z6292,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3635,Z7576,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R Z7751 u98 98),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z4828 u36 36) u72 72),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2107 u42 42),(R Z5704 u112 112),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3093,(R Z6587 u110 110),Z3093,Z3093⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4104,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1356,Z4989,Z1356,Z1356⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z5806 u38 38),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3242 63),(R Z6846 u98 98),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4466,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u26 Z1519 26),(R (R Z5148 u36 36) u38 38),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2632 113),(R Z6087 u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3464,(R Z7333 u98 98),Z3464,Z3464⟩⟩,⟨⟨Z718,(R Z4638 u120 120),Z718,Z718⟩,⟨(R Z1893 u38 38),(R Z5482 u87 87),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2882 u24 24),Z6408,(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3680,(R (R Z7593 u98 98) u110 110),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3886,(R (R Z7833 u108 108) u110 110),(R u1 Z102 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R (R Z4864 u36 36) u72 72) u112 112),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2191,(R (R Z5728 u96 96) u112 112),Z2191,Z2191⟩,⟨Z3124,Z6647,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z320 15),(R Z4155 u38 38),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1394,(R (R Z5017 u36 36) u112 112),Z1394,Z1394⟩,⟨(R u49 Z2510 49),(R Z5834 u112 112),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),Z6975,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z588,Z4510,Z588,Z588⟩,⟨(R Z1630 u24 24),Z5170,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2687,(R Z6152 u108 108),Z2687,Z2687⟩,⟨Z3521,(R Z7378 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z741 15),Z4704,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1920,(R (R Z5505 u87 87) u112 112),Z1920,Z1920⟩,⟨(R u113 Z2947 113),(R Z6456 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3727,Z7642,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z3998 u72 72),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u26 Z1242 26),(R Z4892 u72 72),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R Z2240 u108 108),(R (R (R Z5758 u36 36) u38 38) u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3166 127),(R Z6700 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4326 u87 87) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,(R Z5047 u112 112),Z1447,Z1447⟩,⟨(R u113 Z2534 113),Z5907,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,Z7095,Z3319,Z3319⟩⟩,⟨⟨Z618,(R (R Z4544 u96 96) u120 120),Z618,Z618⟩,⟨(R Z1786 u36 36),(R (R Z5444 u36 36) u87 87),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2739 113),Z6260,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3591,Z7441,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z759 15),(R Z4738 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1990,(R Z5615 u36 36),Z1990,Z1990⟩,⟨(R u106 Z3003 106),Z6503,(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3762,Z7671,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R Z7708 u110 110),(R u65 Z24 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z4801 u72 72) u87 87),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2050,(R (R Z5668 u36 36) u112 112),Z2050,Z2050⟩,⟨(R u127 Z3061 127),(R (R Z6555 u98 98) u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4072,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 (R u18 Z1299 18) 26),(R Z4960 u87 87),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R Z2344 u110 110),(R (R Z5785 u36 36) u112 112),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3226 u110 110),Z6828,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4428 u96 96),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1497,(R Z5101 u87 87),Z1497,Z1497⟩,⟨(R (R Z2593 u82 82) u98 98),Z6028,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3397,(R Z7153 u108 108),Z3397,Z3397⟩⟩,⟨⟨Z689,(R Z4598 u38 38),Z689,Z689⟩,⟨Z1851,(R (R Z5468 u36 36) u87 87),Z1851,Z1851⟩,⟨Z2806,(R Z6312 u98 98),Z2806,Z2806⟩,⟨Z3642,Z7580,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R Z7756 u98 98),(R u1 Z42 1)⟩,⟨Z1023,(R (R Z4838 u72 72) u96 96),Z1023,Z1023⟩,⟨(R u106 Z2113 106),(R (R Z5712 u36 36) u96 96),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3097,Z6600,Z3097,Z3097⟩⟩,⟨⟨(R u86 Z290 86),Z4114,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1364,(R (R Z5003 u38 38) u96 96),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5810 u38 38),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6877 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4476 u36 36),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1536,(R (R Z5154 u36 36) u120 120),Z1536,Z1536⟩,⟨(R u113 Z2636 113),Z6100,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3489,Z7346,Z3489,Z3489⟩⟩,⟨⟨(R Z722 u110 110),(R Z4680 u112 112),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1899,(R Z5486 u87 87),Z1899,Z1899⟩,⟨Z2912,Z6416,Z2912,Z2912⟩,⟨Z3688,(R Z7625 u108 108),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3923,Z7852,(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z4868 u38 38) u72 72),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2198,(R Z5741 u96 96),Z2198,Z2198⟩,⟨(R u63 Z3136 63),Z6667,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z366,Z4168,Z366,Z366⟩,⟨Z1400,(R Z5023 u38 38),Z1400,Z1400⟩,⟨(R u49 Z2516 49),Z5855,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3267 63),Z6985,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z594,(R (R Z4518 u38 38) u96 96),Z594,Z594⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5187 u112 112) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2694 u120 120),Z6163,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3540,Z7411,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4712 u112 112) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1954,(R Z5587 u96 96),Z1954,Z1954⟩,⟨(R u113 Z2956 113),Z6467,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3735,(R Z7646 u98 98),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4010 u36 36) u72 72),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1273,(R (R Z4901 u72 72) u120 120),Z1273,Z1273⟩,⟨Z2252,(R Z5763 u36 36),Z2252,Z2252⟩,⟨Z3194,Z6735,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4332 u36 36) u87 87),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1464,(R (R Z5051 u112 112) u120 120),Z1464,Z1464⟩,⟨(R u113 Z2538 113),Z5966,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,Z7104,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z630 15),(R Z4552 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1791,(R (R Z5450 u87 87) u112 112),Z1791,Z1791⟩,⟨Z2750,Z6267,Z2750,Z2750⟩,⟨Z3596,(R Z7446 u98 98),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z763 15),(R Z4743 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2004,(R (R Z5622 u38 38) u120 120),Z2004,Z2004⟩,⟨Z3018,(R Z6519 u110 110),Z3018,Z3018⟩,⟨Z3767,(R Z7679 u108 108),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3794,Z7687,(R u1 Z7 1)⟩,⟨(R u15 Z768 15),(R Z4749 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2016,Z5645,Z2016,Z2016⟩,⟨(R u63 Z3030 63),(R Z6535 u98 98),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z189 u72 72),(R Z4030 u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1283 u90 90),Z4915,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2300,(R Z5774 u36 36),Z2300,Z2300⟩,⟨Z3200,(R Z6769 u98 98),Z3200,Z3200⟩⟩,⟨⟨Z459,(R Z4346 u87 87),Z459,Z459⟩,⟨Z1470,(R Z5089 u87 87),Z1470,Z1470⟩,⟨(R u49 Z2544 49),(R Z5991 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,Z7117,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z647 79),(R Z4570 u36 36),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1800,(R (R (R Z5455 u38 38) u87 87) u96 96),Z1800,Z1800⟩,⟨(R (R Z2777 u22 22) u38 38),Z6282,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3616,Z7487,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3831,(R Z7726 u108 108),(R u65 Z29 65)⟩,⟨(R Z969 u87 87),(R (R Z4807 u72 72) u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R (R Z2080 u72 72) u112 112) u120 120),(R Z5675 u38 38),(R (R (R Z2080 u72 72) u112 112) u120 120),(R (R (R Z2080 u72 72) u112 112) u120 120)⟩,⟨Z3079,(R Z6562 u98 98),Z3079,Z3079⟩⟩,⟨⟨Z244,(R Z4084 u36 36),Z244,Z244⟩,⟨(R u26 (R u18 Z1306 18) 26),(R Z4965 u87 87),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2358,(R (R Z5792 u38 38) u112 112),Z2358,Z2358⟩,⟨(R u63 Z3233 63),(R Z6839 u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4448,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1504,(R Z5134 u112 112),Z1504,Z1504⟩,⟨(R u49 Z2608 49),Z6056,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3451,(R Z7297 u98 98),Z3451,Z3451⟩⟩,⟨⟨Z695,(R (R Z4610 u38 38) u120 120),Z695,Z695⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z5473 u38 38) u87 87),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u63 Z2826 63),(R Z6335 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3651,Z7586,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R Z7767 u98 98),(R u65 Z63 65)⟩,⟨(R u86 Z1057 86),(R (R Z4851 u72 72) u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u106 Z2172 106),(R (R Z5717 u38 38) u96 96),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3112,Z6623,Z3112,Z3112⟩⟩,⟨⟨Z300,Z4138,Z300,Z300⟩,⟨Z1381,(R (R Z5009 u96 96) u120 120),Z1381,Z1381⟩,⟨Z2465,(R (R Z5815 u38 38) u120 120),Z2465,Z2465⟩,⟨(R u127 Z3254 127),(R Z6922 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z579,Z4492,Z579,Z579⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5160 u38 38),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6130 u98 98),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3498,(R Z7355 u98 98),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z730 15),Z4692,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1907,(R Z5498 u87 87),Z1907,Z1907⟩,⟨(R u49 Z2929 49),(R Z6432 u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3699,Z7634,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3959 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1142,(R (R Z4874 u38 38) u72 72),Z1142,Z1142⟩,⟨Z2212,(R (R Z5749 u96 96) u112 112),Z2212,Z2212⟩,⟨(R u127 Z3152 127),(R Z6679 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4178 u120 120),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u26 Z1410 26),(R Z5028 u38 38),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2527 113),(R Z5864 u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),(R Z7000 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z608,(R Z4530 u96 96),Z608,Z608⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5192,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2717 49),Z6244,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3566,Z7423,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z750 79),(R Z4722 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1973 u98 98),(R (R Z5605 u96 96) u120 120),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u26 Z2980 26),(R Z6476 u108 108),(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨Z3746,(R Z7651 u98 98),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3810,(R (R Z7692 u98 98) u108 108),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4757 u72 72) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2027,Z5652,Z2027,Z2027⟩,⟨(R u63 Z3037 63),(R Z6543 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4038 u72 72) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 (R u18 Z1290 18) 26),Z4920,(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2312,(R Z5778 u36 36),Z2312,Z2312⟩,⟨Z3208,Z6807,Z3208,Z3208⟩⟩,⟨⟨Z486,(R (R Z4356 u87 87) u112 112),Z486,Z486⟩,⟨Z1480,(R (R Z5093 u38 38) u87 87),Z1480,Z1480⟩,⟨(R u49 (R u18 Z2548 18) 49),Z5999,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3372,(R Z7124 u110 110),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4578 u36 36) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1811,(R (R (R Z5460 u87 87) u96 96) u112 112),Z1811,Z1811⟩,⟨(R u86 Z2788 86),Z6288,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3620,(R Z7573 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R (R Z7743 u98 98) u108 108),(R u65 Z34 65)⟩,⟨(R u84 Z1004 84),(R (R Z4811 u72 72) u87 87),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2099,(R Z5679 u38 38),Z2099,Z2099⟩,⟨Z3088,(R Z6567 u98 98),Z3088,Z3088⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4092,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1343,Z4983,Z1343,Z1343⟩,⟨(R Z2371 u42 42),(R (R Z5803 u38 38) u112 112),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3238 63),(R (R Z6843 u98 98) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4458 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1512 26),(R Z5143 u96 96),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2622 113),(R Z6064 u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3460,(R Z7322 u98 98),Z3460,Z3460⟩⟩,⟨⟨Z708,Z4628,Z708,Z708⟩,⟨Z1885,(R (R (R Z5478 u38 38) u87 87) u120 120),Z1885,Z1885⟩,⟨Z2860,Z6348,Z2860,Z2860⟩,⟨Z3666,(R Z7590 u98 98),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3883,(R Z7811 u108 108),(R u1 Z90 1)⟩,⟨(R Z1075 u87 87),(R (R (R Z4859 u36 36) u38 38) u72 72),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R (R Z5722 u38 38) u96 96) u120 120),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R Z3121 u108 108),Z6632,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4150 u36 36),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1390,(R Z5013 u36 36),Z1390,Z1390⟩,⟨Z2478,(R Z5828 u112 112),Z2478,Z2478⟩,⟨(R u127 Z3258 127),(R Z6966 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z585,(R Z4502 u120 120),Z585,Z585⟩,⟨(R Z1627 u24 24),(R Z5164 u38 38),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2681,Z6136,Z2681,Z2681⟩,⟨Z3506,(R Z7359 u98 98),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z735 15),(R Z4698 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1917,(R Z5502 u87 87),Z1917,Z1917⟩,⟨(R u113 Z2940 113),Z6451,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3719,(R Z7639 u110 110),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z146,(R Z3978 u72 72),Z146,Z146⟩,⟨(R u26 Z1236 26),(R Z4882 u72 72),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2236 u108 108),(R (R Z5755 u36 36) u38 38),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3163 127),(R Z6691 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4188,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1430,(R Z5033 u120 120),Z1430,Z1430⟩,⟨(R u113 Z2531 113),(R (R Z5870 u112 112) u120 120),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z7035,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4538 u96 96) u112 112),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5441 u87 87),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2731 113),(R Z6254 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3578,Z7433,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z754 79),Z4730,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1977,(R Z5611 u36 36),Z1977,Z1977⟩,⟨(R u106 Z2994 106),(R Z6495 u98 98),(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3759,Z7664,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R Z7696 u98 98),(R u65 Z21 65)⟩,⟨Z934,(R (R Z4765 u72 72) u120 120),Z934,Z934⟩,⟨Z2038,(R (R Z5659 u96 96) u112 112),Z2038,Z2038⟩,⟨(R u127 Z3051 127),(R (R Z6550 u98 98) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4062 u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R (R Z4956 u36 36) u87 87),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2339,(R Z5782 u36 36),Z2339,Z2339⟩,⟨Z3221,Z6818,Z3221,Z3221⟩⟩,⟨⟨(R u106 Z498 106),(R Z4366 u87 87),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1494,(R (R Z5098 u87 87) u112 112),Z1494,Z1494⟩,⟨(R u113 Z2568 113),Z6018,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3380,(R Z7134 u98 98),Z3380,Z3380⟩⟩,⟨⟨Z671,(R Z4586 u36 36),Z671,Z671⟩,⟨Z1815,(R (R (R Z5464 u36 36) u38 38) u87 87),Z1815,Z1815⟩,⟨(R u86 Z2798 86),Z6300,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3637,Z7577,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3863,(R Z7752 u98 98),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4829 u38 38) u72 72),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2108 u42 42),(R (R (R Z5708 u36 36) u38 38) u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3094,(R Z6588 u110 110),Z3094,Z3094⟩⟩,⟨⟨(R u86 Z281 86),(R Z4106 u112 112),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1361,(R Z4991 u96 96),Z1361,Z1361⟩,⟨Z2401,(R (R Z5807 u38 38) u112 112),Z2401,Z2401⟩,⟨(R u63 Z3244 63),(R Z6847 u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4468,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1524 u22 22),(R Z5151 u36 36),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2633 113),Z6091,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3465,Z7342,Z3465,Z3465⟩⟩,⟨⟨(R Z719 u110 110),Z4644,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1894 u38 38),(R Z5483 u87 87),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2883 u24 24),(R Z6410 u98 98),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3682,(R Z7594 u98 98),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3895 u72 72),(R (R Z7844 u108 108) u110 110),(R u1 Z104 1)⟩,⟨(R u86 Z1110 86),(R (R (R Z4865 u36 36) u72 72) u120 120),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2192,(R (R Z5729 u96 96) u120 120),Z2192,Z2192⟩,⟨(R u63 Z3125 63),(R Z6659 u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4156 u38 38),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1395 26),(R (R Z5018 u36 36) u120 120),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2511 49),(R Z5835 u120 120),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),(R Z6977 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z590,Z4512,Z590,Z590⟩,⟨(R Z1631 u24 24),(R Z5179 u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u84 Z2688 84),(R Z6155 u110 110),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3524,(R Z7391 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z742 79),Z4706,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1922,(R (R Z5506 u87 87) u120 120),Z1922,Z1922⟩,⟨(R u113 Z2952 113),Z6459,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3729,(R Z7643 u98 98),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4002 u72 72),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u26 Z1245 26),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨Z2241,(R (R Z5759 u36 36) u38 38),Z2241,Z2241⟩,⟨Z3175,Z6703,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4327 u87 87) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,(R Z5048 u120 120),Z1452,Z1452⟩,⟨(R u113 Z2535 113),(R Z5914 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,(R Z7097 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z619 15),(R Z4546 u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1787 u36 36),(R (R Z5445 u38 38) u87 87),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2743 113),Z6262,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3593,Z7442,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4740 u72 72) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1999,(R Z5616 u36 36),Z1999,Z1999⟩,⟨(R u106 Z3005 106),Z6507,(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3763,Z7672,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R Z7714 u110 110),(R u65 Z25 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R (R Z4802 u72 72) u87 87) u96 96),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5669 u36 36) u120 120),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z3062 127),(R (R Z6556 u98 98) u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4076,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R Z4961 u87 87),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R Z2345 u110 110),(R (R Z5786 u36 36) u120 120),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3227 u110 110),(R Z6829 u98 98),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z512,(R Z4430 u36 36),Z512,Z512⟩,⟨Z1499,(R Z5118 u38 38),Z1499,Z1499⟩,⟨Z2594,Z6038,Z2594,Z2594⟩,⟨Z3399,(R Z7154 u110 110),Z3399,Z3399⟩⟩,⟨⟨Z690,(R Z4602 u38 38),Z690,Z690⟩,⟨Z1854,(R (R (R Z5469 u36 36) u87 87) u112 112),Z1854,Z1854⟩,⟨(R u63 Z2808 63),Z6320,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3644,Z7581,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3873,(R (R (R Z7759 u98 98) u108 108) u110 110),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1037,(R (R Z4839 u36 36) u72 72),Z1037,Z1037⟩,⟨(R u106 Z2115 106),(R (R (R Z5713 u36 36) u96 96) u112 112),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3099,Z6603,Z3099,Z3099⟩⟩,⟨⟨Z291,Z4116,Z291,Z291⟩,⟨Z1366,(R Z5004 u96 96),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z5811 u38 38) u112 112) u120 120),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),Z6882,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4478 u38 38),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u86 Z1546 86),(R Z5155 u36 36),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2645,Z6106,Z2645,Z2645⟩,⟨Z3491,Z7351,Z3491,Z3491⟩⟩,⟨⟨(R Z723 u110 110),(R Z4682 u120 120),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1900,(R Z5487 u87 87),Z1900,Z1900⟩,⟨(R u49 Z2920 49),Z6420,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3690,(R Z7626 u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3931 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4870 u38 38) u72 72),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2199,(R Z5742 u96 96),Z2199,Z2199⟩,⟨(R u63 Z3137 63),Z6668,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4170,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1401,(R Z5024 u38 38),Z1401,Z1401⟩,⟨(R u49 Z2518 49),(R (R Z5857 u112 112) u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3268 63),(R Z6988 u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z599,(R (R Z4519 u38 38) u96 96),Z599,Z599⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5188 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,Z6164,Z2700,Z2700⟩,⟨Z3542,Z7412,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z746 79),(R Z4714 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1960,(R (R Z5598 u36 36) u96 96),Z1960,Z1960⟩,⟨(R u113 Z2958 113),Z6472,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3739,(R (R Z7647 u98 98) u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4012 u36 36) u72 72),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1274,(R (R Z4902 u72 72) u120 120),Z1274,Z1274⟩,⟨Z2261,(R (R Z5764 u36 36) u112 112),Z2261,Z2261⟩,⟨Z3196,Z6737,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4334 u38 38) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1465,(R Z5052 u112 112),Z1465,Z1465⟩,⟨(R u113 Z2540 113),Z5968,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3326,Z7106,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z632 15),(R Z4558 u36 36),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1796,(R (R Z5451 u87 87) u120 120),Z1796,Z1796⟩,⟨Z2753,Z6268,Z2753,Z2753⟩,⟨Z3602,(R Z7447 u98 98),Z3602,Z3602⟩⟩,⟨⟨(R u15 Z764 15),(R Z4745 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2006,(R Z5623 u38 38),Z2006,Z2006⟩,⟨(R u63 Z3019 63),Z6523,(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3769,(R Z7680 u108 108),Z3769,Z3769⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31128 ok31128)
