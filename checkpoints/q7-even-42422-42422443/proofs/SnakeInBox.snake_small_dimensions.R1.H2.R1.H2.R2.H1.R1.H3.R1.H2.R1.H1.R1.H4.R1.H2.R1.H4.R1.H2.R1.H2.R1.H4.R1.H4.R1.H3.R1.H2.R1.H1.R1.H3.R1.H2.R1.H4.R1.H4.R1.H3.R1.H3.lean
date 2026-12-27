import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s23897 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135014320695902262) (lf 57349) (lf 57349)) (node (lf 10847144907794593103878) (lf 7895990184446622285868) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16711868629) (lf 7305712375291212873748) (lf 16711868629) (lf 16711868629)) (lf 14020102025499227553884)) (node (node (lf 13624369291) (lf 8855139796094808195088) (lf 13624369291) (lf 13624369291)) (node (lf 1369155862660481040) (lf 927837187193028654) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1990885) (lf 8707773023381373927466) (lf 1990885) (lf 1990885)) (lf 3375385)) (node (node (lf 14161436819) (lf 702645111196188696) (lf 14161436819) (lf 14161436819)) (node (lf 1417373) (lf 9150666041026793046100) (lf 1417373) (lf 1417373)) (node (lf 1941613) (lf 8707854102468317904964) (lf 1941613) (lf 1941613)) (lf 3424599)) (node (node (lf 14698111123) (lf 6862963500321660567580) (lf 14698111123) (lf 14698111123)) (node (lf 1695823) (lf 8707854069482969071624) (lf 1695823) (lf 1695823)) (lf 136905641320661) (lf 1116999919636250640))) (node (node (node (lf 1409359877) (lf 963883583041880142) (lf 1409359877) (lf 1409359877)) (node (lf 32438747504683) (lf 837764095133827116) (lf 32438747504683) (lf 32438747504683)) (node (lf 138003407855819) (lf 8707745989688981749780) (lf 138003407855819) (lf 138003407855819)) (lf 1056887)) (node (node (lf 6346382602072256233604) (lf 6862972500923845558288) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 169328549183508) (lf 9298276001523035996206) (lf 169328549183508) (lf 169328549183508)) (node (lf 15638241477) (lf 990899676335603760) (lf 15638241477) (lf 15638241477)) (lf 3211559)) (node (node (lf 117108525670533) (lf 6715398552731947221016) (lf 117108525670533) (lf 117108525670533)) (node (lf 1630403) (lf 1098976173398679602) (lf 1630403) (lf 1630403)) (node (lf 7584211023) (lf 9003002015344788996178) (lf 7584211023) (lf 7584211023)) (lf 3309923)) (node (node (lf 14832345243) (lf 783712103512260636) (lf 14832345243) (lf 14832345243)) (node (lf 16107815056) (lf 801717702841729036) (lf 16107815056) (lf 16107815056)) (lf 16712130803) (lf 774704900767768604))) (node (node (node (lf 9597689991) (lf 119859854442586) (lf 9597689991) (lf 9597689991)) (node (lf 1417387) (lf 8855401020266358947884) (lf 1417387) (lf 1417387)) (node (lf 53332555767837) (lf 7231952430489609371686) (lf 53332555767837) (lf 53332555767837)) (lf 1153058960071049438)) (node (node (lf 11745222795) (lf 837748701971038224) (lf 11745222795) (lf 11745222795)) (node (lf 1107986675685277846) (lf 1116992771199860790) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16577781959) (lf 7748515314347014651954) (lf 16577781959) (lf 16577781959)) (lf 3326257)) (node (node (lf 12282159239) (lf 837753098406936600) (lf 12282159239) (lf 12282159239)) (node (lf 98531217821735768159698950) (lf 7453151213295266594824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 70926084153393) (lf 3424633)) (node (node (lf 188431) (lf 8855274910680699322396) (lf 188431) (lf 188431)) (node (lf 1744981) (lf 9002839847275296391180) (lf 1744981) (lf 1744981)) (lf 13872528070710259417144) (lf 878297596391964716))) (node (node (node (lf 9731907717) (lf 7600743184681767469072) (lf 9731907717) (lf 9731907717)) (node (lf 91277957943850287122137102) (lf 819750796135940142) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 138553297895580) (lf 8560090984400371990570) (lf 138553297895580) (lf 138553297895580)) (lf 3195139)) (node (node (lf 10805715085) (lf 8855419019271705673744) (lf 10805715085) (lf 10805715085)) (node (lf 11584834533905444192282) (lf 113256140750920) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16712081641) (lf 8707755016679445807160) (lf 16712081641) (lf 16712081641)) (lf 3178821)) (node (node (lf 12416393367) (lf 8855392002071987912728) (lf 12416393367) (lf 12416393367)) (node (lf 1053962173398212802) (lf 1044909887320358920) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16443662515) (lf 3539327)) (node (node (lf 6509830169) (lf 8855401011470265925660) (lf 6509830169) (lf 6509830169)) (node (lf 16443482325) (lf 9003001976861882023948) (lf 16443482325) (lf 16443482325)) (lf 8389615675) (lf 954858784151855150)))) (node (node (node (node (lf 1138821) (lf 963877535123947578) (lf 1138821) (lf 1138821)) (node (lf 15503581351) (lf 9297942734051098345516) (lf 15503581351) (lf 15503581351)) (node (lf 136353804877976) (lf 7231952420594004721684) (lf 136353804877976) (lf 136353804877976)) (lf 139105067180253)) (node (node (lf 15944059559941) (lf 6715389541134645952528) (lf 15944059559941) (lf 15944059559941)) (node (lf 7718002739) (lf 9150539919346505515054) (lf 7718002739) (lf 7718002739)) (node (lf 1892547) (lf 9003056036550084984874) (lf 1892547) (lf 1892547)) (lf 3490073)) (node (node (lf 1946329107) (lf 6420241640352802766872) (lf 1946329107) (lf 1946329107)) (node (lf 516155) (lf 9150666042126304673878) (lf 516155) (lf 516155)) (node (lf 8389500973) (lf 9003074065242245660740) (lf 8389500973) (lf 8389500973)) (lf 3391835)) (node (node (lf 8043618171440365453450) (lf 7895981168451274506268) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13893198023) (lf 9003074032256896827400) (lf 13893198023) (lf 13893198023)) (lf 136905641205973) (lf 878297595049787416))) (node (node (node (lf 9463472261) (lf 1117005970372755534) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532266470469812234) (lf 94564443029548) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 9224371956933029609626) (lf 8560199058696801173524) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1007711)) (node (node (lf 774704907278172292) (lf 9150368766067990708240) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1499191) (lf 100062001168438) (lf 1499191) (lf 1499191)) (node (lf 1941733) (lf 1044943972181000240) (lf 1941733) (lf 1941733)) (lf 3195179)) (node (node (lf 954848893111279748) (lf 7822203197156533583896) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 5704851525) (lf 630578717843881992) (lf 5704851525) (lf 5704851525)) (node (lf 16175194343) (lf 9003074085033454960744) (lf 16175194343) (lf 16175194343)) (lf 3309929)) (node (node (lf 10537312397) (lf 6863008536317934354460) (lf 10537312397) (lf 10537312397)) (node (lf 63227757764691) (lf 990868890009862156) (lf 63227757764691) (lf 63227757764691)) (lf 16577880279) (lf 878301993364799516))) (node (node (node (lf 13355835527) (lf 131954482479200) (lf 13355835527) (lf 13355835527)) (node (lf 15906218155) (lf 8855419034664868462636) (lf 15906218155) (lf 15906218155)) (node (lf 8389369941) (lf 8707854085975643488294) (lf 8389369941) (lf 8389369941)) (lf 8658067553)) (node (node (lf 1187857) (lf 79171280240656) (lf 1187857) (lf 1187857)) (node (lf 8120639543) (lf 102261024423994) (lf 8120639543) (lf 8120639543)) (node (lf 1908841) (lf 8707854092572713254962) (lf 1908841) (lf 1908841)) (lf 3506485)) (node (node (lf 1253401) (lf 8855274908481676066840) (lf 1253401) (lf 1253401)) (node (lf 1035941177349128326) (lf 7231871349203642138632) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 132507192107241) (lf 3219847)) (node (node (lf 1319063) (lf 1080949679992668188) (lf 1319063) (lf 1319063)) (node (lf 64327135158341) (lf 8560172032700990390284) (lf 64327135158341) (lf 64327135158341)) (lf 16712130793) (lf 927848737165393964))) (node (node (node (lf 1138699) (lf 8855121781696298680336) (lf 1138699) (lf 1138699)) (node (lf 131403384971407) (lf 837765193034842158) (lf 131403384971407) (lf 131403384971407)) (node (lf 778319) (lf 7305739408983605051434) (lf 778319) (lf 778319)) (lf 3285391)) (node (node (lf 1812111379) (lf 1134986279256850448) (lf 1812111379) (lf 1812111379)) (node (lf 12550824107) (lf 131948912312392) (lf 12550824107) (lf 12550824107)) (node (lf 7315742763) (lf 9003002001051137835064) (lf 7315742763) (lf 7315742763)) (lf 3293511)) (node (node (lf 6789122479188201341064) (lf 981868288093667352) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 6241738821) (lf 8560090965708674318344) (lf 6241738821) (lf 6241738821)) (lf 16846315699) (lf 878287698908119056)) (node (node (lf 1319069) (lf 9150566931048665137180) (lf 1319069) (lf 1319069)) (node (lf 16443416725) (lf 6789149498030877360148) (lf 16443416725) (lf 16443416725)) (lf 16980599003) (lf 1080971124630487086)))) (node (node (node (node (lf 1204359) (lf 1116999922454822970) (lf 1204359) (lf 1204359)) (node (lf 1368201) (lf 7896026213243641315372) (lf 1368201) (lf 1368201)) (node (lf 51133398278219) (lf 8117396136133673811988) (lf 51133398278219) (lf 51133398278219)) (lf 17249050861)) (node (node (lf 1946263557) (lf 7822194185559232315408) (lf 1946263557) (lf 1946263557)) (node (lf 133053390700723) (lf 981880382721572910) (lf 133053390700723) (lf 133053390700723)) (node (lf 1089999768121016514) (lf 1062947375842476080) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3440925)) (node (node (lf 5704458261) (lf 7600833261072361553944) (lf 5704458261) (lf 5704458261)) (node (lf 2105529) (lf 9150666044325327929434) (lf 2105529) (lf 2105529)) (node (lf 139104396091565) (lf 9003056051943247773766) (lf 139104396091565) (lf 139104396091565)) (lf 3375457)) (node (node (lf 85837127537679366701088780) (lf 9150359765465805717532) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13893165199) (lf 7453151215494289850380) (lf 13893165199) (lf 13893165199)) (lf 1135043461982863572) (lf 963877532842246168))) (node (node (node (lf 10000375941) (lf 1080980471888609364) (lf 10000375941) (lf 10000375941)) (node (lf 1053944578930204810) (lf 927836087681400876) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 6510321755) (lf 9002956945263654748180) (lf 6510321755) (lf 6510321755)) (lf 2105595)) (node (node (lf 5301739535) (lf 8043600150440423374864) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 9150512902146787754038) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892455) (lf 1098989367538040880) (lf 1892455) (lf 1892455)) (lf 3440941)) (node (node (lf 3691175955) (lf 9150368770466037219352) (lf 3691175955) (lf 3691175955)) (node (lf 125358554259650) (lf 8559919828922833928200) (lf 125358554259650) (lf 125358554259650)) (lf 16040943791) (lf 3441009)) (node (node (lf 8117288054694580748428) (lf 7896026204447548293148) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 133605092925651) (lf 8560090967907697573900) (lf 133605092925651) (lf 133605092925651)) (lf 16577650871) (lf 963877533110681628))) (node (node (node (lf 1122313) (lf 1135039060579942512) (lf 1122313) (lf 1122313)) (node (lf 15906218125) (lf 1116987273641721900) (lf 15906218125) (lf 15906218125)) (node (lf 139103053766869) (lf 9003074048749571244070) (lf 139103053766869) (lf 139103053766869)) (lf 17249050873)) (node (node (lf 26940249612297) (lf 927820694518611984) (lf 26940249612297) (lf 26940249612297)) (node (lf 12416639129) (lf 8855392020763685584954) (lf 12416639129) (lf 12416639129)) (node (lf 66528037642313) (lf 7305793459875714990136) (lf 66528037642313) (lf 66528037642313)) (lf 3506487)) (node (node (lf 84626873552489231146975240) (lf 981868287690866712) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 40136939708425) (lf 6789167505832317108232) (lf 40136939708425) (lf 40136939708425)) (lf 17248952557) (lf 3441021)) (node (node (lf 1269903) (lf 927827291588378652) (lf 1269903) (lf 1269903)) (node (lf 51132995510293) (lf 8560181039900245147660) (lf 51132995510293) (lf 51132995510293)) (lf 16712114361) (lf 107213927219244))) (node (node (node (lf 5033517067) (lf 6420169578360718196752) (lf 5033517067) (lf 5033517067)) (node (lf 130853629116558) (lf 9297996778346138517550) (lf 130853629116558) (lf 130853629116558)) (node (lf 1585337444088922204) (lf 7305793452179133595690) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3293449)) (node (node (lf 10134659219) (lf 6346382606463792283672) (lf 10134659219) (lf 10134659219)) (node (lf 16845856939) (lf 1135039055815114824) (lf 16845856939) (lf 16845856939)) (node (lf 16846266603) (lf 8707755023276515573828) (lf 16846266603) (lf 16846266603)) (lf 3408207)) (node (node (lf 6107144219) (lf 1080947480969609240) (lf 6107144219) (lf 6107144219)) (node (lf 6241738765) (lf 8707691939896383438856) (lf 6241738765) (lf 6241738765)) (lf 8121131123) (lf 878301992559493136)) (node (node (lf 319523) (lf 1134992876326617116) (lf 319523) (lf 319523)) (node (lf 12618104422856248573974) (lf 9002776801278559600660) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16846250203) (lf 107214598111286)))) (node (node (node (node (lf 1597587) (lf 131954482479176) (lf 1597587) (lf 1597587)) (node (lf 1515657) (lf 9150404810258172526636) (lf 1515657) (lf 1515657)) (node (lf 104576584825608357357895706) (lf 7453367392674450538516) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16980549853)) (node (node (lf 95117487743115) (lf 8855211853688846254096) (lf 95117487743115) (lf 95117487743115)) (node (lf 3825623061) (lf 1116988373153349678) (lf 3825623061) (lf 3825623061)) (node (lf 7047258181) (lf 1062950674377408560) (lf 7047258181) (lf 7047258181)) (lf 3440927)) (node (node (lf 117108525670547) (lf 774702705234247704) (lf 117108525670547) (lf 117108525670547)) (node (lf 565315) (lf 1135043453861691488) (lf 565315) (lf 565315)) (node (lf 1135039063399415980) (lf 8707854105766852788298) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3490145)) (node (node (lf 10478164982626875768844) (lf 783712101901647900) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1966286) (lf 8560036924712169029644) (lf 1966286) (lf 1966286)) (lf 2023543) (lf 1116999920173121560))) (node (node (node (lf 1613957) (lf 117660831187030) (lf 1613957) (lf 1613957)) (node (lf 59926672416811) (lf 8855392013067104190508) (lf 59926672416811) (lf 59926672416811)) (node (lf 8389369947) (lf 9003074038853966594068) (lf 8389369947) (lf 8389369947)) (lf 2056439)) (node (node (lf 9731956875) (lf 9297978747454954586128) (lf 9731956875) (lf 9731956875)) (node (lf 100617327796375) (lf 981884780768084022) (lf 100617327796375) (lf 100617327796375)) (node (lf 16040927463) (lf 1062977062656868400) (lf 16040927463) (lf 16040927463)) (lf 3178801)) (node (node (lf 12282175639) (lf 819738701508034584) (lf 12282175639) (lf 12282175639)) (node (lf 1630279) (lf 6567707497755597504520) (lf 1630279) (lf 1630279)) (lf 8855513644349823500462) (lf 3539313)) (node (node (lf 778273) (lf 9150404801462079504412) (lf 778273) (lf 778273)) (node (lf 133605092909203) (lf 7453313345080875483148) (lf 133605092909203) (lf 133605092909203)) (lf 66528306077753) (lf 107212853477404))) (node (node (node (lf 9740205138888510980100) (lf 6420151563962208682000) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 61026184060971) (lf 9298276000423524368428) (lf 61026184060971) (lf 61026184060971)) (node (lf 138553297944788) (lf 7231925411090868355114) (lf 138553297944788) (lf 138553297944788)) (lf 2105593)) (node (node (lf 9731956877) (lf 9298113855443775946768) (lf 9731956877) (lf 9731956877)) (node (lf 1515673) (lf 1116994970223116346) (lf 1515673) (lf 1515673)) (node (lf 16175145191) (lf 8560172056890246201400) (lf 16175145191) (lf 16175145191)) (lf 3440955)) (node (node (lf 10330428900450345598984) (lf 1134990677303164952) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 6107553867) (lf 8707628889501600137224) (lf 6107553867) (lf 6107553867)) (lf 7718199347) (lf 3383707)) (node (node (lf 2214830105) (lf 8855392004271011168284) (lf 2214830105) (lf 2214830105)) (node (lf 14832804051) (lf 9002920912068589207564) (lf 14832804051) (lf 14832804051)) (lf 2056315) (lf 878301994572759086))) (node (node (node (lf 13624254603) (lf 7600761199080276983824) (lf 13624254603) (lf 13624254603)) (node (lf 62125695672337) (lf 1080959575597318190) (lf 62125695672337) (lf 62125695672337)) (node (lf 1585337444088922144) (lf 8707746001783609655338) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3408145)) (node (node (lf 12013723795) (lf 702645109585575960) (lf 12013723795) (lf 12013723795)) (node (lf 2072763) (lf 1117005965339394126) (lf 2072763) (lf 2072763)) (node (lf 16040943787) (lf 9002920942854914785348) (lf 16040943787) (lf 16040943787)) (lf 3277139)) (node (node (lf 10537361555) (lf 9298239960631389061144) (lf 10537361555) (lf 10537361555)) (node (lf 7315431437) (lf 9002893888271801679880) (lf 7315431437) (lf 7315431437)) (lf 8121131093) (lf 107212048171024)) (node (node (lf 1876101) (lf 6715398563727063498796) (lf 1876101) (lf 1876101)) (node (lf 14430036119) (lf 990873288056373268) (lf 14430036119) (lf 14430036119)) (lf 2072701) (lf 981891933365026870))))) (node (node (node (node (node (lf 90119) (lf 107214866546746) (lf 90119) (lf 90119)) (node (lf 10847144912192639614982) (lf 783720899605282860) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14430150809) (lf 7453286327881157722132) (lf 14430150809) (lf 14430150809)) (lf 14020088513050675347548)) (node (node (lf 13624500363) (lf 9150287701274697891856) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 9150512897748741242926) (lf 1466419) (lf 1466419)) (node (lf 1876163) (lf 8707854088174666743850) (lf 1876163) (lf 1876163)) (lf 3408153)) (node (node (lf 7748434236364146507923) (lf 8855139800492854706200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2072749) (lf 9298239993616737894484) (lf 2072749) (lf 2072749)) (node (lf 8389533805) (lf 9003002007648207601732) (lf 8389533805) (lf 8389533805)) (lf 3473751)) (node (node (lf 12550627467) (lf 774704902646890524) (lf 12550627467) (lf 12550627467)) (node (lf 43435743043599) (lf 9003001974662858768392) (lf 43435743043599) (lf 43435743043599)) (lf 139104664576213) (lf 1135014318145765392))) (node (node (node (lf 4630585349) (lf 981897981551394894) (lf 4630585349) (lf 4630585349)) (node (lf 32438747488267) (lf 8855274919476792344620) (lf 32438747488267) (lf 32438747488267)) (node (lf 9224371956933029675210) (lf 9002893894868871446548) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056879)) (node (node (lf 702640716170477700) (lf 783705504831881232) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 169332575764530) (lf 837769591081353270) (lf 169332575764530) (lf 169332575764530)) (node (lf 1908965) (lf 1044942872669356080) (lf 1908965) (lf 1908965)) (lf 3227943)) (node (node (lf 702645114753925252) (lf 6862972505321892069400) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1663171) (lf 1099005860212703327) (lf 1663171) (lf 1663171)) (node (lf 7584210991) (lf 8707908158857985982556) (lf 7584210991) (lf 7584210991)) (lf 3342691)) (node (node (lf 10805813389) (lf 8855220867485170778140) (lf 10805813389) (lf 10805813389)) (node (lf 1966224) (lf 828739301008605196) (lf 1966224) (lf 1966224)) (lf 16712130791) (lf 774704902311346204))) (node (node (node (lf 10134560903) (lf 1080983770423492698) (lf 10134560903) (lf 10134560903)) (node (lf 11611234445) (lf 9150548925446248644652) (lf 11611234445) (lf 11611234445)) (node (lf 8389402717) (lf 8117450189224807006246) (lf 8389402717) (lf 8389402717)) (lf 2105473)) (node (node (lf 11745222791) (lf 8855274904083629555728) (lf 11745222791) (lf 11745222791)) (node (lf 1107986675685179542) (lf 1135007169977778230) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16577781927) (lf 8117450195821876772914) (lf 16577781927) (lf 16577781927)) (lf 3375413)) (node (node (lf 14429642887) (lf 7600896311467144855576) (lf 14429642887) (lf 14429642887)) (node (lf 127008023109831) (lf 7748299118475156291592) (lf 127008023109831) (lf 127008023109831)) (lf 13577380161132323242088) (lf 3449251)) (node (node (lf 778263) (lf 9150422815860589019164) (lf 778263) (lf 778263)) (node (lf 51132995625029) (lf 7305793435686459179020) (lf 51132995625029) (lf 51132995625029)) (lf 13872528070710125199416) (lf 878301994438541356))) (node (node (node (lf 10268778629) (lf 7822104113566684741648) (lf 10268778629) (lf 10268778629)) (node (lf 91277957943849737030778894) (lf 8855256906177794457646) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 794719) (lf 8707664936990316838954) (lf 794719) (lf 794719)) (lf 3219847)) (node (node (lf 10805715081) (lf 9298140877041540218896) (lf 10805715081) (lf 10805715081)) (node (lf 11585104751532957909034) (lf 1117005965339246664) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1117024664621465828) (lf 8707773031077955321912) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3195205)) (node (node (lf 12416393365) (lf 9150539907251877609496) (lf 12416393365) (lf 12416393365)) (node (lf 981897982089117834) (lf 1062924286098276360) (lf 981897982089117834) (lf 981897982089117834)) (lf 16577880275) (lf 107214597963811)) (node (node (lf 6509830161) (lf 9150548916650155622428) (lf 6509830161) (lf 6509830161)) (node (lf 14832803989) (lf 8707908114877520871436) (lf 14832803989) (lf 14832803989)) (lf 8255135803) (lf 963877534318641198)))) (node (node (node (node (lf 1204357) (lf 981891933633462330) (lf 1204357) (lf 1204357)) (node (lf 12282290311) (lf 6863008545114027376684) (lf 12282290311) (lf 12282290311)) (node (lf 16644751512) (lf 7305739396888977145876) (lf 16644751512) (lf 16644751512)) (lf 16980599021)) (node (node (lf 24740957921293) (lf 6862963493724590800912) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816619585683) (lf 9298113871936450363438) (lf 102816619585683) (lf 102816619585683)) (node (lf 1990891) (lf 9003074050948594499626) (lf 1990891) (lf 1990891)) (lf 3244315)) (node (node (lf 1946361877) (lf 6715389545532692463640) (lf 1946361877) (lf 1946361877)) (node (lf 516151) (lf 1080983764853325914) (lf 516151) (lf 516151)) (node (lf 110016824881924623630630956) (lf 8707854103567829532742) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3473755)) (node (node (lf 1286173) (lf 8043555121041219354652) (lf 1286173) (lf 1286173)) (node (lf 16040714443) (lf 666609713886167052) (lf 16040714443) (lf 16040714443)) (lf 139104664461525) (lf 878301993096364056))) (node (node (node (lf 10000343173) (lf 1135020368882270286) (lf 10000343173) (lf 10000343173)) (node (lf 837765199746654346) (lf 1080958476085690412) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 9224371956382669815962) (lf 8707773011286746021908) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 974959)) (node (node (lf 774704907479523460) (lf 9297942718657935556624) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 31339772796967) (lf 1080963973643829302) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443547845) (lf 990902974870536240) (lf 16443547845) (lf 16443547845)) (lf 3309867)) (node (node (lf 1237015) (lf 8043564126041450856472) (lf 1237015) (lf 1237015)) (node (lf 6778691653) (lf 6789032397843495747592) (lf 6778691653) (lf 6778691653)) (lf 16175194319) (lf 3342697)) (node (node (lf 121506572181645) (lf 819740898920677404) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834460741651) (lf 1044912086343614476) (lf 47834460741651) (lf 47834460741651)) (lf 16577880247) (lf 878304192388087836))) (node (node (node (lf 11208417415) (lf 136352529055840) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125901) (lf 9150566939844758159404) (lf 130303739125901) (lf 130303739125901)) (node (lf 6241820701) (lf 9003001991155533185062) (lf 6241820701) (lf 6241820701)) (lf 8658034801)) (node (node (lf 26939175854093) (lf 1080943082922901520) (lf 26939175854093) (lf 26939175854093)) (node (lf 66524279136281) (lf 1080966172667084858) (lf 66524279136281) (lf 66524279136281)) (node (lf 66528037642343) (lf 9003001997752602951730) (lf 66528037642343) (lf 66528037642343)) (lf 3359031)) (node (node (lf 13745439023113) (lf 9150422813661565763608) (lf 13745439023113) (lf 13745439023113)) (node (lf 1035945575395639430) (lf 8707610875103090622472) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16175194349) (lf 3375485)) (node (node (lf 1319055) (lf 1116978477548503068) (lf 1319055) (lf 1319055)) (node (lf 46734814781461) (lf 8707745985290935238668) (lf 46734814781461) (lf 46734814781461)) (lf 16712130745) (lf 954870334929666092))) (node (node (node (lf 2885787659) (lf 9150269686876188377104) (lf 2885787659) (lf 2885787659)) (node (lf 96218677297294) (lf 837765194645454894) (lf 96218677297294) (lf 96218677297294)) (node (lf 1827035) (lf 8560118005998136262698) (lf 1827035) (lf 1827035)) (lf 3293443)) (node (node (lf 3422724115) (lf 9150666003643397701648) (lf 3422724115) (lf 3422724115)) (node (lf 12550824091) (lf 136347495694408) (lf 12550824091) (lf 12550824091)) (node (lf 8255266891) (lf 8707908139066776682552) (lf 8255266891) (lf 8255266891)) (lf 3342663)) (node (node (lf 1269787) (lf 8855419023669752184856) (lf 1269787) (lf 1269787)) (node (lf 7315480645) (lf 8707664918298619166728) (lf 7315480645) (lf 7315480645)) (lf 16309182643) (lf 774698303698001936)) (node (node (lf 10805780625) (lf 9298140883638609985564) (lf 10805780625) (lf 10805780625)) (node (lf 9003002017000365523092) (lf 9002758786880050085908) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980598971) (lf 1116999921649516590)))) (node (node (node (node (lf 1597575) (lf 1135014320964337722) (lf 1597575) (lf 1597575)) (node (lf 1908903) (lf 8043600165833586163756) (lf 1908903) (lf 1908903)) (node (lf 67626072694859) (lf 8560117993903508357140) (lf 67626072694859) (lf 67626072694859)) (lf 17249050845)) (node (node (lf 3020136461) (lf 7895981161854204739600) (lf 3020136461) (lf 3020136461)) (node (lf 133053122240658) (lf 9150566940944269787182) (lf 133053122240658) (lf 133053122240658)) (node (lf 1876069) (lf 882806686598234160) (lf 1876069) (lf 1876069)) (lf 3490077)) (node (node (lf 5704491029) (lf 7822194189957278826520) (lf 5704491029) (lf 5704491029)) (node (lf 2105505) (lf 9298276025712291807322) (lf 2105505) (lf 2105505)) (node (lf 1135039063399416036) (lf 8117513259410799607882) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3408225)) (node (node (lf 10478164982626875818004) (lf 9297933718055750565916) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16040714383) (lf 8559955859918876213260) (lf 16040714383) (lf 16040714383)) (lf 1117027414004498644) (lf 981891931351760920))) (node (node (node (lf 1155205) (lf 1117009268907638868) (lf 1155205) (lf 1155205)) (node (lf 1053944579064422538) (lf 9150512896649229615148) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 68725987057755) (lf 9003001981259928535060) (lf 68725987057755) (lf 68725987057755)) (lf 2105591)) (node (node (lf 5301723147) (lf 819734303461523472) (lf 5301723147) (lf 5301723147)) (node (lf 93696104730989123407757334) (lf 9298086854736732602422) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7047274567) (lf 1098993765584617520) (lf 7047274567) (lf 7047274567)) (lf 3359023)) (node (node (lf 5838921751) (lf 9297942723055982067736) (lf 5838921751) (lf 5838921751)) (node (lf 116561454579844) (lf 6124985639985762959368) (lf 116561454579844) (lf 116561454579844)) (lf 16040911055) (lf 3457393)) (node (node (lf 270363) (lf 8043600157037493141532) (lf 270363) (lf 270363)) (node (lf 118211795902611) (lf 8707664920497642422284) (lf 118211795902611) (lf 118211795902611)) (lf 9150697582724241866934) (lf 981891931620196380))) (node (node (node (lf 13745036271623) (lf 1135043458626453624) (lf 13745036271623) (lf 13745036271623)) (node (lf 15906218125) (lf 1135001672419639340) (lf 15906218125) (lf 15906218125)) (node (lf 121510733455517) (lf 828755793683021866) (lf 121510733455517) (lf 121510733455517)) (lf 17249050865)) (node (node (lf 10035172900632860393480) (lf 9150512881256066826256) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16711622839) (lf 963872581281824826) (lf 16711622839) (lf 16711622839)) (node (lf 13282160193960349040712) (lf 7453367412465659838520) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3522871)) (node (node (lf 10330320810210796666888) (lf 83569326751768) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 57729259986953) (lf 7231889363602151653384) (lf 57729259986953) (lf 57729259986953)) (lf 17248952553) (lf 3506557)) (node (node (lf 1237135) (lf 9150512887853136592924) (lf 1237135) (lf 1237135)) (node (lf 64327672045589) (lf 7748542315054057996300) (lf 64327672045589) (lf 64327672045589)) (lf 17249018089) (lf 1080971124496269356))) (node (node (node (lf 9597722763) (lf 6715317483540607893520) (lf 9597722763) (lf 9597722763)) (node (lf 26941189365777) (lf 927837185985019950) (lf 26941189365777) (lf 26941189365777)) (node (lf 1585320401457348640) (lf 7453367404769078444074) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3326217)) (node (node (lf 10403094675) (lf 6420169582758764707864) (lf 10403094675) (lf 10403094675)) (node (lf 1126002723126591642) (lf 1135043453861691464) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15906726091) (lf 9002902928456405270596) (lf 15906726091) (lf 15906726091)) (lf 3440975)) (node (node (lf 3959644179) (lf 1116976278525444120) (lf 3959644179) (lf 3959644179)) (node (lf 7315480589) (lf 8117450172732132589576) (lf 7315480589) (lf 7315480589)) (lf 68727597867093) (lf 878304191582781456)) (node (node (lf 352291) (lf 9150666010240467468316) (lf 352291) (lf 352291)) (node (lf 16577650899) (lf 828743699055116308) (lf 16577650899) (lf 16577650899)) (lf 16846250171) (lf 927848737836482614)))) (node (node (node (node (lf 873778601320824964) (lf 136352529055816) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1908921) (lf 9297978762848117375020) (lf 1908921) (lf 1908921)) (node (lf 104576584825607806998102042) (lf 7748515297854340235284) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 16980484317)) (node (node (lf 86321394720901) (lf 9150359758868735950864) (lf 86321394720901) (lf 86321394720901)) (node (lf 7852204083) (lf 1135002771931267118) (lf 7852204083) (lf 7852204083)) (node (lf 7315693637) (lf 891820483057057840) (lf 7315693637) (lf 7315693637)) (lf 3490079)) (node (node (lf 86321931657349) (lf 8855211858086892765208) (lf 86321931657349) (lf 86321931657349)) (node (lf 581699) (lf 9298276037806919712880) (lf 581699) (lf 581699)) (node (lf 1135037413930598572) (lf 9003002010946742485066) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3514795)) (node (node (lf 86322065875085) (lf 7600842270470639566876) (lf 86322065875085) (lf 86322065875085)) (node (lf 1687696) (lf 6789167508031340363788) (lf 1687696) (lf 1687696)) (lf 8121147479) (lf 1134990677302861848))) (node (node (node (lf 2617319431) (lf 1080981571400237142) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964941) (lf 9150539918246993887276) (lf 59926403964941) (lf 59926403964941)) (node (lf 68725718605853) (lf 882796790993518630) (lf 68725718605853) (lf 68725718605853)) (lf 2056431)) (node (node (lf 9731956871) (lf 837748700360425488) (lf 9731956871) (lf 9731956871)) (node (lf 135801968418983) (lf 9150566945342316298294) (lf 135801968418983) (lf 135801968418983)) (node (lf 16577798375) (lf 1099008059235991600) (lf 16577798375) (lf 16577798375)) (lf 3211569)) (node (node (lf 14429659287) (lf 8855256894083166552088) (lf 14429659287) (lf 14429659287)) (node (lf 47834058006599) (lf 6789068426640514777096) (lf 47834058006599) (lf 47834058006599)) (lf 1974385) (lf 3252619)) (node (node (lf 221207) (lf 9297978754052024352796) (lf 221207) (lf 221207)) (node (lf 8043744303020015894674) (lf 8117396131735627300876) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 13872528070710259515496) (lf 1080971123422527516))) (node (node (node (lf 9740205143287027277830) (lf 6715299469142098378768) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941189316623) (lf 819750794525327406) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510666338460) (lf 7305712387385840779306) (lf 121510666338460) (lf 121510666338460)) (lf 2105585)) (node (node (lf 9731956873) (lf 963849491537641488) (lf 9731956873) (lf 9731956873)) (node (lf 2039993) (lf 1135009369001033786) (lf 2039993) (lf 2039993)) (node (lf 16712016103) (lf 8707746009480191049784) (lf 16712016103) (lf 16712016103)) (lf 3506491)) (node (node (lf 10330428900450345582600) (lf 927825092565123096) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 129207314800843) (lf 801715503818473480) (lf 129207314800843) (lf 129207314800843)) (lf 16577896691) (lf 3408255)) (node (node (lf 2214830097) (lf 9150539909450900865052) (lf 2214830097) (lf 2214830097)) (node (lf 14295916741) (lf 8117513225325939146764) (lf 14295916741) (lf 14295916741)) (lf 8389615731) (lf 878304193596047406))) (node (node (node (lf 11476787339) (lf 7822122127965194256400) (lf 11476787339) (lf 11476787339)) (node (lf 1369121227842879504) (lf 1116988373153153070) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 106994141370981130044981282) (lf 9002893906963499352106) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440913)) (node (node (lf 14161207443) (lf 7600761203478323494936) (lf 14161207443) (lf 14161207443)) (node (lf 12550774941) (lf 1135020364117311566) (lf 12550774941) (lf 12550774941)) (node (lf 16846250187) (lf 8117513256112264724548) (lf 16846250187) (lf 16846250187)) (lf 3424597)) (node (node (lf 10537361547) (lf 9298275989428408090648) (lf 10537361547) (lf 10537361547)) (node (lf 7315628045) (lf 8707754990291166740488) (lf 7315628045) (lf 7315628045)) (lf 8389566565) (lf 1080971122617221136)) (node (node (lf 15302230148) (lf 6862972516317008347180) (lf 15302230148) (lf 15302230148)) (node (lf 16577650839) (lf 1062930883168043028) (lf 16577650839) (lf 16577650839)) (lf 114852675792889672658419804) (lf 107214598307894))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 927848738104918074) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282355879) (lf 8855220876281263800364) (lf 12282355879) (lf 12282355879)) (node (lf 16644751572) (lf 8560090972305744085012) (lf 16644751572) (lf 16644751572)) (lf 14020102025498824900700)) (node (node (lf 1155085) (lf 9297861653864642740240) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 954858784957300782) (lf 3959873587) (lf 3959873587)) (node (lf 1925351) (lf 9003001993354556440618) (lf 1925351) (lf 1925351)) (lf 3424537)) (node (node (lf 1220629) (lf 9150287705672744402968) (lf 1220629) (lf 1220629)) (node (lf 2072733) (lf 1117010363385905238) (lf 2072733) (lf 2072733)) (node (lf 68727060930605) (lf 8707908145663846449220) (lf 68727060930605) (lf 68727060930605)) (lf 3490135)) (node (node (lf 14698111115) (lf 7600833263271384809500) (lf 14698111115) (lf 14698111115)) (node (lf 12322920488879339945998) (lf 8707908112678497615880) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 139104933028069) (lf 878287699444989976))) (node (node (node (lf 1409392645) (lf 113262784675918) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267570048622626) (lf 9150422824656682041388) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8191345281055680184474) (lf 9002902902068126203924) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1007735)) (node (node (lf 774698310208405636) (lf 7822203192758487072784) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1387172460663029780) (lf 837769592691966006) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 16443613413) (lf 1062957271447273520) (lf 16443613413) (lf 16443613413)) (lf 3309863)) (node (node (lf 954848893111279762) (lf 783709902878392344) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1728707) (lf 6124949611188743929864) (lf 1728707) (lf 1728707)) (node (lf 7449731119) (lf 9003056064037875679324) (lf 7449731119) (lf 7449731119)) (lf 3178857)) (node (node (lf 121506840682637) (lf 9150368772665060474908) (lf 121506840682637) (lf 121506840682637)) (node (lf 1728595) (lf 882782497342357516) (lf 1728595) (lf 1728595)) (lf 16712130775) (lf 878296495806578716))) (node (node (node (lf 13355786375) (lf 1117012567442522202) (lf 13355786375) (lf 13355786375)) (node (lf 15906218155) (lf 9298122878036193493036) (lf 15906218155) (lf 15906218155)) (node (lf 6510321693) (lf 8560172046994641551398) (lf 6510321693) (lf 6510321693)) (lf 8658067577)) (node (node (lf 13892968591) (lf 9150422809263519252496) (lf 13892968591) (lf 13892968591)) (node (lf 1515577) (lf 9150666024534118629430) (lf 1515577) (lf 1515577)) (node (lf 15503777959) (lf 8560172053591711318066) (lf 15503777959) (lf 15503777959)) (lf 3391797)) (node (node (lf 14429905047) (lf 8043618169236979400728) (lf 14429905047) (lf 14429905047)) (node (lf 1035945575865442498) (lf 8559955857719852957704) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 13577380161132323242032) (lf 3506553)) (node (node (lf 86441664369572614215221262) (lf 9297996768450533867548) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 64327672045651) (lf 7453367388276404027404) (lf 64327672045651) (lf 64327672045651)) (lf 16712130805) (lf 878304193461829676))) (node (node (node (lf 10268844169) (lf 8043465042451602014224) (lf 10268844169) (lf 10268844169)) (node (lf 96218744414351) (lf 9150404811357684154414) (lf 96218744414351) (lf 96218744414351)) (node (lf 778331) (lf 9002812842170206535722) (lf 778331) (lf 778331)) (lf 3227907)) (node (node (lf 720655664502898824) (lf 1080943082923098128) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11585104751532957909018) (lf 119853210615880) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8255283307) (lf 9002956965054864048184) (lf 8255283307) (lf 8255283307)) (lf 3293509)) (node (node (lf 10805780617) (lf 963853889584152600) (lf 10805780617) (lf 10805780617)) (node (lf 1053955576127045770) (lf 1098953083654111240) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16577880243) (lf 136352529055779)) (node (node (lf 10805813401) (lf 981870487116922908) (lf 10805813401) (lf 10805813401)) (node (lf 16443416773) (lf 9003056020057410568204) (lf 16443416773) (lf 16443416773)) (lf 16980599027) (lf 981891932828155950)))) (node (node (node (node (lf 1597573) (lf 107214866743354) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652230) (lf 819749695013699628) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16644735128) (lf 7453313349478921994260) (lf 16644735128) (lf 16644735128)) (lf 16980599005)) (node (node (lf 1946296333) (lf 774698305577123856) (lf 1946296333) (lf 1946296333)) (node (lf 133603213631667) (lf 963865984212058158) (lf 133603213631667) (lf 133603213631667)) (node (lf 1925315) (lf 882803388063301680) (lf 1925315) (lf 1925315)) (lf 3375389)) (node (node (lf 46731190542357) (lf 6862963498122637312024) (lf 46731190542357) (lf 46731190542357)) (node (lf 516143) (lf 1117012562409160794) (lf 516143) (lf 516143)) (node (lf 139104396091627) (lf 9003002008747719229510) (lf 139104396091627) (lf 139104396091627)) (lf 3490139)) (node (node (lf 51129237069837) (lf 774704904257503260) (lf 51129237069837) (lf 51129237069837)) (node (lf 13893197967) (lf 6789068428839538032652) (lf 13893197967) (lf 13893197967)) (lf 9298276040563618513108) (lf 878304192119652376))) (node (node (node (lf 1122437) (lf 981901280086278228) (lf 1122437) (lf 1122437)) (node (lf 1053944579064430763) (lf 1116987273641525292) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1810525) (lf 9002920916466635718676) (lf 1810525) (lf 1810525)) (lf 974943)) (node (node (lf 1171471) (lf 819734301850910736) (lf 1171471) (lf 1171471)) (node (lf 93694038668630720082395158) (lf 1135007169977581622) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2007269) (lf 1044946171204288560) (lf 2007269) (lf 2007269)) (lf 3326251)) (node (node (lf 3691192343) (lf 783709904489005080) (lf 3691192343) (lf 3691192343)) (node (lf 5704818693) (lf 7231754255613330292744) (lf 5704818693) (lf 5704818693)) (lf 16175194287) (lf 3342701)) (node (node (lf 14832345237) (lf 7600878299267658596380) (lf 14832345237) (lf 14832345237)) (node (lf 102158438020455122562727954) (lf 1062926485121531916) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577781975) (lf 927848736091652124))) (node (node (node (lf 13355901063) (lf 138551552344160) (lf 13355901063) (lf 13355901063)) (node (lf 1417357) (lf 9298140892434703007788) (lf 1417357) (lf 1417357)) (node (lf 68725718556701) (lf 8707908129171172032550) (lf 68725718556701) (lf 68725718556701)) (lf 8658034785)) (node (node (lf 26939175854089) (lf 1116971880478736400) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639513) (lf 1116994970222919738) (lf 8120639513) (lf 8120639513)) (node (lf 62129454243913) (lf 8707908135768241799218) (lf 62129454243913) (lf 62129454243913)) (lf 3408183)) (node (node (lf 18143619751945) (lf 9297996766251510611992) (lf 18143619751945) (lf 18143619751945)) (node (lf 8486466157489704943750) (lf 765686706665242632) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175194345) (lf 3391869)) (node (node (lf 1826977) (lf 1134992876326420508) (lf 1826977) (lf 1826977)) (node (lf 64327135158293) (lf 9002893890470824935436) (lf 64327135158293) (lf 64327135158293)) (lf 17249018101) (lf 963877534184423468))) (node (node (node (lf 2885902347) (lf 9297843639466133225488) (lf 2885902347) (lf 2885902347)) (node (lf 130853629149350) (lf 8855274920576303972398) (lf 130853629149350) (lf 130853629149350)) (node (lf 1827031) (lf 8707691958588081111082) (lf 1827031) (lf 1827031)) (lf 3178761)) (node (node (lf 5570207763) (lf 9298239956233342550032) (lf 5570207763) (lf 5570207763)) (node (lf 16845856947) (lf 138546787385416) (lf 16845856947) (lf 16845856947)) (node (lf 7181262891) (lf 9003056044246666379320) (lf 7181262891) (lf 7181262891)) (lf 3391821)) (node (node (lf 1946378259) (lf 9150566928849641881624) (lf 1946378259) (lf 1946378259)) (node (lf 5033730061) (lf 7231952413996934955016) (lf 5033730061) (lf 5033730061)) (lf 9224480056519836713138) (lf 774698305241579536)) (node (node (lf 1319065) (lf 1080949679992864796) (lf 1319065) (lf 1319065)) (node (lf 1761367) (lf 765693303735009300) (lf 1761367) (lf 1761367)) (lf 16846315739) (lf 1135014320159031342)))) (node (node (node (node (lf 1204363) (lf 119859854393416) (lf 1204363) (lf 1204363)) (node (lf 12416508041) (lf 819749696624312364) (lf 12416508041) (lf 12416508041)) (node (lf 67626072629275) (lf 8707691946493453205524) (lf 67626072629275) (lf 67626072629275)) (lf 139104664527069)) (node (node (lf 80999653353768227677749252) (lf 8043555114444149587984) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 133053390676114) (lf 9298140893534214635566) (lf 133053390676114) (lf 133053390676114)) (node (lf 7315726437) (lf 909828284765110320) (lf 7315726437) (lf 7315726437)) (lf 3522845)) (node (node (lf 86321931657363) (lf 7895981166252251250712) (lf 86321931657363) (lf 86321931657363)) (node (lf 17181376672) (lf 1117024657037197408) (lf 17181376672) (lf 17181376672)) (node (lf 9298240007368016167084) (lf 8707809069770579001418) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3440993)) (node (node (lf 10478164982626875817996) (lf 6715398554930970476572) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8781650092016033906830) (lf 8707529812508821061644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1135041812513980628) (lf 107212585041944))) (node (node (node (lf 13221601413) (lf 1135023667417153620) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 9298086849239174463532) (lf 1417261) (lf 1417261)) (node (lf 53332555816989) (lf 8707908119275567382548) (lf 53332555816989) (lf 53332555816989)) (lf 2105583)) (node (node (lf 5301723143) (lf 8855256889685120040976) (lf 5301723143) (lf 5301723143)) (node (lf 101717107957911) (lf 8855392018564662329398) (lf 101717107957911) (lf 101717107957911)) (node (lf 7047274535) (lf 1062970465587003440) (lf 7047274535) (lf 7047274535)) (lf 3408175)) (node (node (lf 10268893331) (lf 6863008534118911098904) (lf 10268893331) (lf 10268893331)) (node (lf 125357547602052) (lf 6272559592575707807752) (lf 125357547602052) (lf 125357547602052)) (lf 16040911023) (lf 3482023)) (node (node (lf 270359) (lf 819740900531290140) (lf 270359) (lf 270359)) (node (lf 133605361361107) (lf 7231952416195958210572) (lf 133605361361107) (lf 133605361361107)) (lf 2039929) (lf 85768349704220))) (node (node (node (lf 13745036271621) (lf 5756068777307456864272) (lf 13745036271621) (lf 13745036271621)) (node (lf 1433647) (lf 9150666019036560490540) (lf 1433647) (lf 1433647)) (node (lf 139103053766813) (lf 882798990016774186) (lf 139103053766813) (lf 139103053766813)) (lf 2105597)) (node (node (lf 10035244966473436872716) (lf 9298086833846011674640) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 12416639129) (lf 981886979791339578) (lf 12416639129) (lf 12416639129)) (node (lf 13282196222757368004680) (lf 7748515317645549535288) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3359035)) (node (node (lf 10330428900450345598996) (lf 1080947480969412632) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 57729259970569) (lf 7305676339897124077576) (lf 57729259970569) (lf 57729259970569)) (lf 1153054011731837160) (lf 3539325)) (node (node (lf 999887088542466190) (lf 9298086840443081441308) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 64327135043605) (lf 8117477196528920117260) (lf 64327135043605) (lf 64327135043605)) (lf 17249018041) (lf 1116999921515298860))) (node (node (node (lf 10403029131) (lf 6862891436130552741904) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688749) (lf 981880382318772270) (lf 62125695688749) (lf 62125695688749)) (node (lf 12987084341976450695200) (lf 8117450191423830261802) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3195149)) (node (node (lf 12013707411) (lf 6715317487938654404632) (lf 12013707411) (lf 12013707411)) (node (lf 1532077) (lf 963883576398102606) (lf 1532077) (lf 1532077)) (node (lf 15906726059) (lf 8117477227315245695044) (lf 15906726059) (lf 15906726059)) (lf 3457359)) (node (node (lf 6107389979) (lf 1134990677303361560) (lf 6107389979) (lf 6107389979)) (node (lf 7315628101) (lf 8560172030501967134728) (lf 7315628101) (lf 7315628101)) (lf 8389599349) (lf 954870333050617872)) (node (node (lf 1417349) (lf 9298239962830412316700) (lf 1417349) (lf 1417349)) (node (lf 14430134423) (lf 882786895388868628) (lf 14430134423) (lf 14430134423)) (lf 16846119099) (lf 954870335600754742)))) (node (node (node (node (lf 1089541) (lf 138551552344136) (lf 1089541) (lf 1089541)) (node (lf 1908873) (lf 837764093523214380) (lf 1908873) (lf 1908873)) (node (lf 121510733439179) (lf 8117450179329202356244) (lf 121510733439179) (lf 121510733439179)) (lf 9445872513900345131228)) (node (node (lf 95117487743109) (lf 9297933711458680799248) (lf 95117487743109) (lf 95117487743109)) (node (lf 7852154901) (lf 9150666020136072118318) (lf 7852154901) (lf 7852154901)) (node (lf 15906709733) (lf 909834881834975280) (lf 15906709733) (lf 15906709733)) (lf 3522847)) (node (node (lf 117108525703317) (lf 9150359763266782461976) (lf 117108525703317) (lf 117108525703317)) (node (lf 680003) (lf 1062942977796333610) (lf 680003) (lf 680003)) (node (lf 1135039063399366828) (lf 9003074068540780544074) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3539297)) (node (node (lf 10537361549) (lf 7822203199355556839452) (lf 10537361549) (lf 10537361549)) (node (lf 16107815056) (lf 7231889365801174908940) (lf 16107815056) (lf 16107815056)) (lf 8121147447) (lf 1134990677303123992))) (node (node (node (lf 4764803079) (lf 1117010368419266646) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416781) (lf 9298113870836938735660) (lf 59926672416781) (lf 59926672416781)) (node (lf 6510321749) (lf 891803990382477350) (lf 6510321749) (lf 6510321749)) (lf 2023663)) (node (node (lf 11745239183) (lf 7822257235954015617040) (lf 11745239183) (lf 11745239183)) (node (lf 828762948696850582) (lf 9298140897932261146678) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16040911047) (lf 7305793456577180106802) (lf 16040911047) (lf 16040911047)) (lf 3244337)) (node (node (lf 12282159251) (lf 9150404799263056248856) (lf 12282159251) (lf 12282159251)) (node (lf 98531217785703672605851654) (lf 7231790284410349322248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129722695729) (lf 3375481)) (node (node (lf 221199) (lf 837755297430192156) (lf 221199) (lf 221199)) (node (lf 8929206032956583854226) (lf 8560117989505461846028) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 13872528070710259515448) (lf 1116999920441557020))) (node (node (node (lf 9740205143287027277828) (lf 6862873421732043227152) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 61026184060967) (lf 7822239238048180518958) (lf 61026184060967) (lf 61026184060967)) (node (lf 138553297944732) (lf 7453286339975785627690) (lf 138553297944732) (lf 138553297944732)) (lf 3162371)) (node (node (lf 88520417976457) (lf 9298122862643030704144) (lf 88520417976457) (lf 88520417976457)) (node (lf 16711622809) (lf 9150666026733141884986) (lf 16711622809) (lf 16711622809)) (node (lf 16175145189) (lf 9002893914660080746552) (lf 16175145189) (lf 16175145189)) (lf 3350935)) (node (node (lf 10268893333) (lf 9150512885654113337368) (lf 10268893333) (lf 10268893333)) (node (lf 120410416439435) (lf 882780298319101960) (lf 120410416439435) (lf 120410416439435)) (lf 16846332147) (lf 3441023)) (node (node (lf 6509830173) (lf 8043744272225569259548) (lf 6509830173) (lf 6509830173)) (node (lf 14295916693) (lf 8560280119092047478796) (lf 14295916693) (lf 14295916693)) (lf 8389615723) (lf 927848737299611694))) (node (node (node (lf 13624270987) (lf 8043483056850111528976) (lf 13624270987) (lf 13624270987)) (node (lf 1369155862660497452) (lf 1135002771931070510) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1892581) (lf 8560181056392919564330) (lf 1892581) (lf 1892581)) (lf 3457297)) (node (node (lf 12013756563) (lf 7895909108658213191704) (lf 12013756563) (lf 12013756563)) (node (lf 16980074669) (lf 9298276019115222040654) (lf 16980074669) (lf 16980074669)) (node (lf 16846250155) (lf 9002956971651933814852) (lf 16846250155) (lf 16846250155)) (lf 3359063)) (node (node (lf 14698127515) (lf 6420241642551826022428) (lf 14698127515) (lf 14698127515)) (node (lf 1495245658788495372) (lf 9002902895471056437256) (lf 1495245658788495372) (lf 1495245658788495372)) (lf 8389566549) (lf 1116971880478433296)) (node (node (lf 1368103) (lf 783720897994670124) (lf 1368103) (lf 1368103)) (node (lf 118211661586583) (lf 1098959680723877908) (lf 118211661586583) (lf 118211661586583)) (lf 14020102025499227619436) (lf 1080971125167358006))))) (node (node (node (node (node (lf 1106053) (lf 954870335869190202) (lf 1106053) (lf 1106053)) (node (lf 11745419399) (lf 9150368781461153497132) (lf 11745419399) (lf 11745419399)) (node (lf 14363033752) (lf 9002812830075578630164) (lf 14363033752) (lf 14363033752)) (lf 139105067245805)) (node (node (lf 1946263563) (lf 6420241635954756255760) (lf 1946263563) (lf 1946263563)) (node (lf 3959840787) (lf 8855392014166615818286) (lf 3959840787) (lf 3959840787)) (node (lf 1990887) (lf 8707908131370195288106) (lf 1990887) (lf 1990887)) (lf 3473689)) (node (node (lf 1677893651) (lf 9297861658262689251352) (lf 1677893651) (lf 1677893651)) (node (lf 138550948757660) (lf 1135024762163822678) (lf 138550948757660) (lf 138550948757660)) (node (lf 7584194605) (lf 9003056050843736145988) (lf 7584194605) (lf 7584194605)) (lf 3359067)) (node (node (lf 14698373275) (lf 7822194192156302082076) (lf 14698373275) (lf 14698373275)) (node (lf 12322920488879339913230) (lf 9003056017858387312648) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 139104933028053) (lf 878296495538143256))) (node (node (node (lf 4630683653) (lf 1080977173353726030) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 9297996777246626889772) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9224371956933029675162) (lf 7748542319452104507412) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1007727)) (node (node (lf 774704907479523466) (lf 783705506442493968) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 169332575764500) (lf 9150422830154240180278) (lf 169332575764500) (lf 169332575764500)) (node (lf 15906676933) (lf 1098986069003108400) (lf 15906676933) (lf 15906676933)) (lf 3162411)) (node (node (lf 954848892909928580) (lf 7600842268271616311320) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1613893) (lf 6272523563778688778248) (lf 1613893) (lf 1613893)) (node (lf 16175194347) (lf 9003074078436385194076) (lf 16175194347) (lf 16175194347)) (lf 3211625)) (node (node (lf 14832378013) (lf 9297942725255005323292) (lf 14832378013) (lf 14832378013)) (node (lf 50033618231379) (lf 909804095509233676) (lf 50033618231379) (lf 50033618231379)) (lf 16712130743) (lf 878297595318222876))) (node (node (node (lf 11208351879) (lf 1135026965952036954) (lf 11208351879) (lf 11208351879)) (node (lf 11611234445) (lf 981879283209945132) (lf 11611234445) (lf 11611234445)) (node (lf 68725987057693) (lf 9002893904764476096550) (lf 68725987057693) (lf 68725987057693)) (lf 8658067569)) (node (node (lf 7600842263877932630150) (lf 9297996761853464100880) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825655833) (lf 9298239977124063477814) (lf 3825655833) (lf 3825655833)) (node (lf 9076870068535266164902) (lf 8707755013380910923826) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424565)) (node (node (lf 7896026202252887867526) (lf 837753100017549336) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 963883583311200390) (lf 9002677715489687502856) (lf 963883583311200390) (lf 963883583311200390)) (lf 13577380161132323209264) (lf 3187075)) (node (node (lf 1319067) (lf 85768350007324) (lf 1319067) (lf 1319067)) (node (lf 51132995624981) (lf 8117450174931155845132) (lf 51132995624981) (lf 51132995624981)) (lf 136905775554745) (lf 107213927022636))) (node (node (node (lf 684626317392527492) (lf 684626314640162832) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 131403384971431) (lf 9297978763947629002798) (lf 131403384971431) (lf 131403384971431)) (node (lf 778327) (lf 7231952432688632627242) (lf 778327) (lf 778327)) (lf 3260675)) (node (node (lf 1204243) (lf 1116971880478933008) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957843482) (lf 1117012562409111624) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315742795) (lf 8707854095871248138296) (lf 7315742795) (lf 7315742795)) (lf 3162439)) (node (node (lf 12416393353) (lf 9298122867041077215256) (lf 12416393353) (lf 12416393353)) (node (lf 1053962173196812426) (lf 7231925392399170682888) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16846315731) (lf 878285499884830736)) (node (node (lf 10805813393) (lf 8855419025868775440412) (lf 10805813393) (lf 10805813393)) (node (lf 14295802005) (lf 9003074034455920082956) (lf 14295802005) (lf 14295802005)) (lf 16980599019) (lf 107214061436974)))) (node (node (node (node (lf 1138823) (lf 1080971125435793466) (lf 1138823) (lf 1138823)) (node (lf 1515687) (lf 7822239236948668891180) (lf 1515687) (lf 1515687)) (node (lf 1794139) (lf 7748461254658811691028) (lf 1794139) (lf 1794139)) (lf 141304224653533)) (node (node (lf 3020038157) (lf 7600833256674315042832) (lf 3020038157) (lf 3020038157)) (node (lf 102266796662930) (lf 9150548926545760272430) (lf 102266796662930) (lf 102266796662930)) (node (lf 1990851) (lf 990889780730806320) (lf 1990851) (lf 1990851)) (lf 3391773)) (node (node (lf 1677893637) (lf 774702703623634968) (lf 1677893637) (lf 1677893637)) (node (lf 1515681) (lf 1135026961187078234) (lf 1515681) (lf 1515681)) (node (lf 139104396091621) (lf 8707908146763358076998) (lf 139104396091621) (lf 139104396091621)) (lf 3318163)) (node (node (lf 10477894764999764770828) (lf 8855211860285916020764) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 16040714439) (lf 7231790286609372577804) (lf 16040714439) (lf 16040714439)) (lf 1135043461982863588) (lf 107212584845336))) (node (node (node (lf 13221568645) (lf 116561319559252) (lf 13221568645) (lf 13221568645)) (node (lf 1053937981860438154) (lf 1135001672419442732) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 53332555817045) (lf 8117513229723985657876) (lf 53332555817045) (lf 53332555817045)) (lf 115457138689183988937637950)) (node (node (lf 3154255887) (lf 7822239221555506102288) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855654) (lf 927841585239539766) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1876165) (lf 1062960569982206000) (lf 1876165) (lf 1876165)) (lf 3391789)) (node (node (lf 5838675991) (lf 8855220865286147522584) (lf 5838675991) (lf 5838675991)) (node (lf 97926681115941660810297348) (lf 7305541231908302716936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040943823) (lf 3375473)) (node (node (lf 14832345229) (lf 7822239228152575868956) (lf 14832345229) (lf 14832345229)) (node (lf 120410953392339) (lf 1098955282677366796) (lf 120410953392339) (lf 120410953392339)) (lf 16577781943) (lf 954870333855924252))) (node (node (node (lf 13356032135) (lf 1117024662070427760) (lf 13356032135) (lf 13356032135)) (node (lf 1941677) (lf 1080958476085887020) (lf 1941677) (lf 1941677)) (node (lf 8389369885) (lf 9003056034351061729318) (lf 8389369885) (lf 8389369885)) (lf 8657969249)) (node (node (lf 26939175837705) (lf 1134986279256653840) (lf 26939175837705) (lf 26939175837705)) (node (lf 1515703) (lf 927843784262795322) (lf 1515703) (lf 1515703)) (node (lf 62129454227529) (lf 9003056040948131495986) (lf 62129454227529) (lf 62129454227529)) (lf 3424567)) (node (node (lf 31337759285257) (lf 927825091357114392) (lf 31337759285257) (lf 31337759285257)) (node (lf 57729259987013) (lf 6567806576947399835656) (lf 57729259987013) (lf 57729259987013)) (lf 16175177961) (lf 3416479)) (node (node (lf 1269911) (lf 7896134290838605381660) (lf 1269911) (lf 1269911)) (node (lf 64327672045637) (lf 8117459182130410602508) (lf 64327672045637) (lf 64327672045637)) (lf 141303956283577) (lf 981891932693938220))) (node (node (node (lf 5033385995) (lf 6346382602065745772560) (lf 5033385995) (lf 5033385995)) (node (lf 130853629149326) (lf 9150422825756193669166) (lf 130853629149326) (lf 130853629149326)) (node (lf 1827023) (lf 9002839863767970807850) (lf 1827023) (lf 1827023)) (lf 3211529)) (node (node (lf 5570453523) (lf 9298275985030361579536) (lf 5570453523) (lf 5570453523)) (node (lf 12550758555) (lf 1117024657037197384) (lf 12550758555) (lf 12550758555)) (node (lf 16040960235) (lf 9003074058645175894072) (lf 16040960235) (lf 16040960235)) (lf 3359055)) (node (node (lf 3959660571) (lf 9298140881439586730008) (lf 3959660571) (lf 3959660571)) (node (lf 7315628107) (lf 8560117987306438590472) (lf 7315628107) (lf 7315628107)) (lf 2007157) (lf 878296495001272336)) (node (node (lf 1319057) (lf 1116978477548699676) (lf 1319057) (lf 1319057)) (node (lf 12618104422856248672278) (lf 6789167512429386874900) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16846315707) (lf 878304194132918326)))) (node (node (node (node (lf 1597579) (lf 13087014984) (lf 1597579) (lf 1597579)) (node (lf 15637880999) (lf 8855256905078282829868) (lf 15637880999) (lf 15637880999)) (node (lf 104576584825608357357961242) (lf 9002839851673342902292) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16980549869)) (node (node (lf 86321394720907) (lf 774698307187736592) (lf 86321394720907) (lf 86321394720907)) (node (lf 1089973376620322962) (lf 1080959575597514798) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 7852597349) (lf 990893079265738800) (lf 7852597349) (lf 7852597349)) (lf 3359007)) (node (node (lf 117108257235091) (lf 8043555118842196099096) (lf 117108257235091) (lf 117108257235091)) (node (lf 1597507) (lf 1135039055815114848) (lf 1597507) (lf 1597507)) (node (lf 1080994218402152620) (lf 9002956974950468698186) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3473761)) (node (node (lf 10478164980977407000588) (lf 6862972507520915324956) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16174932113) (lf 9002677717688710758412) (lf 16174932113) (lf 16174932113)) (lf 1135043461982748884) (lf 1080971123154092056))) (node (node (node (lf 1220741) (lf 981902379597906006) (lf 1220741) (lf 1220741)) (node (lf 26941055131661) (lf 954857685445673004) (lf 26941055131661) (lf 26941055131661)) (node (lf 6241869909) (lf 9003056024455457079316) (lf 6241869909) (lf 6241869909)) (lf 2105567)) (node (node (lf 5301985295) (lf 9150404794865009737744) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669491) (lf 963870382258569270) (lf 135802102669491) (lf 135802102669491)) (node (lf 6912794663) (lf 1098999263142838320) (lf 6912794663) (lf 6912794663)) (lf 3506479)) (node (node (lf 10268893319) (lf 819738699897421848) (lf 10268893319) (lf 10268893319)) (node (lf 1026937276495052932) (lf 666607514862911496) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16040714415) (lf 3506545)) (node (node (lf 270351) (lf 8855256896282189807644) (lf 270351) (lf 270351)) (node (lf 133605361377491) (lf 7305739392490930634764) (lf 133605361377491) (lf 133605361377491)) (lf 70926621122665) (lf 85768349966364))) (node (node (node (lf 40133852274697) (lf 6346364587667236257808) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941189349415) (lf 9298239971626505338924) (lf 26941189349415) (lf 26941189349415)) (node (lf 139103053717661) (lf 1044928579018031146) (lf 139103053717661) (lf 139103053717661)) (lf 17249018097)) (node (node (lf 10035244966473436872712) (lf 9150539902853831098384) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 16711622839) (lf 1080966172667281466) (lf 16711622839) (lf 16711622839)) (node (lf 136905372803303) (lf 8117450199120411656248) (lf 136905372803303) (lf 136905372803303)) (lf 3391803)) (node (node (lf 10330428896601853558792) (lf 1116976278525247512) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1663051) (lf 8560054936911655288840) (lf 1663051) (lf 1663051)) (lf 7852679251) (lf 3359103)) (node (node (lf 1318945) (lf 954848889352650780) (lf 1318945) (lf 1318945)) (node (lf 12544308438262509879364) (lf 8707773006888699510796) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 9445854497302812360888) (lf 1135014320024813612))) (node (node (node (lf 11476770955) (lf 702640711539064848) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688721) (lf 95663954657326) (lf 62125695688721) (lf 62125695688721)) (node (lf 12987084341976450695200) (lf 8560172049193664806954) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3375377)) (node (node (lf 14161191059) (lf 6862891440528599253016) (lf 14161191059) (lf 14161191059)) (node (lf 1532061) (lf 981897974907617358) (lf 1532061) (lf 1532061)) (node (lf 16040943819) (lf 8707773037675025088580) (lf 16040943819) (lf 16040943819)) (lf 3490127)) (node (node (lf 85232590957988797898440714) (lf 9150666008041444212760) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 6241689613) (lf 8707745983091911983112) (lf 6241689613) (lf 6241689613)) (lf 8121131109) (lf 981891930814890000)) (node (node (lf 1876141) (lf 9298275991627431346204) (lf 1876141) (lf 1876141)) (node (lf 16577650887) (lf 945837291111579668) (lf 16577650887) (lf 16577650887)) (lf 9298289549712696230074) (lf 963877534855512118)))) (node (node (node (node (lf 872488965) (lf 954876383787122766) (lf 872488965) (lf 872488965)) (node (lf 127555698213000) (lf 7822257251347178405932) (lf 127555698213000) (lf 127555698213000)) (node (lf 138003542139083) (lf 8560172037099036901396) (lf 138003542139083) (lf 138003542139083)) (lf 1056891)) (node (node (lf 95118293082253) (lf 6715398548333900709904) (lf 95118293082253) (lf 95118293082253)) (node (lf 7852204053) (lf 9298239972726016966702) (lf 7852204053) (lf 7852204053)) (node (lf 16443580645) (lf 945863679390810160) (lf 16443580645) (lf 16443580645)) (lf 3162407)) (node (node (lf 117108257235077) (lf 9297933715856727310360) (lf 117108257235077) (lf 117108257235077)) (node (lf 1614019) (lf 1004410480989077554) (lf 1614019) (lf 1614019)) (node (lf 1957999) (lf 8707854110164899299410) (lf 1957999) (lf 1957999)) (lf 3162467)) (node (node (lf 121506572230797) (lf 8043564128240474112028) (lf 121506572230797) (lf 121506572230797)) (node (lf 16107815056) (lf 8560054939110678544396) (lf 16107815056) (lf 16107815056)) (lf 7986667575) (lf 1135014318682636312))) (node (node (node (lf 4765048839) (lf 1135024766928781398) (lf 4765048839) (lf 4765048839)) (node (lf 1351139264859291660) (lf 963864884700430380) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 68725987057749) (lf 7231925408891845099558) (lf 68725987057749) (lf 68725987057749)) (lf 1958111)) (node (node (lf 13892722831) (lf 8043618164838932889616) (lf 13892722831) (lf 13892722831)) (node (lf 1107986675685277862) (lf 1080963973644025910) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16040911015) (lf 7453367409167124955186) (lf 16040911015) (lf 16040911015)) (lf 3309873)) (node (node (lf 14429642899) (lf 9297978751853001097240) (lf 14429642899) (lf 14429642899)) (node (lf 98531217821732469624815622) (lf 7305577260705321746440) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 70926084186161) (lf 3408249)) (node (node (lf 778267) (lf 837755299040804892) (lf 778267) (lf 778267)) (node (lf 8929206034056095482002) (lf 8707691942095406694412) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 13872496543863466164280) (lf 1135014318951071772))) (node (node (node (lf 9731907719) (lf 684626313029550096) (lf 9731907719) (lf 9731907719)) (node (lf 91277957943850287122169870) (lf 8043600166933097791534) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1135028616763703452) (lf 8117369126630537445418) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3187075)) (node (node (lf 9731940489) (lf 981863890047156240) (lf 9731940489) (lf 9731940489)) (node (lf 1531963) (lf 9298276008120105762874) (lf 1531963) (lf 1531963)) (node (lf 16712016101) (lf 8560181064089500958776) (lf 16712016101) (lf 16712016101)) (lf 3547567)) (node (node (lf 10268893321) (lf 9298086838244058185752) (lf 10268893321) (lf 10268893321)) (node (lf 129206509461643) (lf 891787497708060680) (lf 129206509461643) (lf 129206509461643)) (lf 16443662547) (lf 3506559)) (node (node (lf 2214797329) (lf 963856088607408156) (lf 2214797329) (lf 2214797329)) (node (lf 14832804037) (lf 8707854071681992327180) (lf 14832804037) (lf 14832804037)) (lf 8389615707) (lf 954858784151683107))) (node (node (node (lf 11476885643) (lf 702640713149677584) (lf 11476885643) (lf 11476885643)) (node (lf 11216124826914795126800) (lf 7822347324439237607470) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1925349) (lf 8707755008982864412714) (lf 1925349) (lf 1925349)) (lf 3522833)) (node (node (lf 14161240211) (lf 8043483061248158040088) (lf 14161240211) (lf 14161240211)) (node (lf 16980074653) (lf 1135023662652194900) (lf 16980074653) (lf 16980074653)) (node (lf 15772246187) (lf 8560280149878373056580) (lf 15772246187) (lf 15772246187)) (lf 3408215)) (node (node (lf 12550627475) (lf 6715389547731715719196) (lf 12550627475) (lf 12550627475)) (node (lf 1495254456089477132) (lf 9002920909869565952008) (lf 1495254456089477132) (lf 1495254456089477132)) (lf 139104933028083) (lf 1116971880478695440)) (node (node (lf 10847144912193109418018) (lf 7822203208151649861676) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 9076798001593970114710) (lf 7231925398996240449556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020102025499227619420) (lf 1116999922186387510))))))
set_option maxRecDepth 524288 in
private def p23897 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x324c1bc8ba299731a6c3884c57815e035a5a6c66b0e211d860f483148ebf010402181d48d2f001434b473983da0c5233fc0d50a8a19fc39c475d8bbe1c323adc649088e375a3acc3c917e91d5e5948b6304762d323a7cbab197208ec62b474d8e6615123a4c6d505c90406080856b05291d1e0ee8dd28e87118c6a944178b36105a0c8c1dd032111d632684748e77191c6c4473585963522393c3731b311c6e0118d9e8bcf179c6b2470f861a369a386c4651ae11b7e18d872681bb00a406e425f861a097a112c1f3044908a60f98228844f07cc113433f86360cfa159c30b0565080e0f8820283ff07c40ff420183e20802130c30d04c10abe18582ae855b0c2c15642e386120b8a131c30d04c50cf618d833c86830c6c1a0441988ca10621c2c46907091a3e36f868e8da71b7c369467f8dbe19fa0e2c71b03891a4e38d86928def1c6c37b46dd8e361c32344c71b0d111b0636e86c08ce71b7433940058e1e0012399c7350e651bd639a86f48df71d0c37d46c78e861b1a380c7430e011c8e3a7874c8e131d3c38446ed8e9e1bb236bc74f0dad1b163a786c48d5f1d3c357469b8eb21a6a335c7590cd51c1e3ac87068dfb1d6437e46ef8eb21bba36ac7590da91b2e3ac86ca82ef1cec0bb46bd8e761af235dc7490d7511ee3a3847a8cbb1d1c32e462f8ec218ba390c75b0c5d1c7e3af862e8d3b1d74317469b8eae18ba23dc71f08f51a66391847a8d2f1c8423d41c58d360712347c69d03891a2e34c81c48cd71a5c0e241778d1605da002c66b0009199e33380048ccb199400246618cc2001232ec65d000911de0ee846308ee1c4c3a7868f02de064c3a685e10bfe1c443ac86d5053a0b92170c30905c10b9618482e485cf0c24173441b88ca106a1f7c46707dd0fc623383f0870f11a41c343ad863a0eb26ebc46308e911c6231847088e7118c2394dc588d6371219bc31f066d04a623581289b0f078c6c34d6f864635ba6acc0451ab135a61848d689aef0c8c6bb4d5d863635726b6c46b1ad9375601a83dc9a67115469946e9895e1ba21cac46f0729108e235842286670c7c1994331863e0cc21b1c32306c50d861918360877f0c941df43bb864a0eea1a5c32106950ffe23683fe86930c841a4434586420d121a3c321068d0d96191836486cf0c8c1b343bd864a0ef2215c46b0855109e2358426884b11ac212442988d610a21a6c3210699128601a84a09ba7118c23a87130e9e1a3c184816f1aa60654056808501c937460aa8dcf8e2a1a163a186849b9b14b413743e987d216426e5c4870b1d1c1638d87048d9f1d0c3674dc987c604926e3c50d0a1e12426e2c18502510d3602784c50699370e06180c100350cbe18c832e9b8302f46a54dbf82de064a37fc3cd19f5105e3268467082e0e9c38387090eb21d3c38886ff08ea06d41f74dbd8c9a11046d981dd1b771c740c986958dbe1a5220bc1750bc60e9c20b4db983d605a223cc46308f10cde01783369b6f14a429384909b6b1c543a0c7430e8136ce23181dd088211d26d8c36b06f22f626d7cc331a060f2c6904dad8c6618e430e4dab994e2ff41e58cb29b53194c6b284bf09211ab60e381cf02d1130e36e86ac897f130c25f86409acb194c6b246718e521c3c3384da7815e09826d2c4ff010608c26d1c6450aea17fa6d0c4ad03f52f7e24c84d497ab14d42988490979707cc0358228978b2f145e58bc706d62f7a5e5cbc517aa0da45e54d9f86aa12641974bd7841e0b041064bd586de2f165eb8bd506ea2f126cec0370245366e2ae856105e536661b8836d1a01365e1268d928dcb1c3c3724d95895a163a6c9c03303f5364625286170b1d363e30c8d8d87c216426c5c523061a09dc057825e9b13148c28285449b0f118c32784769b0b02ac32886409b07141c2818a5285630c2c1584d818cde1b8a6bfc321009203141a64d7d88da050c00d817903a91ace3ac86b28323118c23b81911af71c4c6bcc74f0d1d02ae2f385e50921029e0538009015535de03c83649aeb196416983149ae706f406a4d7182e210626b7c07906cd35b62f683b5084d35ae24e84f30a2d1c6638d87189ad3178c0ba82e49acf17cc6b2c5270c81358e2b581010525358605e8d5f83de03926aec4b7007e0cfa337c7490cdd356e2f586409ab3120c23e83489aaf0bbc0ea40dd834603740504d558b6205141604d5383ba071423a86970eb21c426a8c5c11a9f1a2438d87449a9b072c0e482710c7a0b0a6a5c52d04e13526185812d0b3a0acc2e086cb0eb21cf2094c5e9084d0496094800b0249351e03b80a08ba717242e986409a8b0c8c27f808306c934f607980f103a91a7e69e869e9a8714dc1384d4188de14dc1ca46e9894612b468346e78e1e1ba232fc65f0dcd34fe3738d3d8e8e1c92353c7470d4d34ee1b78ca08df304ec0ea46698cd21be2393c4b30679198e3318726866b0c7c25783348d431d243504d39894612bc2548d0489430c7c25083349a6f1d1c34f43dd863e0cd207bc0f707ba049a33ec7170a3b1cd433e4143827e050c00d45198a3a11fc28c413d828204f400d4d35826e04d400d4d338bd205f42134d318daa1d643a54ce381ea0a4a2cbc05f00c2006a2c8c59709021642669cd3119c60de46694d3186e60db466d4d2f802612241064d2d890e0a341064d2b8c6e011e023804b03a9) (q (ReplayFast.packedGroup 6 0xe1c3118eaa9d6b061c2fa84269ccb19247324eb383c2015c7104eb1817202ec00d4eaf82de17841724ead8c9210cc6eb4e2f83c638ba755c1e308f13aa60f78e9b85b63a6a753c2f71c153a9622381949d4704bc2cd83ee9d431b3c36c4e9f8dae1c82654cca906a2328a74ecd530c093a6e32c83149d3317846b84e9788f23a44369871c9d2b01dc0544e8f9d1e360c5274e9383ba05c421a8dda9a330b2c68c4e91859604b42ce82b29d1f360c2848b169d1b28a448c8a4f142a134439a4e8b8866111c4c54e898a0a1812743c14507fd3a1621989069d07177c6b84e7f8b3616f268cc12d1c1903fe5e2872719ea0de468c40fb81fe03ec0ea4e758bc2379a739c5070a062962733c3af081539662218445086227aa72bc91f0a06246a724c5090a0e25e2713c443088a241a712c395073138363268e0583c238325a6c007001e02a2334c0571c4d199e6968e248af7193c28285df086618021d6c1331cad0a2627a822e822f045c08f801a850f0a2414386670cd20eb2066c1e31c0a035a065c463025e2d3423c409d82de0c240ed809d031e032c067868b0d0a054204ec6910d1a1a1433580cd02a102462bd8181051d021e043809d01213596252858e8eff00ec101477d849214621cec39d0e9b14dc72c472f80ae05622bdcd631ce60a4204ec2f7013a15ec216844308720c0428185f90a32294456c839f161a023c12f817d175a2a640848da500ee10a42eec4fd046115ee28185f90e9a0c0428c8cb5035e2eb40478a50813b140c13c809d08860c04528409d84f20c045128a510bc23592048c08705ee2b742f08b1503c6379c1808a54810f39d439788e71106399c462844f0a061df43bf86470bf207745538d710e2a1c4c38b86250c4e176c2ee86850d9e35e439187330a8618142bd8e7f058a0b3c45b808705b221aa043c09d021604b40cc8151056602440438e489d03064c0dd81509cff220c17a80a70a32226c0498199053e2efa733c44f0a06191c2f086010ea61c6455388e69ca3042c0ec8192954f07743ad472f9cea1cbc5534e4b8bbe1802397cd730e5e392a6c3c2770a891cbe6b98e670bf2140c046872f05ea029c28c8bac8e5f076c32382791ca2361c6b2872f0e2a1c4c31281bb0d9e35e439182f50332181450c829f053a0ac273ec2771349399e7338e4b93de392c17a89909ccf17e4281808d1b120bd405385191cce2eb2553caa71ce939ee34486d09bdf37bc0cc4e79821639de1428ded8bc205bc1728e4f03252a9e5538d738886113c4f74aa78c8e37b40f18d871ae639e438a8713154e270c3678d790e46140c0468d650c0a06640ca8625053e0a740dd82b09bdb191c4f78ad903b6140c0468dec9ae7078c6c387130e2e35e428e8e771cf2270c0468d729cf317842818d709cef191c13b8d89134a11dc5374e75962a23ac4f98e7515ba113c04681db0bf219243ad87131af21c8c0cc810b05ea25dc053851914aa1424302829f05b22efa73acb150c9211da739c569084d39c601580669cdf0e14736c6f50e2d39ae1428d689cd310fc0f08e649cc304cc7304e6784ee09e45034e659bae398e6a985fe9cc3119c184859f050a397e158862f8da618ba72ec0b1015e2a0a6b8c6491ae1396e6e18270884b0c9419184249cb303141384e578b3e0ac272ac0110245369e6d3818e8cff191c0ed8505011619fa729c18103a9362616783150c6618d46c44e5184f20bd45284e4f8d261b6a35ac6d70d6937b60b785e11bda0652726c6850d15392e28282790e9b19246c38d650e2e189c3a64e49807612d434b4e478d2a17fa23bc44708ed391618486d50cd60b940958e4385060b026c4c20504e2074c1614109818a362204ec109013939061638e0e9c7f01440fe84c9043d38f6041822e9c77354c6eb4e39809a0fe4260834a9c6f11fc1174e35805a38ce25481fa9c631c243894e2f81620352716c71108f138ae0bc817b0b2d35f604d8d7c9c5305e40bd801a9c4f04b40ac4e2585720a4a711c7090de119ee33d80d69c4311e46e7815a9c3f2ea45d28369174d38761b68ca49c3716a43204e1986b2385e29283848acb15943204e15806e07ea655ccab06ee0dc464e4cab99420db46554e1389ea08b237cc46d0df1384608d81150035383e0f180571c1b11e46e781589acb193c6b28d868cef022c33b4035806a0cca705c26b04e214c4118467b8d0a19ea704c16f032a381e6bc871308e5381633e84788cef09e4057822101aa362c35986769c0701940f58df51c03074c0b44dff8bc60d6420c4dfd816e0e1a6fdc5f5085505b60f682d9062902760b681928133027404c801a9bf310ac21483af08c137de2cf813307e137d60328df383d603926f8c48105251b762818647089e05c42ef83590c021b7420c4def8d221a140aa4ded8c021a5634a87549bd704e41614de9845e0bca6f3c649088614246b84d739ae606526f0c12f02b1367e0be84288e7713141a546dd8dba1d4a397c1dd1bc10b9e6cf854484bf178439d852304421cbc35986d505ce097a6f2c71908f1378e05e826e9bc3361c6bd81949b9b02f46e64ddf8c3e375a6eec16f0329376e0ca8dd99af6375a6e9c52106760e1a6d3cd790d05367e6cc847885cf06f41734d998e321cda6c4c53704dd35c66eb8d658c02354e39187128d33130c34c4d499932) (ReplayFast.packedGroup 6 0x12b4257847f08fa147c513842d16d614e47dd8fbf110e222442b830d0b3a3f4c2bc85751122227422882f9112e2254445846303c2375c65cc5e319713f4e1c58f509f7f13444fec27713f93eee44d8bb384ee281a5b5c537073d021e44d891d143228cc043812d08d20c1417c89911f7e2892513c2cf05b20b6c1878219041e0b1425684af08fe11f47b48087144e14e41c58f510aea282413b889c944f12b47b48087095e120431d851f04aa14dc7dd8575113a28d450d891f08d202c4185812d03be289c17b89930216055434086ef0cd60e140b5817106ae10a45264a2794360a44513828516d6033c5d9408794b2021c44d4fcb859e0b6416d830f03f208641078541090211fc23e863b010a3f2c7e9842d035e3f5429c80a9002a01dc03a829305e611bc0958fd709a2260c514890f143a042c0b781909faf29444c8874714493f5674a8faa9fa70b3c16c82db058a150425684af1ed23f247e98575123a28645168a51025a381422183551a013f4623f8fab1ed601dc17b80a89f9712b47e28f691f923f447e5889c9fa312b47b48fc91fa23f4e52c84d1145d3f462ba80869f9f06a40918fcd802a02827e5c57511353f2625684af08fe342469383691f3e34727e3c10b1bdf07646f74fc5835e029a7e1c0fb077d3f065f380cf17113efe085809c9f7b02fc0724fbb9a1231445f38b89019e19b27dccf4108f13ede10282c29f6b04444c34fb388fe11f47d080e508de02f429c4fb187c210327d7c59d0b813eb62ce862e9bcb37947c64fab817a09aa7d4c7171f4f1ccc2a14fa580ee029277bc1ab1ded3e8e00780669f43071c0e880e49ea3342468e836d17cd19b6011835500763d4433680589f3f0e2c6bb4f9d808a0d227cdc1e701c93e6634d8f978e7a16f27c9c00f045d3b5e133822c9c43078471040cb83c2032a23ac64508e93a0e24a8ed68ccf10cc741404b8096199a744c6471d113a960ee8ea49cd31924734466983be19a27b9c1dd1ee53d8e21a8f629da30c347684e19816e38626ffc1751bfd3c5611d8f928417196c18a41418282082a699c1391e291c6e18c871a88d711ac6994f95801a36da7c9c06b09d2089a7c8c41d06cd3e3e69e8126897312e425d86409f0b114c7c24f8d8b3a0ac27c5c4a3043d3e2603b807304dd3e1e6eb8e6d070d3e161d78f809d3b193c2818e9d154d3e0e00a800b01c206940514f8182fa109a7bfc63d0c7615b46db43b9809a0d1a008c011027e0ee27bec4bd06913dee02481d48417082c1614f7983ce02ec0ea4f77896a0802237c46f017e07527bac321098a02aa7b9c4351bad1e463c884909ee3077c0f088e69edf0a141524f6d8a5e12427b5c07704613da631a863b0c39394e2358e5285bb196416e4f6783ca380c032809b012e3d9669a81689ec705c40ca4f6183ba064a7afc1e31d5906560ee81949ebb193473f4f5b8e8216f2749c64d1d2537562578dd48cdb34dc3364f598916120428d4ed580ee08ba339c6730dd537c60f984951da903d607a8df11c293d5e14982f29eab10c45894b038af22c0a7a9c2a50d8e1b627a8c4b5007608027a7c4f504613d360b3840a9e9739340a94f49801208c2066c0b101993d1e27a85149b3336642a24f45805a07ea7a1c1e10c9a375c7a0cdb50b813cfe6e88dd69e7b093479a4f3b860a1162772c47d1dc92f5e2538dd4866b003c5eb40b580720cd2059c0b3016a197279cc7230bf93cde78f8ec503613cd62568d929e6716d42054f3192ea15d44b94e859d0a3cc44b4844712dd3cc621a843b12e93cbe31b81cd06293cb601b8da0835b06b422d4f2b9bae3ca66cc85469e4f178c74f8e6a9e4b06d423c4f2381920e82790c25704013c7e1278f1d8952385270fc6490c0932ae6558e1e9e37110c2de8f199b6a375a16ec1ed05ba0c5239dc04f0e7511d6231843f0ae611d478bcdb50b793a1647f8e851201356e3298d5a9e2b0b541614f13807e080272fc59d1cbd3c4636b82e49e1f17a42114f0d89ea092428d4f0b89ea145a784c4ff06cd3c1e29d83a29e0b0bec1174f0388b205f42304f0182fa10aa77fc40d0b4a101a19ec4b306a600f419e4bcb89d208ec5e54efd896a1dfa743c5b11d0d3bee23f847d07120d2400783649df3080413f86bd0d453bde01881271deb00540544d8f802a02922e8c5d11b1d165625285949de7003c0524ecf80523b3a778c00b002a028a13ec25704f93bbe02c8eed8ce2134a775c4b309a53606011832f1b020162774c3d908513b9e106800703f53b96242851a9dc704bc73f8ee19a9e055276fc4f31aed3b76245858e9db7037c1d14ed989fe020c1194ed78a7a134a76ac4e908f53b4e24283649bcb37943684ed188d202dc0e24ecf80ce3b3600780a29d9710746b744ab808a0d2a198c4ab06613b26368868902a93b1e2798512866700e41994ec5895209446c94bdf80ee08aa19fc353096600f419f43e5869e12cc5ef433789560f9419b402f805e0f726c3c5231b0d3b0e18485e10d350ee6243834907720ffa760c65b02d915a632b84e10aa915962b48564855f167414282c9055d3afe2f086009d7b02340ed81949d7712ac6ea4eb98a4609dc2a34e17816e385a75bc6330c7a1552737c59b025e0fc2731c4330bbe1d6e32481dd1cc61d6a381c1e3016239bc23c462381621c0c37e86f50e22))) (q (ReplayFast.packedGroup 6 0x2d160f084711f721c4c2ce8d79132a3d8c52f4b239262299454c8a6f0c9e38142838285199a0d4c66349fd94b629dc4928a7b14d2193c0f082851bc91db613a8279094612b42578b6b114622a442c889f0c9613443b6812d0b3a1704455873d05f21b2c45089f9850a3e323b6c5050aea1db45c48c510cda34223b6c5050aea34a23b5c6450aea16f239ac64d0dd3078423c46e189921702360cfbb059a041a29fc19d0141139e0968e0489cb14dc1cc439f84ee015c4844393800e052a112c6a50dce3572100c503145d05361ef8034829701d40ce80a8820f215c13b8908820b27e413b888881a300247d140b393fa2232034c2ef00fe382a010c6350c7a12b425184e7004201a42eb831514aa07b40f4891b131e0b340858ced182615d46e48f6914ad01a616282db14aa0b641678a171236167452781e100ab19347dc402189ce0e4c25184ad095e18d431e80210bae0c547ee81c903da07a40fc805500d2215c13b8b6b121101a61668cd9014e0de45de40558a7e226c7dd8a51123a26440858055058e3edc50c405598263f3c5de80cf1c4100861c984e7094612b4240821903f20c3c16c82cf004233c40348b8701b234f45a28055010f18fc149829105d603e40ea4069859e0b6416d82c50a7e12b4034891d1216167448e85c10e8a1c6448c84710a0610b47b4891e80d30c3c10c82cf05b20b6c0fc820f058a14fc0348cf1010a12b423f847d0c7618d47e88539017e34f41c58087142a07842818479081a286c389861d060a35e4228897f1ec6284a043c4a3095e167409685c10e7a1b2c7c6840d078231cc14e8c1f06d630a2034c30f095a2864096863b0c6a140c52c861d060a0be42168fd680430b3c16c81f90432128c25684af00422e1c5ba848100d20de459840699f9e0e7c5a28055853a2da2010c2c5061e0b6c16c82cf010e14fc0108857121603442ce85c10e8a1c6423c891880430b1418782db05b20b3c04381f90a7e128c2568481004234443a2873d0e7e1c6434486cb0d8a0154153857500d203440ec886f060a2272034c47902aa04b450a40558296042c02a80cf111221bc0348f8c80ab04145f286c10aea0a741488f8d05f2286a010c4a30902147c7e7839f0166008423f8ed50a7e128c2568d110e8a1cf434486cb00aa09dc444812d0e6a3e340aa8257053a322202ac055110d008625180b30a3e095429b8020816703440a681d9111230144378069850a0bdc44540218a7e34443a286890dee01543b6876b111209ec447812d0e6a1ae40aa803b1a6e00840838201016612dc1c340559a221d14344873d00ae014c02a8a0d0d96128c256847f09260c2c2ce812d0e6a05547c681f10222041c14e82850dd22c8c18c832f0d361b8427286a70cba08940348c8901420bdc1184d118b82167444480571419338e03b826a98e7032425184ad08fe124c23e863f0dd2313c06c803b1b020d447d58d109763042c396cdd108f11cae19d83f08d832f945c9829d1761139e1c986350a7a139c7d984ad0a7a128c31e86350bae29547e086c1062a293c0f4864d131e042c71046c18a7a18d47d98635062a3f7452781d703d22264326898f019e042c23c87150e261a146bc850b82aa06ec0c744e7872614f425684af041e086418782db05b20b3c52a891b142e338c0648cf11a7214f414086c10e5a1cac35f86e508fe124c31d86351dee15e42ba8a390e36295c285861d05f2139c27484511ed635bc6394ef78a7a11fc2498c4706aa1c6c26983750782044425a8c4b1dee2faa671c53d1236285c671853d1a7334645274ce38a7a2264671891a98f70c140534c47988e12d401d8ef904aa095c76a8c7a99c7015c5154393894612b431a863d072634e42eb8ceb19c629547e0c2cd1f6705b448d4ce39a7218d47ee84a3095a34a431e86350bae33ac2408fcb17c60c540b681c919c60b0c1088fdb170a033c166885699c70a6c14f8ccd19c630d269cc4a304322e140fc820f095a34a469c83a3061e0b6467880c9189a00ec23f849308fa18fc06c8d3d186a0f546c083511a1e3eae1c783490a72003c0268fab1aae382a69ec63f035219c669e8122873f0a4414982f71f99021e7dd8537010d0e4e31a8393073e3f7425684a30c7a18d42eb8a550ce20144108831502da293c0e4891b0586346450b46719132128c256863d0c6a175c52a81f90ce23f642dc8fc08ce318d418a816d0346246c7e78fd5131d0e7e1c98219073e19c40f78cf19f661d0e0e980e48ce30e4c1cf81f9041e0b1416d82d9059e295448d8a17025a12bc23f847d1fa214e41c78a4f145638342dbc35306aa33c22a0c67100b10e7e16d8a550a8212b416c891b059e285c096830b113212bc31d8635073e14dc7e98a050aea16dc0578a570c3a0c1417c842d131e288c527816f0e85150616d8a55095a3f147b48fc90aea295a1c9c635072615047eec1ef0629150625184ad0c7a18d42eb8541062a05b40e481e91fba014410882c31fbe13445068a291a32243a7efc99114a2247450c810b058e38827eec635095e12b42518fcb02da18f42eb8f8b1fb60e7c1c58f510b72334c5df4fdb91363eec48e820514320b1c7eccb71019e2efa7eac2cd021630527e5c6351f7f0c54513c1a3014d0e4e23f847d04320c3c7e58a271ac203941c98538944f0b3c16c82db0a82) (q (ReplayFast.packedGroup 6 0x86435f8b8317120dd45bc46bf81920a0435f86e50d72197c0f7833f0e3633cc623834900920392807c6450886078478dce650c4a3c6a806c6451fcb110c0f08fe488eb078423a85730c4a39a222ac4551b3d3196110828518c931461108c50a00f07640858ee19dc216f2432c0930216401a431c64d03ba024c2228dd70e221c4c3778d790e46385c70c8197032a400c1ab8865022605ac436842908a2218a174c2e9045940262f08e449eb716747934f138216402273ac44f0a1218143a8cf5b0ea11d5617b8305124639d449946d3859a2984535900b025a3e343698a9b0a1217843aa86451e25402e530828514d540263228575200f142422781970d2a1812802c10b0669400e32685090aea110c30250018c9a11e27cbcec31f2d3fee3658ffa9fff0b345298ffd8c8a28c45108a1508d217841428e5f825a397a7fccff9144a296450c85e1050a1924221812d1bae1c5438886cf1ff71b54156825705c53fe65918a1b141615d422185e11cc93fde6e884729feb0b343268fda9fe7042c0ef8335019e3fb27f8c0211fdf14ac1cd4e9d82160b343268e9d0e5932260ef810b19113fb60858aa7088e1c5438986851af2054c0dd8f609c0f111408580931c0e06627f5c42b07b211827f4c16f1fcf381c7b04fe59c76387a5cdc59d17353f8e21681b49fc315d45134fb582163ed27efc59d0616147c17b830515ae2c5c14285e10c8a18be3178f8c973717847618b9a9fb7078423c87131af2042c3968e210376033c0c74f2786163c9a7ecc8eb14a93f367e68a4e9faf0b4c2eb49d793ae2c8c4d74fd5941e2c8c51b4673807a0cfc02cc67300b127e67e9827314c627e45364fd3916a230c4fcc12d13f13f462ba86450d061a2439187451f9f17f431285bc9f9b23941398a969f97220413989a29f9319347e0c09302de37927ddc57514a53ece31a863d05b6175a7d5cfbb1f5309d413c88a8820b041444fc27504f2227a059c0b3114709d413c88a29f473e8c13c827714053e8e4538275112d08961128cc69ecb15e46d74cd399a6286278bc3050a313c4e2ba85fc804312a40104ef78c9210fc6eb4e9f9d3e0b8a6b7c1e11add3b5e194844b178d3a060978e809d3b06ec0c8466f825a3e32330c0590cde198274bc1dd1bb93a260968da78216369a740c33b0b360fc2733c1e11d2d393632784789c83193c2384da783b2369c0aa4de583ba376e2228dda9b93042c0cb4d7f8aea2bc2034c06903a9150601e85411dd535ee2ce82cb0b8135be3278fa908f1357616c89189aa7042c0b78d4f9c9a05520accd4f02b1334e096864f1c092ee66698bbf176a0dac5dc4d519cce103269ec6351fb934e62418f649a230b14514816d1d520b3c4878a2d16462832682c64d19e305646a785bc99db1c9469b8cc698ff0514161488d86aa223263ccc8718f20d3c63f4ce3850a222a66cc30b199b1674096806e970b2e1468283511a1d19f60f184790cfa034a663c4b71e2506d63b68428832f065c0d9819882b7170c3a2868902af056c0da81569913023419a4c7382de31b60898dbc98c7076c2238aa7066a1c5438980cf0d0a35e47404c618376064a62dc4471d3931461428c6297371d2c2fe4a27888e2a9c6a98e88869b1b3c7c64335888e2a9c6bd8198810f0d346bf826a8043008404383350c6a0c540e4816d1fba11fc31e84ad094608442eb82c3144e30a45cd80d1074214dc1174c29983e09e45be4be5881a102c1ec83fe866b021c010863517ca0c547ee81c903da128c7c586350c7a12b42eb8335173630a45be82050e8e0b34475ca9d04e623aa614c27904ea307c10288a9059a216260fcc1f059a0b2442d4c1f916e0b1c435433588fe11f431e82671dae0ba419a822e97372e6c5df823718d930165e0823d19dd2e6e11e823917352f960438a278c6a0c547ee8a26970f21c4085885896fb2df416682c912752df656282c712ed2dd66758b7106aa336a043c219010d2dae54f827311d914fe03a853e969f01e40524b45830e0bca581c50915e129e62ce8d510cd1232e0608ce28d3f1a7c26946658aea3c5c23c410f83c2043a0bbc5751605043e2ce847480d30744034826a81d32df45c3834f16f101be2ba8645016211a40ef85bd0e8a1cf434486f7038a3b0c34d815502b20e14074806f0bbe042c087805302ee19923b6c18702fa0c1a3a3c86904e624ba187c04d07f20d2a0fcc8cb04e629e2043c76d094612b416280210906120423f847d0c7618fc31a81f9168a0c3c0b682cf05b633c406c808709ca14e476a838f029607541798747157e2a5c5748ad7050a088462d8b4f06a631823a3c12b0c7618d45b583070c3a10b45ba897712061d1c4a44b7583c211cc38a868502aa042c4f98b23136d1d1e326874696d7025c0a1840a968b0b1431a83a10a6e05b416782db168a23944758b6b10d12d161398a9d14c624bc5a28a9696d722d4591c1e116452da60968e40968b078c591c59d025a193423c871513fb1a1436787411f1a055414e85bc8edb00840fc820f094612b425782c50c6a0b6c187816d059e1db42408cf101b2021c69e8275090611fc23e863b0c7e139429c8ed507160e3c0a582f303aa04ac4fe8b2309a22d1449089230a0e0a146664b4589a2192c0428275081610340a183f5012e0fac215842d168a268408585071869) (ReplayFast.packedGroup 6 0x3ba6096859d03b239d2744c579022602345cb413382661caa73ac1110af23b820dec63b0a3e06f40b58171070a245c1ab83b708552ec609681e1058e2ec2733c3b5084515ae192856b092138fe163888889cb14b42724415851e15b21f7c4630c76147c488890b10ae245418581330b3a078c05884790e061c5438883570e021a6c33583ef082a05ac1d28d898856245a6a6c2cf1b1208146a64e3b9cce346471f8fae9c471e1c2484e078faa12423e4c7c90921377e3e884909ba31f2c2484c4f83c204346e88db28edf0ec420645c39f6a244c08988f08b7f170c31085be8e1b1dbc24840e98c921c32010c0e91d8200823a8c5e10ea217f2601c2851d3d2af62ce8e7492d316747cb470d888611c2348c4430b1719342ba847108af1c5438987410e4616f43128da281d303a47748c030c7618d42c5861d08a210b401086910a5614b428f82f908ae256c4968969128e02dc1ac8dff1c460e1222bc0e9180618ec31a8ee90b160be47f88fdd0c3a115c228842d0e1a1a4428f8ea9059e23fe55e896d11fe3f244a24abd88c62af448288f5189e23da55ec1dd1579313e3268f5a81d300847f8869101d214ac296863b1266257c754897b12ea1934206840b1bbe11c438886ef1c2e38641ab8c4f12dd377e71384311f0a25ba601c54b00411c3634880e9004214ac296863b0c6a247c48489110a1e300c2c589190c3a10b42288457122e23c470c835903ba1bc437787090e22377c3864c038d2203a448f8913060a0be4478890d022605bc48c81dd08823f9a55ec4730e26024c6bc8f62946b01ec11749fb9cda3862348cff11d52381c4fd8481004214b42958ff11dd228d418282f90a9618ec31a858b0c3a1144601847f06c210b41168fdd058a0b3c148869113a226d44df8abd13c91a460ec810b1b921a4434686850e0e05540968aaf154a37fc55c4e0793f600842958ff11dd228d418282f90a9618ec31a858b0c3a11440f0842d08e6300c31a8fdd058a0b3c3898d790e221bbc6e48e07164627a470c89d29c0f26cc70c89ac980710b46018a311442291c62ecdff1c463862601c42d0c6a3f7416282cf162738ec57ec10b13222aee591897e946b27ec010852b01d23fc477486351fba300c51a82c50a5a120423f863b0816291457d82cf15862aec4f882f71f0a08b456d829106c22c3c55ec221050a0d6462e4abb825a0764049810b1d1205540b581710d022aec5874a4588160b1431d81e1148a3e141678a4d086211cc38886ef1c322bf45918ab2949b2c4c5918abc948b078416282cf1c0e26ee4fb8b23137528d631d851f0c7a29645298a350c9a078423c87150e221c043778e811c3237f470b8a45149a0ce41ab83af039f10ac0e783fe9c7707847fb8473037604b43898e1f12fd300e1628aed15e60b3c5918aac93f73fc475480210a5a3fc40748ee90a9627ec31a8fdd058a14ac240847f0c760b3c7f1830505f2162c148861d085a11441f1836118062a6453289a503c204b471d4c039f9e2a044d08a912016042c1ac8c029f9f07845918fcf13293f8e54d8aa11646299a7e7c0931d3927ee5018a0903c20c1417c897d13f611140858fe89dd33fc4725cea9081938ee0858ff69c3f35e47b04d258bfe314634a8192988f15d42be8a8895770ebc377842b06ae385a558ce3b1d7d258e28481e10da6379c2f08a6f05ee2dfc4d246d38aea40321b8cee9085503a67f8802101d217e4295852d0c7618d47ee8ea9059e0b141b886d312b624b44b989391e621914284859d0b7a17e43a2873f0dee1c8c70b8e190c0a0d5c7f189688da7008429680e91fe23aa41b886351fba0b1462384430a1219242fc852b0c7611c438a87110e261d0437787231a0e387c725895d0afa25b470b89630eda0d5c55d840a86e318d4010852d01d23fc47548fdd059e2ac4369850908fe1204295854b058a17e431d840b081a0dc457c8d250de235e462882f71ae627bc6e4c0931b913146560822d0522314456c4d259c2e38641ab8c4f16190dc628480210a5614b423f863b0c8a15d44328d250b3a16f43a2873d0e7e1bdc36586af0e463a44302825708720dc457b8f8513a10dc670b8371047d349631d8aaf136a0bdc7c2822d154a0d8455c8cf3844232061ac8c808da717e454c86d30c8a15d417b88651341313e3b68abb875e10aa558c0210a5a14ac7f880e91d5218d47ee82cf058a18ec205840d19e6199e0f08de70c4a19242848fe50cce11e438987230e221bbc38a86cf0bf2400c6278ab11576385c3b683af1a230d5c2154d078aea3f3a679c1e10c9214246f38fe50c4a078432484790e2a1b3c2ba8a65189f04b4158829d0e59311e49884430c9211c4389872320052e2636782b096ff024c8024b798aea403a074c0e91fe200842fc852d0c6a3f7475482cf058a281c48e8a51143219240f0812d1ff21cb417b810b13211afe3248e0481d3147c010852d0a5618d47f88fdd058a15d42a584dd0c8a16d42fc840d081603a42e187450e7e1c6437b8723095e083c35f842d1b1a11c43028d07189e280c518825b06d60e1235fc4ad1a5234941ba8d0681d30fb41e086351fba3444010854b09ba16d42fc852b0a7611fc23e8c471b1a0f7c10782190d7e2e245bc80e91df60dac5bf4c47895e0fb41e086351fba00842a5852b0a76083c256847f08fa)))) (q (q (ReplayFast.packedGroup 6 0x1c3408583ef0e1126060598635062a075c0e381e90d8214a42958527059a072432680210c76147c31e891514223f6c17c898513021c0c8008b2306ae1c444bf86d505820a0c2b58d690856262a508cfdb13252456326863b0a3e17e450089850e06162c1ab842d036a3a2a360c2cd0c9a22647ed898e87df10b421a86c0837b10340de82f7060a0b1432684630c76147c1f7891f121a0b3c2f0890b1cc2167448a8f271f0a245a1f7c305058a2de450841bd881a2aec326846301661394010891b10ae24243c388f10a56078c0578db7059e24441f783b1037a1c442228dd6837b0c3428f863d0dde37f40de83390cd604ac1ff4abb858a28dc1678aba946f19346dd4a11858a0b3c5918a1a889b11346924a018c8a28020a8c13b080902ce50880b302a218d47ee8ea9058a18ec28f8a37060a0bdc0a9816d1aba242c48e891f121a118c327859d0bc23c9c73089171f0a245251bc4e50166054431a8fdd1d52054c0b68d5d12162424478891d0c9e077451b891f05f224340b78479055f0a1438a87110d9e1b54157825705c128de2ba8c5a942302cc0a886351fba3aa4162851f14220c1417b815302da35744858913123e247448684630c9e0c2c2ce85790bc23e62508c0b302a218d47ee8ea914220be40b68d5d122623c448e8c7312192846162816d1aba23c448f891d0c9628060ee862082a3054475480b28c5f0784088843f1e7d054627280b30c6a3f741628151140e054c50c812d0c5e0c1417b8a59144a39cc32385e1050a3fec3a5860108862942317c1510c6a02cc0a98a1913223db452841518166139429d81510c6a0bdc182864b1fba0b1431781531422280c5298fbb14423a3c50a85e1050a04b42fe8ffb0e9518be31a80b303de0bdc1828fdd058a139431784870a76122c29c851f02a6164451b828f01f205e4237488f82161f0614281551cf63e32317c63501663f74162888f09ca008431d851f14021f0418282f70b1e0a443178a0714a2286452c8a250c9e07840968a138bc20a147308ffb14861c447c28ead149518be31a80b305ee0c147ee82c509ca147c325862f1423192c31a80b305ee0c147ee82c50c76282e0f0847916461c5450d8a0b0e8215d47c28f5d1421282e50d8a0b142615d42f084331cc91f06500863501663f74162888f0a7613940108151140e29444c88a19061a118c0f0812d02163ba417c8a2502de0a147e787c10ade3dbc36486c3038a1b2c12d82ac9f9f05bc21684511ec2292c3468fbd8daa39aa7b6c64f17613ba64c8810b14a2193c52c8dd3888e1c220a8c635016607bc7ee82c5111e13946e98a03131a28540ec812d02163ba417c8a2102de0a147c686d10d261a24768818f02a228c404280511f793ba6447863501663f746e9898d021628542ce812d03b2192c1628fbb1dc139a601881229c5b13bc28a4dd38c6a02cc7ee82c5157618d4059864b1fba36ee1628c6182162c862228708940318d40598fdd058a223c27280210a3e280418282f70b1a0a4451bca3714a228ec52c8a250afa17847344a378c9625a4317ca03144228545298fbb061a0a142f0812d0b3a2c84317496983c225a451e89ff143525a6231857508ea283c4b48a1e940318d40598fdd058a28045288a3b1322193c0834a018c9618d40598fdd058a223c50081e1146e261c4ff897e946f18d4059864b1fba0b140838fd4940328dc4c68ee9142927fe096859d1ce9225627c8ed4912736d42df488f8166221e31a81528f8306647b4470983b2375c38a87130d0a35e463081548c43111c2ba8f1a8c3b1c24390454386923a1a1cfcf7d1d0d0666277851682a70b3c7ee410783c2042c62784411b6606ec6dd40b389ca18ec31a851f0c7a05b408386211d360b6c0eb81c903d23e8c71680b30c9e11e438a87130e2e1a146bc87330332224c0978887020a0b043e08561051a3ecc18384c90216150c0a98501073e1874445842d1b7d221e272863502da041c3108e9b1f46193c0f48bb11c591f06272863502da041c0cc8893025e188474d81d71f460b6c059864f08f21c4437787150d0a07a471681c9004218ec31f863d058612fc3e0852f0216054c1cf8887111e02dc6e941998c4210040cc462189ca18d40b681071f563e8c31089fe8d8335b444a462189ca18d40b681070c423eac7d1864b059e1b02310c4e51f563e8c31a816d020e18844ffc89102091886272862103320ec4243853b091614e41c78e869127280413b88928c4313947d5864b0c6a05b40838fa31122041416786210d830c540f48e2d0d8207847ed810b112604bc396489185962c8a311c5331ed9188627286350a76008431d863f0c7a0b3c4488c7e8333139431a816d020e18f431086231d360b6c0eb81c903d23e8c3278e2d088204346d987150e261a146bc8f61033205bc4ff81bb189e054c067888b058e04147e4c28d058138b64be827710dd27fe27286350a7605b408386210c463e8c74d81e903ae008405989ff020a04b471683a10a6614bc3864e2d84ee015c6e7897c93ff14ec27286231d3618d416d81c9004218ec31f863d0586224625f87c10a5e0e823e0c70d092209dc3e046238c6a05b4206462193fe09dc44843f181620cec311838707e21bbc3108e2c9f2f19142b985bc9b9f110408684731b9e054a7c0c00d002e02a27adc3b51f01) (q (ReplayFast.packedGroup 6 0x26824cec5911339284e4d1859183d20b3c18a410d89ca062c509810d024a16441678579182d284e0ec8a850f9b2a2c32686208af719343e642b184722e7a082c2b109ca041405982750c6a3f7418282c505f215ec4d28a6f02a6288c532457b85621394082863502a63f741628305016609d42bd89a113ff2c8c4ca457b8c6a054c17c8fdd058a02cc13a857b0216192c590457b94c2402c50942b189ca041405982750c7618d428f82b10af62a622dcc44f0216024c6f742b389ca2a8405980211512311c2c882b28af73f740a98a65025a0b1455086470c5e2a242bd85b9134915ee32382f714de17847308a8f1f0a2a4c2bd8d311cd51b7653a86dd14e50ace15982f70f92322c11b8d9317cd1f2627c822c856704940888c388563139431a81051fba0b1432580b304ea0acc54d815314c2167409685750b7a1cf436582b120160bdc80389a0856718d40828fdd058a02cc13a81531fc6141436942a183c211d44ff8a66820b3eac7d182cd016609e413a82b3060a21c40f086350c7a224472681050e2a0b3c363831503920b04141810b05410ace059827504f222ac31a851f0f920b14159831503d221c23e4c0b304ea09e445581e10c961f247264a23850a284e085812d03b205543418a118d8a0a82505c63503d20c54162812d1fbd26063228980940b00441d8841493fb0ed475a49818aea21924b4c79f060a1e123b7c76f07fd245e2c1840c8b7307842228dd91b910ace282864f154e289c38b85b91f4d06560ee8dd70e2a1c4c3678d79056606ec0ca47cd989e06ec3e6491588a63d6a3e4c7130e461c543a087c88f9b04346de47c98a0a341a3d2c8b50596042c3d2841a855f0b2c15747a5916a04b42ba88ed060a0be44408fd302163b22386c12d0b3a27f221fd0010b363d021f8c42d07d5041e0f08649087e375c38a86c7022215f415340b3820e0b7408380b309ca00841f844419efa15ac1ff43f189c214a429585270a3e3aa474d8fb303ae11042c084011c461c346ef87c9122a1f3409783f088833a6c0f481c9038e3ecc75484070f4a37442208dde8f4b18f42bf855f060e0ffc6cd8f9306911106711870d122a124422087a4922b1f1c24847cd8f9a36da059c10705ba041c75480b31456245448d87d309ca281408380210c7a22640ef80af00ae3a6c16d81c903d2293c4c78463074214cc2978491080229040978917142e118c0ef82c702163fb404e8a5705f2288a48bca05061a050416182c11a5a288c085816f1e95245648b891492270cec4898478922f3aa40834915816628e448d810711323a6c0f48a4f131e28ac220c441021a077c02b84731b9e1c4c0dd8e1e922739b46fe4107820e244631a816c921304b47b782851ff61b0a34ac111083518762348dff0bc618720c9c1930d2a368a3c3cf7d07fd106e096859d1dc10fbe1ac81750bc635a420d83a505063dfa0dec4511ad9041e05984e5004218ec083891b12121e1c48e89190a5636dc3268911037a0c1417c88f1121a07740b78c6d122611146eb87110dde386470b891706ae114473341bd820e247c48c891d0c6a06f47ee82c50d21041e31a81bd1fba0b1405984e5020e281c52a8a51061a14ac23181e1146602dc1f78a19025a245452c830505f226446a98a24922b041c31a81bd1fba0b1452883ef143204b43178a3b0c9207842728a070c76147c1a6899105ee284c512462f8c9218ba1a6c6490216374a083c635037a3f7416280b309ca041c5278a030a560c345188469016e0fbc50a812d122a0c1417c898d144207640b78285069a1a2a48aca03061a18d47ee82c50a56294c3228a150b3a04b428f8fbb1ffa0bdc803898c820f06f41f786351fba1934162863b020e245418282f7141524565918b13088a25fa083c64d0a3e041c18282f712d1041e0f08fb50e5a04b4507810712fd1f563b68d6c8fa318d451b8fdc8d83193463043ef8c6a054c0de42af83c240046da83ee837b02cc27280210c6a18f420681bd140e29543ea889b123a294405785270a5614a46db81e30d820c540e481e913221f4450c891d058e0aba3e8ca33061a050416082830ad60a34512816f0a86290c09780cb1da2187c36d82e48d83294448e84e5140e18ec28f82c5059e286409682af060a0bdc52c8a250c9217841428e611ff6290c3888f851ebe292a157c91d143204b4528846315fa264404e8a2505f2318c52c41bd837a225c48c86c10c6a0c540f4898d039202cc527852b146211a40ef82cd02161f4450a812d0b3a0aba3e8c0b3149e14ac518846900421f446db85290a4e18f40a082c10ad60a34510809d025e150c51f46c189ca280c18680b3149e14ac48c851f059e1b0418282f71ffd1b061678a150b3a246409682c50166293c2958a3108d2077c4c6810b055f027451082f914a63eec3228ee0837b10340de82ae87df193471d42af8c6a0c540e481c703ae193405980210c76147c31e83ef1236215c3c385270a5614a46db89110e0611e415783570e220b2436a890b05820a0c2b5828d085624346b48916855f02cc48d852b1222139448480af0a52149c31a831503d223c40e481c703ae193423180210c76147c31e870308f224541ab8711123e0be4486816f055e242c1608e450ad6178c6c443ef8c6a0c540f481c70c9a02cc01082cd0d82149c294898110de) (ReplayFast.packedGroup 6 0x11a405b8305016609cc43f81d9061a0b3408582f90f922304110816f04c60b3c459812d050a071436d82e084c7008470a8bee8373098c35a82e0821f06340d983050166043413982cd0372043c5918872837307842958305016609cc31a851f0c7a0be4167831503920b0c0fe810f10f221d405b822104c61adc38c9000831b06cc18280b3021a09cc08284e50c6a06e47ee82c505f206344f68ad702a608840b78abf050a19bc75082e0854f118c65c8f72831b19340f0846305f218d47ee82c5060a147c44385430ad6167438686d90e2a375c216818d138208841428f270cde0b844f386d102d61c1409483a5075e3a8c4f0418d83c2193438687151bae10b4358812d0b3a118c186810b054e05542b786811ed21b2c2808e9104ae096c345818d047d15ae3268c61136d150e32681e10a8616740968e7513b2288c5684543936e15ec55a41b99f9a1934182888103b218d431e82cd02161c2421684350f4a23841678315038e072417c812902020b020d9c56b09ca04342a186950c6a3f7416280b30042221c2e882f70a5602cc31d81b915f62b0c5768adb0b3a04b411082850cde1b4436687050dae3a041718e6b05c22c1c30f8b0f03663e1473a8afe837313943e4852b0a4e0c3405980210c76147c3228575081a1f7c3e88db70372146c48a83610f9a16742de873d1d861a6c2ef8ad48fbf006424787fb101a0a5c2c78c648fa315d4322852b0a4e18ec6db851b122a0d843e6859d0e1a16f4379873d0d9619bc1428acf1c322b523e6caa5155e2ae4362c2210f991746162852b0a4e0c3431d83070ba22bb44f8884d15f62b0c0ec810b1b6e11a405b812d02aa1a0436586fd0cd619bc740816b02e20a0c5838b0f05e60edc71e842a8ba30c3432282c50a56147c2ba8981136a1ee44e8859d1b6e11a44e385bd0e8a1cf438286cb0d363a0433785df13be0a0c4f283b71d6a17447bf41938bbe10ec0b88192854f042c2de873f0d8a0a9a3e6c50919011a5605982730a56234423480210ef236dc47486450166147c1668575051a22cc2ce869505ee23041428ec30d860a8a34ac5750c8a219443f428d8c6a0b3c14687d08ad7150c059810d020a139401086351f9a38b40a98abf0ad60bdc50587c915ae08847478b1c8ad7041458b85750c8a02cc43289ec8a87150c086810509ca18d42b585270a5614a434a8fdd058a1f3418387df16f214a42958527004218ec20687e1164620023f0c64d03c2124448a8b2308f229344fd8ab28fbf1394082810d0a8615ac293852b0a52221c34a47cd89ca04142b585270a5614a434a86351fba0b14010863b05ee221c4dd847503c21f5459187a9135e1f3424847d58aea193478d47cd885a10cc4d98187076a109a34ac64d03c2118c0598273004218ec31a851f0f9a1f4416282cf0d2a22143c188c7117212442ce812d1e4e39d4471891511b11a5632681e108c609cc18681070aea1a5478d864d03c2118c21684330fbe1674386869d0bc222f43b987d5117d1f7e3b888af11621f567ad84908d2b21d443985e10b3a1a523e8c31503d20c1a3e6c64d03c2118c139830d0a3e0bdc442876910f212441668107016e0a3443d88730b3a04b438687150d3a1a2c6eb85df02d610b46b6887c8ad7193423186350ad63f74162815316f22c8c563456b816609cc18686350a3e220447682cd03d20bdc18a88c3059e17844fc8fad1169150e08687d1016609cc0828543059a02cc13980210af615aa146c6350c7a0b3c146831503920b022b5c64d03c2042c310870911b21e0c21684351b6e1f5447145438c9a078447682cd0c410436086830509ca1f344d082cd0216150c530812d05f2402c7c68a110d99150e27287cd020a2a5c295810d004214a429386350c7a150c0a988a68a872a0423483051342042c16682cf02820c540e482f9058229ac2b5809d025e150c54647cd821a0c14272810f059a27fc086830509ca043c08289a30a56266c01085290a4e193431d86350a3e18f40a9830510e23aac38182cf0e220d5c18a86d5038e072417c82c1132e0a0c2b58d690856267a150c3650845043e16686c0821b1394082810d021e0a8429586351fba0b1428f87df15362684540864505ee11a453583090bc21f34530900b1cbd1f7e272810d0c6a3f7416280b30f9a258c7f147cd910e0432150c6351fba0b1454b8b79153d043e31a810d1fba0414272810f03160b1427280b300420c1c3e681d905411f364c08a9a854319342bd87cd14021fb46db810b0e1210b421a89fd1529043e1628a97069a2a7a086c2cd020a1394010863b0a3e043408782a10fbe14ac3f087e7153626845408a611b6e191417b84690b3a24545358f2715211f867f189ff164618ec3ec8db7122a162c2198a5e8fbf2a5c4d18a9f14c6118c0f0864d05ee0c2c2ce8a6d0bc21a56386869c8543043c15080b28b23111c6ec8ea485430a844538a9b01163c4a150ca011fc5043e31a810f1426164401086350c7a1e9c6db82cf062a07247e48306821f043c0c580210c6a18f4167831503920c1c160828d1f2a07ea087ca9714022a7a086c10509ca147c086810f0a561f7c15088a7153629840ef86450ae61a52150c64d05411f7e45287df0fc22a2c52e8cd914fd043e54b8a9f150e043c531410d89ca18d4086899d059e0c540f489a708ea))) (q (ReplayFast.packedGroup 6 0x18fc133826900d1063631f87c9146a355a099c0070012031a024c0490691043625f820c820f077419a40918c6a05b40484105833602a2048c635026602cc08284e5020e054c0c680210a3e043418282f90f9206cc497892d11e6248c490864b08c605bc2ce82851e4e31b4495892908a202440cc8507088a33220d9c3050a3e09d449d8971120625242ce828508c61934110816f1e4e31b44b581b312c106364bb82751261043631a813301660414272810702a6147c08682f7031a24bc499892d1246248432585750a0a118c5cd418d861a09d449d897112f225242ce828508c6193411085e11d3d04360838635026602cc08284e502a63f74162810d125e24cc4968fe111e5043613a893b12e225e40868902820f041409984e5016618d40a98107060a0be40c6893d126224144a5897301261114110816f050a3a5c72782e083671114228809118bd063601081050c6a04cc0a9810705f202cc2728fdd058a0c140c6854b0042041431a813302a6041c17c840d060a02cc31d851f0c7a07ec0058f95051e160c2b68f69076a10b447f418d8a56147c31e895b125a1e5449c8901128e36dc110816f050a0b8436c86db0d9e1bdc1d68f8d1bfa259409583390edd041e31a802109ca04cc0a98fdd058a149c2958105016618ec0838799127a24c44ae897b1b6e25cc28d8509081a043448282f7122a252c3e4896d06c233ca086c4430a1219240ee8aa70126379c38986250d5e08fc12b8194820f18d4010813302a614ac08280b30c76147c206810705ee04344af879f12ea24fc4a684691b6e19342ce89151e4e25ba086c6351fba0b1434886451e6224e44a3859d0a121d42083c40d0c6a0084272813302a63f74162852b020a02cc31d851f020e257c3cf893312ea241c49f8959016e36dc3268e2703ba024c2ce89131f7211e47c38e931bca259c389834f12de05ac1d886ed1a220df2083c6351fba0b140838e270b15041e3228f3112022af449c4105820a0c140834105820e0a8408281330c6a3f740a9818d058a0be44f98ac514462b72083c2a103720c340828133016618ec31a851f1fba054c162810d05ee041c0d98b1516362b1456e846303c219242f0812d050a088473082e316121b6436d8f850d9e2c44156817504b60712083c63502663f7416282a1020a06cc58a8b1b020e2c02086c63502663f74162815305420414059810d163627cc562812d0b710a861508305016606e4295810d054218d417b84e50f92008409985271fba054c206851b0c76102c7c2836105660b143338a4485672c6457c8ad90d8a2c32150c40d0266008431a82a102a60be42a581fb001600347ca828f0b063dfc1ec8f688543149c09984e5004218d40f78fdd054208bc00481fa85430c1c099802108160a846c9821901c90a8629385290a5618ec31e81d103a602ec22082f2851b078416687d484c7042c0c941b9820a13940dc810d153906e627280b3004218ec2958527021a1fac5418db704c60c1417c89a514de0764085816f0126063c3468d790daa1c1c389828d1512160c1f78a9308a206e2146c1d9089611cc54c4263821a13940598aa112c62a620dec6490e1106e61da8dc5054104ce0598133037209cc13a886b10d2098c4338305037a2152131c1b9026602cc139827510d200843b38db710d60a3442a826310cd0a3643686450a562184234830d0a3e0bdc42e828d0bc2088442d859d1805098e09980b3037209cc435827510d206f629588610c76218a0dcc4e5026624c449688590166008413c892f03720c14479808b0c9a0be46f2816f124506e60f1893303721d5447941b983c614ac49380b10f1236dc31d851f01162a9c19a87110e261bbc6bc83851ec63a941ab892b02d610ac1da8113125104ce099810d016606e413988ef11ce19247b884430a12375c3898723037a220c17b8ebf118906f64738f7116fd06e62728105026604347ec88a909ca2a642728aa10c9214ac54180210fd636dc0ef8e5d0a4e02cc31d851f0a36110c2848dd70e221bbc1c28359152632244d28915056504ce08284e50166147c31e8305021a3f642958f71026626944548a830116042c72e84690372082c0e482f914de0c240b7818f0d1a1bbc3358387025e04b419c8a8f14ca355408083fe837322a42958a8308d20c144d2810b058a0b3c532812d013a0be45374133821a02cc13984e5020a3f6429588d3016e0c14441851f0c7a042c099820b03920be43e488c502de08841318c1f05860b040fe8283037104ce18288830216239c7b882c5059e22dc09684451fed043e08581d90c8a15d420d410d874a06cc08782f90c6a3f74162818d0a560c1408680b3004218ec31e8887037a26d43dc89d1138e26fc2ce82851b6e19bc36886cd0e0a1b5c0998e6b13be27940088917076e10520dec10b037a05bc2068a2302160764295851f0c7a1fec5578db70126063c6d3868d025604bc3778ab71bfa0ec419c83fe837b0764295830d154a2034567812d1b6e11a405b81550d0219ac0b5817115aa06f420643a58c9a07840d9810f05f218d47ee82c5031a0c140868021110e1b041d2811113ae2c8c2a143a5874a19340f0840d0a8604b43e045438a5618ec28f863d0f5226b44d58db71226160c50289b0874b2c8c4d4410f831a14ac0d980b3021a09cc272810f11a2) (q (ReplayFast.packedGroup 6 0xb14164831505ea071c0e48945126a0b04080842a85470bd44a141d7838218d404881bf0a5614ec31d851f0c7a241c4bd893312be193418680af1d561c0c0eb871106ae0b1416486d5062a0a8c49f41d78c9a1e6c3ce86350c76147c31e8eab0e061c441ab86d503ae24fc167831505470bd40e381c9129a0b0414181011ad210ac4b741d78c9a3aac38886ef070e1c543a0870308c616747d7869b0b7a12cc27585710aee11ec3928eeb06a6023433e41c18122096c42a886b10da193423b82f510b906f60de81d706e219340f08635012206fc295863b0a3e18f480087150e221b1c3a086ef066a0b342ba8b231cfe0a8c0588703070e0d5c19c81c1059e0c5417a81c703921f54160842d086604042148e8713b907060f090010e221bbc32687150e820b342ba8e7f13621f5423a8433135e07044d942a38aea39fc4d689cf059e355414182a286e3075c32681bd03c218d404881bf0a5618ec28f863d20020dc438889d50daa1c0c166835713760b3c18a82f5038e07244e282c1050604046b4842b13d50dc60eb864d037a0b347ed426985ea04020ebc1bd03c218d404881bf0a5618ec28f863d1cba09a43248ff3134a274c23c870303ae1c441ab82c5058e1b5418a89b905ea071c0e489c305820a0c0808d69085627a20ebc30d0a5618d47f989d30c9218ec28f870306ae0d644f481d7025a04bc4dc89e3059e37e40e3831483af078432484790e22118c317866b03ae276a134c09113ee0bd456f81e1011a11120e0c3af039d06f604881bf0a5614ec12d823505021ae432f81bd04d20cd44388879016e15d4166864d03c2147c31e900116461c5438888730e821bbc1678e7f0b7e0e1c19f82f5038109a629588ab110a235408580b7059a19340f0851f0c7a4004591872d0e2222e4095812f0dde0b3c16088dd070e0ce417a81c382023a1a0dec1e10c6a024412d863d110623bc2c1810b037a0b1460f831505ea072472181c2839f147c1c3838506720d5c0e741d782d60dc20dfc091060206fa0acc12f02b239fa0dfc25b012218ec31a863d037e0b3c18a82f50606075c0e381c905820a0c08082690af6199c31f864d0d82240c4a4847712f115ee2bd85b90c4209dc4fa89c113da15d42f08e65085a10cc21389e68c4326844d382cd0faa10b42198427133d16e673e89f28af716e4310810b1fea2b5c58b8ded032610b4213857a8c4309dc166810b0c422a6c53585751ea63aba310c2cd0c963f6a2dcc68d0216188456e85b91635188613b864f14de11dc550426984d2199c42a885d10da18fc2ba85e1088e3992134c621038609a4476833511c91886441888510fe0b343ea842d0866109c43e42698386192c166810b04d210b4213862111d2064c46f4621869a10d44714415918e0cd446042698e1223a46f688c083872314477858304d106fe12d80910a3e0bd418184150c4206fc345830b0b3a0b243148903129225e414285e10c8a070a314c2c904ee1a420dfc1bf0c5226dc5638335157d18a613b899514ce0cd453041bf8a3e0c2c165859d0c5a18a44fa89c10c8a0a142f0866f0d9a1b3c36b869d037e0b92314c2cb0c522c8c56b4629821604b416586288c5b0b2c13b862d16462682316c2770596043c09682cb14e2042c314c28502de027433786291e221b32310c6670c421adc562462183be188413b89f315ba2c6c08582850b7316e46f64621825a0b1c53789a515420a140858eaf013a1b643168b88882b147c60f8743082a21a442d885510ba21b4325830b0b3a0a142f081c39d5e1b6436b86cf0e42070c7c644158e86307c20a88730c4222ca3a4c5031d7d106e47488c110fe106c4534415825a1d0c2ce8c1f0e9221c444288750ed60a1420a4749821e0764096888f118d1d0e33388b71106231447781d902160a142c18dec8e5702c40578a808c3b10dc30e469191e624cc491869112411c1639e876a8da3078c8004445888a38220e0c64d08c640047108e0d0e22042c0e081bb10ea4024442462183c219343108b23117117ee39185fa8d8b024418089050c9211dc17a894a8d8309dc479892308ee24ca35bc27714c910fe326843e8d6b3bc473446b18aea16fa357c02900cd1a562ba857911b11a4e0f180548d2316743b5816f0bc20a143a4873c8a170764085850a8d1b2a6413b8b14883715d420d41978d26065a345c93b04ee2482333c977126209dc435463f925a25c413b88668c470c540e482c28ba3001c76645b9962a2c6c22389f28b07239c4778447110515ee46f8b0b04ee2a420e7c63b0c7a073a2b5c34f1dd5150e4da8ac304c62ae2272c03f1df111462238ab08883139c562441b8216178448444158bc23fec39e43ef894a144a12dc25b0c6a08647ee426383b2098a1dac21904220b0a1d6c3ad07690ede0f08d04876b35cc58c43ad9ae63d521d2c5031a4d0df61b68c20867712cc7414335859a2802171c46f07310b8625e8344856707243a142a18606024212dc09104b607dc6cb425b81222444205825b03ee0e6431e80bf071e03940e483ff0ede0c94311425b8122093412d4269821637b212dc0911222357c20585290a5618f40e980490ede0ffc19281f71b6d08fe2b98d02821b18ec31f8635021907162b08d9483730cec1c386f30dde1c043888f250e5506ce03a807303a9066e0b3831480d3) (ReplayFast.packedGroup 6 0x9fa1c5c54d07160e623a8c6330aa60e641c4839e835b0dec1bc80b519860f8c0d6470b86f202d437ac21319890f8e1bc80b506f60f8c66143dd9df60e241ee800700123b4c1a443df87be0cca102c20504e1070e0e18d548833095c78a419b83da066a0dbc46d1c3505d61ac85e302ea37fc20c870b036e1bd41c2474b861604b434744199bae38c420c474986d634ea3a1c273015e0352397c6470e911cb632d8fdc8c03182c300472b89320d546c04727847631ba33bc2770a46193c794805c888b076c33b43cd879a1112390c4f306cd1c2626d84df09211c167398a550a122c6a37bc48d0906144a379cdb70aa91bc606785b8837b0b24142859d0bc206f438246d58cb615520dec6cb0daa06f236dc4470eb516260e48314822304440f081548b0316242c08490830306140c04173805205ca36cc2cd021d1b5e7238ebc8303060400d46cd859629e2364c1d307fd1b1e0e8842a8d8b17a42154187830e37ea2f6c5ed0be21242361c08106cd1b0625d85a90921028601980a08453121428b417380f2006a036c6a700da08a40b9865c807300e425781fa8d6f169c320469d81063c22346c04f0d191a5e0058d8e808f011c106469198e231dc1a98b528d1b13141a443b3864a0ecc6e145dd85e21772336c52d1a9619b4136468b8aca0a422b3c567106a15e442945678afa15d441945638ace158c320467d8b5219042b383fe8ceb094c7e2466f97b22f841b48bcc8cdb030411845a38d7619d22adc55d0ab61902090c36d175d046608c81211b8516862d185a1092119ae1238dcc8ccf195c6e385a10afe175a332c6591fb918fe0ef872e80bb193c755405b87fa01341a5400180ba000402d462f8982190225cc4b909c50b8639d82710a6e0b820bdc11b022a370c0ea817b1c210d5e32583568c5b04e40b446298f8e006a2a1c543194232dc1ea8bf88c4318ec31885548c0318ec31885bd0aa90d8632583608b7b136426e80aa8b7300f429e849509660d4c77745838416072c6a540ed8c9e077479540eb81da03ac660457b96162c5c21d89ec8aef328c5d5836d1959012e07c804a84bf09d412f4417885e105a2b8c2cb0cdd00462d4801088ab17a422a44f78b6231fa253c4f71f3d0a1e18e8286871f0e3c7be43a79076210c1d38830886b129c01742a5886a0a946d545438a862ff41e78bf48a870f4c1e88ca68a730acc16142838c9e0a0a171cfa105660b8a285c4bd071e14e2275cb2b06aa2ed2272cb2f069e2cc223bc2570cd911d669a8db8888b302460b83c9181d0f361e683d5079633921e6ccdd079a3352038c03f03e201c434b44359b560f341ea8c9e8837002c77a4415882a2d845af834f16b91056654835306aa326a1cfc40d080a04ec1ff4387807a00ec61e42e783ba0b9a1b8c221173905460a8816885cf193c28382e686c339342688f2886af13442a34339985e0f2460e42e582e210d47b042a58eb22fda151c35117a10a8632782e6850736642394269881a0ecc205425b98a218020ebc4b709c9073e2ce82c90383193433241bf89ee0e2c1b0406f8c6a05b403741bd9f1a06ec172410183c60402037c091060201ba0c9cbc501fe1c9c1bd837719ed01be150806e820302346ed409d87ea051a037c1bf0a56096c04881bd00de25cc433890112b624b439581db08d20c3417a8975120218ec31a851f0c7a251c0b785e1013a24e416783151c8a071c0e4874b0582368c080842d084e3a1204ec5e10c8a167414287210dae3aba037c1bf037a075c295872b04d2027431a80910a3e18f40c989d113421edc3da830d038226d41678141062a0bd40e482c1020201bc3c389de80df0b342cd812f00dd0706166852b13a21ed43db851f1999064e0df81bd03ae14ac3958269013a0b340df81bd03ae09a4295872b013a19140ef86350122147c31e8193021615d477181c1059e0c5417a81c905820a0c08082a50d921b0c37b86d5070e3abc19c8e8715a507060df81bd03ae09a4295872b013a191404881df0326042c2ba8ee3021e150c55b81c1039e1bcc37886851af2142c067815683830ebc20641938c8a077c31a863b021615d4771819315ea2bdc0878aaf059e0c546aa82f5038e0a0c08081c1159d02760ef89ef013a042c048863b0c6a18f416282c7062a2b0417a81c703922b641608283020237b4216843b084e2c3204ec52b15f211a431a80910216077c31e82a3059e0c5417a81c915b20b040b785e1013a0a0c08082e5025e37b436d8b0508761bdc0e78b0c854714ac57c846902160244560812d013a0bd456c4269812214ac58c89f115f60b34234826902160b34561812d013a0bd456d426995f611a44f88635021618f41678141062a0bd40e48adb05820274080812f073e2c1a0ebc1bd0122096c47388e910fe1914166810b0aea07640c98ee311be236c0eb88b305ea106a0ebc1d9021618d431d82cf062a355417a81c70506040420a81c19bda10b421341bd837e02440de81c103ae1b1432486350a5618ec28f863d054623ec2ba8eab0e0609a43898357058a0b24391831511ea0bd40e381c911ee0b042f081010bfe10ac74242698aea02c4324851f1d561c5438887410dde3d743b5838711fa167419c88f5059e3a1c1348d548547192431a863b0a3e18f455387110dde15d423b8e63054602c41c283571402))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2660b857510950b9619183250db61e64180884b0f7a19240f084470216375c3898d7905ca36fc36446db8aea0b343ca83010f0a1b6c2f085df10291e463f5879110c606ec3f381bb0f120cd418087a68f23218c24784830b1e0c7c19284030f221fac322857503761f8c3f38e7f14021d143d383f18e3204741f884708f231e443f5c1bb0fd51e462478019059206ec42d87d88f17123c241848d09120c84192859b0b3a1e44743878a8117022c74948759d820e8a439c0bd040921c608e83ea90ab077421f445388a605f2410c321064a166c2ce88548cd71e0441480af0cd51b3626886cc902b0c8c19288148fe70c8419287f31d0e2082436c33d1cdd150e2ce854290d71ff426887f0906f0c84192859b0b3a1ec23fcc8371d0e1fe22fdc5fb0e2521a66498c9506d63262433cf57060d2196190832310c30e641d180bf817e0e52404c5e10bbe202a3fac841030e20323eac5210a4620943cd87e68f9b09dc0dd878905ba1faa3e0c397011a1de23aec3590eb91b26408818710891b162d382be8d07148c29088290cd71e6c3f5454390023a1c41f446986160c343ec444d886231721c1c6c90729096e19183250d8906ee3e0854310c207bc74d800d00322194091848f10c60bd414a879b09060c7c19083250b1e06ec41487bd10a620443cc830902de07640858d4d0ffe0a1473c82c7025a300421683eb08d2123c241858f0646159c61683831a9d06ee006801910ca048c43182f50376096c6a6824684b7159c24784830b1e0bd4190832504b6204c403878d0c8a044c16681d91dc61f34743880884b7123c00c82f5052a353412d87d50f3d096e0b781d90216301c14287f510021784322844c8377219443182f503761e143cf878d0bc215d436d87948377123c241858f001a00644328123063e0c941f5842d10c60bd416681bb1ac201446a6824702161f340ab816f0d0635e472842478f561efc0de87a883770b34006801910ca048c18f832507d610b443182f5010a19ac1238de30c7a06ec3df858b0f7106ee1668321064a07640858fc7025606ec09783ff101220fc41d85e10c8a140c12d486590c602f40b68df50c6a091c6f14863801a120c0fd48618a861f0417c8017060602f470586551fba08547c08d608a87150c3e047b5858e139a2a1c1e7091e120c00b848d063e0c94182886102fa0c0417b8e9b0462163c6e68de30f6a02441f585670a85218605e8017091a0c0475382f70462378c31a8fdd042a06bc6b0428383c60a0a42dc2f5052a216a42ec3010f79216e0f682d102721aac16048158f26061c3c6480386460c944018187102921563fd8e87107120c632684708fc307a474d47df8fbe212c327884e8fbf192c32688488fab06f43c547b58906123418f8323060206a43da4543863e0c8c1928543196232dc659841110591f462418017091a0034052851b0eb11f363f7878d1022043c40947b18f523a1c3d847c98606145a3e3c323064a3c3a3e0c79b07351ede4008b2310991ed628a81928f4b2f845c180cf196d1e760468ddc889b044c2be844c8f3714dc1908323018a0e523c3c321064614ac1ca476f8c720e7a212c3c707862cf20bec17d08491d6e2248437108d1d6618f832303251d560628d408ea30b4c2d382c1039235d226bc47d090e135c37944218c82108439346098c1e182432047278ac60ef2099c39102651c2e1e0840c8deb182c77246f1944206f450a44ab8982169425546eb88420faa35dc4ef09e21902355c63306291aa623f8edc8b0b177418886408aff15fc2c284908d43072c137462d858e299230ac74d1a89089e1208da0800708e412b84e91eee000c11344c384920a221b2c0bf01720d9225ccf8901511066296806e87c718541f7438b817a09c21b3c02d00cd092e27a824b1ed50d06059855483e307b431641ad99de1c9c5e0400586f202d41b98cbf000a0d040418c5903e206b45b38c8d06ce084461f41f1816a0de41c58cbd007e00f40f88c3e87170de405a8373197e0d0403e8081001e2c7c1c4802507360d1c61f838b07f200ec0ea80e316cd06b61bc80b5000a0e2c65e81ad19190e2e1bc80b506e632fc1a0808318b200140128c3f06ce32321a0c0b506f232341a08c3f06e632fc002827d18b213fc6a2838d071509f629e823d08321aa435d827c8717350c120822e86cf106412b86a90d423dda1a0c00506e60de405a8cbf004a32f464681ad03e308445b341ad803e1bc2002c0b506f2001437a8c3e81d713ec20f8366804b0e243464005816a0de40d68bff004a0dec6618373197e07c41c5807d071a0d741b28d45083a121462c80eb19820124035831d197a00fc00286ab06810e2e1bc80b503fa1d541c58c5906e632fc27f80831a863b6417a822e87170de405a838b197a323420c82570d521a84663438b816a0de41b98cbf07121d520d6c379016a331438581ac86bb01f41c683628683106464641ad816a0de458f837b19860dcc65f81ad083e0e2c2e98379016a0dec6618373197e30fc0d6841d083e0f8c58f87510eaa0e041c4838d06b60d7465e84b7007e1d641a086eb09861d6c25184b88eb702d41bc8c3f06f6330c1b98cbf1a96323420c8c591db208bc17d82fd08c11d661f684048eab0de405a8373197e35141cc839b18b214ec064823b191a095c20c86a90d76) (q (ReplayFast.packedGroup 6 0x6ec119820d00e202dc06584610202024c2b9848f0906163418f8323035e03bc0bacf511b6233e41b98bcc81df120c246817480e3346c6908d031a1a332c6428c4b0ab203bc195832d096e13b403841758602146a0b3c321064a3a1c05b84048203032c190832502ce3a1c41f8093016e20d40808847082e2132080c0cb016e20d405f87bf02fa0c8419281671d0e20fc2338101012606e41848175109a20ac326819682fb10b40be875a82cf032c05f87bf0202024c0dc830902ce05f4426842d08c619340ba882b032f11c4388869b0a4a06ec3f64175819602fc3df8323064a3c0405b83830809059e065884d0196211c4008093016e20d421788311f7a1c42080c323064a17642f18f01108d02fe05f85e10196062c05b817508be091c24784830b1a024c08080bf012619140b780b7105e077422885910a0202140b341018c8a0c7c19183250ae6346c6908d030bfe0db41e581970ea502fe06580b702ea091c18480930372211c2f1884d0c9a095415387110a3e1c1c6ff882b017e0402123c44f089620d20bac0cb016e0c8419285da8203005c006818b0146059c280816f0196024c05b8101105e21343bc844b0c8a15cc36b410182de19340ee810108a21e0a0b3c0b70196062c2308758819705d4192846b05ca032c0ba825b03a2071c05b8321064a0394206839f02ce1aaa065c1750f8e10b412d816b064a11ac184809308e61ee43b4864d03c6375c38e8247019621d43c240cb88c60c8419280cb0e961ec2239c473002e05d4006832508d6028c12d816b012602dc24780190906164c0938e8918da1de2239c17504b605ac04980b7105e1dd4326810088ab192c366444d87f616ca0bac09302ea210422a864d1f820c143d94371881e06ec3f2417582ea024c05b864d08620dc404980b7091e0064241831f001a0c94182845b0b26049c7b2440f83c61b4404787170a3a1d0a1b8c3030f963f0418287ae82eb05d405b882f03761f9c00b82df091a08cc21b848f09060c7c244800d18ba20941cb8779102e0c0c1948ddf014a023c1b841758746044c207830503761f7c226852102ea21043d98fc108ab0c0c3e7444d9092210c22687e888a70c84192859b0b3a1fe20bac453086205d2229c309012602dc410861d105d103e3ef8309012602dc40f8825104e208c2318417085e178c3f984710b3a1c6438f852303761f72089c0b706420c9405f863d073d024e05b832106460c94419884b08c6170421e80930226213c3ef86831c821c44389872308a62044397840e88a7044c05b8323064a061c22984590a89114e17f8092881f214c22a88450bc6167c34d41138642024c1928113108a0c8c7808639016e0e7a089c093016e103c79d8473072e133c414409388e602dc419845308b6211404983971052133440d40938f7a114c42281710126212c05b8833087a1f7c089819088a70c8c19281871022024c42587bd03ba02dc419843d1c11024e33587bd091e120c24684890126114a335c84b0f7a077423980b7106610f4190832510a6118477b85450e220e5c38388290eba21142edc76f084511ce42580b7106610f42478483002e0c7c00683250f02176c2c684730f7a028c230808d178e2f6c1e48be088e71e04239848d0906123c24483011c0d176e3c08473091a120c247848908a511ce42580b7106610f40f184730e2e147404787430fd5108e191832508563c0c21145c1861a1faa2cfc599073d151605b848f0906163442780b710660c7c19288530dee112428185439a3e34041e48d26899f206c05b8833099b0c7c191843706b20ca467a44538606381a201c65502d90fc63f880570ee10e0e1908323064a18e431d838285cb0c0c7c040b7816e120c006830303f502fe1908323017d09563268f72848f02c405787ad0f361e9a087c6551fb902de05b8853021e1e7c20582cd06420c9474387b683730c84192859b0a85043e05b8853091e120c2c7810f0592200422987d70906003411a81fa821f100c41f859b063e0c94426881d0c9a043c42a85c10f7e0fc43a2410f89a23b0442840b790c6043c20180b7037220f42cf84530ffd06e6201859b0b3a114c3fb40b790c61e44087840305ca192424784830b1e02dc36487450e32192418f832508e22a9c21683eb023a114c17a8246816f1e44087840305ca192441e881b04aa149405b81b884ab1e44087840305ca206c24784830b1e1b6c38b87330a3a1d9439e864908c60c5c41482550f0219ac0f184cd1d82213a266c6b3061a148c13b8d8b1d72361c34d8ec301aa2f2c27484cf099a176c34c425584aa0e5c432884f0a06147c03785448e7b218c3c8810f08060b94324848f0906163c388873d0d921b6e324831f064a11c4553842d10e21ef2364c5750ed616ec16282c903da082c4358453891e006442d42e5861a212c41c8821102e19142ba84670d920b9439e85bb09a2114a364c7d508a73b0442442e586460c9434d8ec30bbe1fd2087c86305ca043c3cc87950f161dac3a287190c8a28043c284530f2610cc238410f90c60b9424784830b1e043c42e86c903c20c043228019063e00341928123106e0fac3b5842d1e311b2608787b90602218a087c48f0906163c00680190316048c43182e5063e0c941f5842d069a042c0ec86c9059e1b6c08787fa8db71ffc73b82f51021) (ReplayFast.packedGroup 6 0x2bc13980d6803301c416980710b4e003404980190fa63684044401985ea0062049c1bb00e23aa4065809306420c94743801700e213843cb883b0fd21dec40c812f03be02bc139863f00ae19ea065c071046a19642d3800d1b42175a05fc013001a3aa4033401780e20b740388ea901a606ec06580bf002e123c0098483091a0c7c244800d06421e243cb80670a4603a47118303060210543cf87850f2a132422380ec81d3034c00b879700e23aa43b381bb0f1203a43c6844504be25a2074c0d3002e1e5c0388ea90ece06ec3c480af0a46032c17c82f70f3e19fc3c240d3858a01c432c8fdd019602fc009831f001a0c8476084e100ce1052065c017058a01c42da848f0026120c2468489001a06ec32c8fdd05ba1d9c03387890f9a09cc3cb8e2309c20bd410f80191a5d02fe00b878f01270b7403840898cae13842eb4017802e0b1404940178376022400b40b186aa31f2044c0b1003301c42478019052a1d4200bc0b1058a0b1c0098489041a00642478297002e1234119800d0292019c3f783f10ee21f6406580bf0cf235e43d4816f03be1d8c0a48019063e00341908323064a048c0858b351ca22ccc5a08b43167e2ce40c78223084a104401f8089050d032e241848d060a07a4400830104161f0c28a87fd044214145ac40bf815e077c0a48019001a1ea4091810b166a2ccc12b80d6816f169c16140b18906003417a81fa81271994038c0bf016e032c05880bf00e2024c05b848f09060c7c191832501a61634077845908c2061c4098573032e345c67c8db1079606ac61640d3816202fc04980b7091e120c18f83230b26034c2bc8cf881a70c0c05f80b10906123c05b859301de034c19480e881a708d4191832501fe345c1ea8c2701a62f4c1bc861b1a2903fe11a831f06460f241e58c2d01a6186c0ba40ef863e0c8c1928cf51a260f2468d40e98032004c00b800d0c51034e0d58f80816302fc05b80b1019710b408087c702f902c60388323064a02c40c3880d01960c94191818708d6096c05f816b00e209543d540cb864a02c405b83210bb502c605f8071012602dc2478483063e02c406988411006032c194858d08b208fc42340d381de02c405f8071016e034c4068817065203a407f82ff08b503fe40b8397002e0c7c00682ff0f72028c3e08ed681d302fc04980b7091e120c18f858d08b208fc42640d388ca03bc0588787015a0c841cb879b017e01c404980b7091e004c2418017091a122400683250c9a11c438887170a3a032c2c68459073e10142cc8e87041a11a43e880d3010a028c17d881310121dcc11987db0ae61a6c0f180d504b23212069c4650f360c7c19181b908261a6c65580d30ae60f243f6825d1885034e681836d17c1032e077878703a20c843cd80b7091e006400b848d064a032c2f582fd045e0bcc0b38292819703bc1cb879b00e2024c3b987db081e032a058c071016e044c05888051046034c049864d017e02dc2478483063e03fc2c6882b0ae6177c0748d0281ff01c440280bf012602dc247801909060c7c00683250b2615e417f81271b5d02c60388359101603fc17c809308a6193423887150e8203bc05f80b7091e120c192858d108e15cc7cb8d21058a1cb405840ff80e2202c05b80d3848e116a058c0930c9a11c438b851d0eee0dc43e780b103c601c440580ef017e02dc2478483002e0c7c006832305f61ecc051808d01fe034c5e3851100a20f242c687a4822721041ac882481df02fc0388093016e0c84191832501de203c0c3884308ca10dc3ef884903220e9c74387fd0616167423887110226104c34d851f10c9044e05f80ef064a0c8c038880f030e02dc421843702e2044c18f8cf5048f0bfc22c419181de21243ef80bf064a0c8c038880f030e210c21b80930af211c438a86fb07ae05c61948818822703bc42480ef064a0c8c038880f030e210c3dd8171017e10dc04980b7002e0c7c006864d1b66116c38886ef03761fa470c88270226028c3bd81b9011a2f1c1e5819082fb091c224817d0f7d06e618f8323064a344c67d836d17b5059e743840481df03bc241848d0372059c289831f017e0c9415280b7003200341828126837302dc24784830b25059e05f80930af20c7c1918cb119760dac65340ef81de0c942cc80b706420e7a077c07106460c9407781670372061c065425598da024a0dcc0ef016e120c246831f06460c14172845b0f92064a0b3c27503760be43ed4101887a10dc42040ef8126192c05f80b7091e120c19183250b1a1bdc07781870eb61164080884d08e21c543a081670a7a159c2dd4167863e0c942a141018ae60e92077c48f090602dc2c680930c9602fc038831f0646203440984430ae6140c68e8d091a4e03a422c85d90845032e18187c4817f02dc05f883500e20be440340bf816e01c440385f9064a0c8c0c38459091e120c05b85f90b1a0c941918071100e061c41684390ace059a038c071016e02fc04981010c8a123c24180cb0b1a159c41784430f5e0c7c0b381b904aa03bc6844255863e0c8c28081af02e906e62f0832301d2065c0d78db0832f0c8c0778d1c81d3110c1b585fb01d1059e241848d063e0c8c68d8d0306da0dac3378d2704a6146a038c101091e120c05b80cb0b1a0b7c04980190026005c2468317063e12241908323064a15cc2248167052e))) (q (ReplayFast.packedGroup 6 0x31a45a88c67064231aa136cc6f047233ba133c197017a378c22b8f9a83cb02c411c846a832f00b4108826d004207ea050c063087608d46a68525043e082410380a11d36071c0e5826f00420af40cb81e51b360c1a050c265046a00e4084809104de07440e580c1062a028431986310caa0c1c1798d63038a10943468169022e0e7a132cd3d1bc507960488531001a0af2031c23504ce0bdc031802d04220792031c23504ce1f8417b8305090600e42768da51a9a10ec6b0839d043e081c132842500c612e2241c4ad0d523d240fd439d846a099c17b84ed1ac2083c1ce4267846a1504133874d043e120c05e83a089731cec27c42678422099c1d1445199c2336c5b8832119d510966148c0508be1142133c267046a12e2189c0371b3a109400a83130bba0ca225ccd61006612e22a0c23505b60244107838b099d117e22f823d16e914e65c9823d186908c60198fa483cb07ec23f802103ca08c2276c4ed1b2d120e0168211090607ea1bec37d185514d65c78b9506d62e4222ccb8d047a3052229c45307a20f4c66e445399ae0f5467443cf879e304221dc235095207ec00484590876184429284530d420c52292c20f05b60244136445988b20be47a74521976a08dc633451598d608dc5de4507971a08dc5f74505854e0d2227fc5af0b5605aa267c74d07351146267857508a113e66a083a089d7133c2758451037a2b2c13c88ba89df06042144321807a1c6c6c086e304f20c82276c47f1ed510261f5840889d72aac13c88ac89c706dc20544d7802a051a267c8cd04f22bba266c3fb081512fe19482f3070616ca0bbc4bd02ee235c13c8b0082ef1a5413c8176897b15f42bc88ef04f22c6a25dc0091e9d1246177807f1e9d123e3058611065112362e585d506511226308851889070084138447587ee16ca239cb2b176a0d445db446d89ee102a235cb850b6e2ddc1a78b7a88d3008c24c854081631a4423480b116a911a61a7835116ad119e28d85e502d511960f885d688bf13ac5de44178846105c28d44538a6a114a22dc2bd0ad111662548f4688af00846c94199833209b20d2c6390c62175a0cfc1a5033e0752229c63d0c6a008404884ef1c5a00342eb4451919e09e4578444f828e0752225c4a50a36109e28786530032181c213444983e205f2125c2f90495111615b818282cb1274785415f82be05940ea42298452138a21dc2350a31109e196816a852f06042134223816e0b0c25d84e281f303e40ea41e5802a0a5a0c1c383052505fe0c1817f003505ee24e8ec682d3072c700413b82a60b3c7c586331b2e14e2031c13b03ca05ec37c816900c6088a12fca5b141a2ab412f8aa2878b0d6c2f886c707290f0e194804d071d00ae015842486730ce41e18c31079e306a1e1c3c3078a308a19cc339186510e603f81d4886f169c7eb4201886e080451544378a0e2c0a0e6c1d504461092026c1cd00990a9e0e682a68033073400c4067839a019a217c1cd0d1510960e686708847073435d4421839a108220fc1cd0e4d105e0e68608882707342c24411839a174a207c1cd0cf905ee0e6817a836707340d943f1839a158a1ebc1cd0ab5011e0e680468797073435b43c9839a3e3a1d3c1cd1ef10e960e68d5a870707342b240fb839a03ea1b8c1cd0ebd0d660e685e6831b07340c6432d839a12fa0bec1cd02f90cae0e68d668653073432041d5839a0752192c1cd0ac63f0a191c1cd009a0d22190c6631dd50c7e1218ed508fe364a18bc5571be10b5616b82d508150c2e48d8891142d0736797846d039a3a6c16c840a8613001c72a42ff8e2e147406a42fd800e3bca17dc41f0dd50b963248e0e85bf0dec65240d583c603520edc1db089e1e72026c04d1ef506c611181b0845f020c27f822e82732d3407241058c6e18d40ea8d2b027205c47c4820c80eb01d408242d183861a3427b42bd8c7a18d42eb42a7897a18ba006c00d0afd0a9600684d6852f003472d4287801a180212ec00d0e11096e006858082e700340b94259801a17b212ac00d0d81091e00686f2830300340c04119801a046211fc00d1af9088e0068e28844300342de4205801a199a0f8c00d0b4105ee006817a83db003423a41dd801a38aa0ddc00d1ecd06e60068eb0835700347084117801a045a0cbc00d17a902660068098832300346e3418f801a36da0c6c00d1b5105f60068d8481570034055413d801a04f20b8c00d1a69050e006814282df00342cb401b801a006a0b5c00d092103a67d488ea80d301a407441678a5a0812093c2d103e1048e0068dc28227191468341018c8a115a07fc2c90e1903be0ee8fec81db078474e40e989f20632069c3530ce5032e1658668810f042404340bf83960c52049c2bf057a18cc2c440718c0a187c30140678b8a173432040198a9615442ad401795da271c21d8ae480272e9c64e8379195d00360388ea91e0e004c05f87d300321ff400680cb002e019c3bd81df00ae19a4343851d012606ec3f440bf801a032c00c801700261ff409680670ef6015c42486bf06062142033cea900e1004e03882db037601c4270801900261224106821f00e200340a480be801b00640388013091200340dd820d05b63aa474d81ed0f2e019c270821e819720640658ec10f1d032e40c81bb0032004c244820d00e21384006814905b63aa4033821e8127) (q (ReplayFast.packedGroup 6 0x12c16e804b00c608fc74d81c9000e0b6c15d80dd04220d9c05b81f9058e0ac211fcea9009508de11a8e3481bb012c75480dc821b025c11f404b800e018c11a83a7021a012c03280e905b205b431986550852084469982b11e8a0b242ba84ad1809012e031804b01d20aec003810d073a0d9c16681f9800e01140fc8063046a00e41e8823683f3018c45181f8824f0b24490404b800e08441ce83a7021a3f743218051081613dc0258b7d024e2c542208976824f08d40038f45095a2df46028039021e018c0938d7f046e35641c48bb8824f2df411a8039045e2ee2025c007073a3f74108840b09ee190c028806304ea012c54c89310f6a2992025c00704220e7420584f7021a0e9c13a8299024e1344025429980c610244924127800e04341ce83a71fba18cc11a8f4501b6084420584f7095a11fc0488063086e0ba417b81270626134429c82f105320a7c667445781b60752178cbbd047a33aa151c4fd05e104361d3800700c600a4151806501d20b640b686330caa10a42ba810d05920ac41088d3283f3018c0fc42a3854603760038029046a034629f80d10d5e03741b84409800e0144031840914b6346453d43d58bea2d121d3c2351c6a001a11bc5210a2a0d3c5db823718d10e7610c8006869712247ee42a381be001a0d9c1230651043611a810d1e7a09b2086cd4700ee0bdc115404785460f2a010c1b3015100661eb8d64800f011c00c8063046a0d2c32b855500420b6c0c782bd0ac207ec10f80070ea204321a5c047003208d40f2c0910da9003e00784d6803308d400c80470a1a196c305850f0c2e0f5404883291d8211ac11a8091008e196c27141d1854e0d2c2d481908033011c32d8063046a152c0f282db046a018c023865b0a9607940e880191ac9079677281e483a302d411a845709523c3428d84f308ea0bdc16780470a963b0428083a700c60e6c1ca8ec503a20e742168147092609cc45688c9119a224442f4493924a124c53b4475846a3b94023865b0a960b3c22883290952146c245847488af08d477280470cb6152c1678451065212a428d848b0b663b041d3839b0a360fdc77f83f3078a117470a83ea84bf0e541cd41e5862a087c12f84a9038e07a478681e5060d114627883b38952146a178c2f104590e9e1d38047046a11421d3c04708ae0e5c03182350a023b141598fa10a963e6c2a883a70172130c22f803909520ecc0e8839d03f6146c2168417001613c415b82f30e5a3aa476082cf028e12e625c81039592040c55444b98926250449b81bd12ad124e36981e11d322b3215bc2b70305120e0a1840a88bf141437a834888af011c11a8451008e115c7d0823500c6152c2a884a903f6002400584c30e5a3aa476082cf0306117c305832909c611ae0c885ad0815117e1838ee5040f081c1794457846a011c76284518daa3aa40484447837a09e613c88c304e629b213cc27904ea2282023c047074510ee1668458886f08ac116800908fe07ea158c89f056110a65b5827904ea22aa023c047084b07bc17142bb8e8e09e413a885885230a4415d43d585b6119215dc74702163f2a158c8b504e6298a148c27904ea2e1a12fc21f09523b9a093c409024e2bbc4aa88911555049e13a892514b6224453d404b80960ac45f1404b846e08f46434047846a011c02582cf00663cf429f813b014e1a5c7e280a503d206a403c8dd51b2e0c540d98127090218c40a284290521079618a81c905460ca415d82f28277196421b404b808e018c11a81ef0066365c0a58153027611fc31886551daa012c04b813d0761012e0a580a9060e06cc02582f2808f3754023404d9cb215ea023c235008e31ec11a8033008e14fc7d280a70a3202940f482f70fc206cc6cb84eb08fa07941fc804c808f00cc11a81ef008e0c146cb847d0042106c05481b900f206cc1878e24808f07bc0198063046a14640a58d971d5211f423f8ed50762011c17b8097028601340f2825f15e22b2c55581bd15dd097e11a827504be29f453481bd14f50136026834a808f08d4019814b03de018c6cb847d008e087c16c83b101b20c4423f8ed500423aa428c841b01520c1c0c1807905e617d418781e5072a0f542128af115de26044aa442584ea1b7453e440994ee09d457443d5933209d44e44189876206cc0c443d1800e003c71b81fa856f0aec15b821e8767186c0e843b181c203640ea439d816208dc13743218a1a194c287860b09fe0ca2151c63905da0b02137c26f09ca0d54151418788c211741ec8186832b111c0ca4291877e1022137cbc317920d4c5964119860e11742fa8df9097d018e03181191b9a04241cd426787a20ce211cc33907aa36ba0e8c1cb03a23cda103c4f1035b17bc0b5414795da051c5794197836e16b40b5417792b20b1c556414792b22244556411980c614b411a86d50952046417c84bb03f5046629681190da9048e77f83eb07e6102a08cc4a91e19040e0de8aea818321dc467885f066a2332050c56d01f60ec40a3408787e20faa031c2350876018c0cb80a10072099c6a685250fc207a417b8305043e0244104820704de021c06081691852117c27540c1846a024413780c11e5a04640d58177185206b2043c235012209bc06081d303a200e40198f3d1b2e06a40918493090234e41488c29020609b40bb84bd0766021c0f284510472) (ReplayFast.packedGroup 6 0xc8e32885d6846b195411a4313860602cc24742fb845e0bd476c41578216055a178c41d07750bbe35483ee85cf1f24289427f8cb2169c13f42d38b4e108a12dc5cf04b50aee3288464856f0adc70e8bac856f0dac1b98ba4856704246d28754856301141c742a58b3a04b41db42918b8a173421183ee8513121c1df4121994e04846584281800e32aa12dc5c70846096a13fc2d30c4509ee1a7846884f3001c1734273800e0d02137c00704f509b6003827e8463090c11842678a5e0f12124c249092101b60f9806c820315d408040b3800e02ca123c65b0e7108e61e3826719f902c66338cd1016231020c5c4e10a22062a000c0010e59088e5b6837916e1040e11189ca8023040c57640018002093410d82db043208e416c840b0cb607bc0084239849e0002072c06102de050c07d83fe80230e5c00080e503ea07dc0dc8011048d088e4de89cd037a26aa0ebc07f046506de6d782390dfe0ce20cbcfeb08b90006000872c8233143c3298191015606da024c4e103160464024418b8ca63adc152845b06b2003208cc6530a1e14342138464812b243c04a8a288163095c0eb4095945a0abc506406381c6115a024ce35043d00061078000803b065c19440019d82086c1678219000200743298397016a0b6c12e81ef050e012405a86530a963c7430b861b0365007610c8001072e02d400e82db0cb607bc12e809500931b541a08529082a012403180e4812b0b6c05a854b1eb23b942548ec51e3a146c7868d9108a20ca47d084f30232048a00ec1e7043200046e08397016a0b6c32d82f704ba10dc00e86d5068214a41118414803b079c0c580b5000214ec0648ee509523b1411181fb04de1054058801d00d602542d1828084bb243c5168a0d112228a211ec60b065908de04b809b003508d62f48328845b110c48f40dd865210841f882fb01b908a600781d484470124191819d01c9085e1b8844e82bf16b42634117992632541b48c9681db0bcc183403180620f22074c4b50d3e3bf206ec4fb0bed01a627e822c80c70e3c1c9832280033aa476080011d8a08d40348001022e00cc0a583b101ba18843968d9709020b3c0318097090503760008033046a01a46e680dd022e052c75b80b501c20e5c79e8085000e194c1ac85551aee18ec7b483c3085a06bc20a872d059e0be40748d51085503a60af80e901da2b8453b8ac918ba2b92076c0ed035722444d5415f92a225044928c5d129d045e0008033046a13740fd40179cb2005a06ec0df0001018e20d886680033b04000850100d2001c11a80631f42152c2a785511e3e12a405a82890a3613c4211840b07ee16c420a81fb0032051c0058123056e10b417984b880c708dc000c069019214ec0038063072e02d41788eb70e9e057c0a48df50176045c10780dd02ca06ac000835518aa2e9411d8ca480033bb400041ab893212546524165800e1d5a08bcdf5017602e410f8e030d1a00dc08b81ab01ee0e7a0afc2f11d6e018c05a8fa10566001c0f7865b0daa039431d852707860d945f28caa81bb12c425a84b3069230f205ec00718a6326411d8ba280d308d405e80690952364a05ec069046a02f46b082b303de057a05ec23500d202f439682151b8213d411a8a35054612442a8854b01b902f603281eb1bea0acc05e815e80d301a46e0852d0e5a085c36a4069846a1cb416780691daa0c4c5ef848509160bbc22683b080d31cb40f7823505e21b540348219056503a65668a7b15ce3174571409197420014648400782ca03a40038091046a0b74114419985f2384a0b2c1650122001c109823501d212740cc816501223c7c0038213046a086c074849d047a0aec1148e9b0fc2072411182b106560a44163850682cb0244003823502ca03a6003854f012103062cc8f42816f030446440938cb63efa048c0070126084c3a6823d01220e82049c007043a03a4048823d046a024c16e82bb1d36072400384df05b61f841098e15016e0ac414882c708b103a6049800709be365a049c0070436024411e8235012605b432a84290c6218cc12e80e9000e128c1098e151bd61ab4158826d05ee111a136c007094608f421480e9046a07ec18385750592002460281c50d5237a2049c091047a0aec12e80e9046a001c25182131c2a09cc18282f7085210dc13c8575059a06f413682b1038a024a139c23d05760a4421d425d800e086c003821304e902460488007047a097410b84ce84bb024400382130b05021e1eb80868123001c10e8ec10122001c10d81e583d2082a048c0b5000e084c11a821b09c2137470a840b09ee024432d825d09b20e9c22c827303ca0e761fb81ad06520a1c1834273847a0e74085899904e621da1d3c23d183e09cc093c127059a18b2093c12712610e7611e885f04e62492195c235047a029a189c077112a104a0bec5c902f908f61898007047a08742124313800e0bc610d872c8533127c1eb858e8513185c30d860b036505760ae802084eb3e2c6cb425d800e08fe26e8d9680eb0ec4018807484531274114423d800e128c6cb41f98bde17cc12e41ad86520cac0d641e588e608f40e8ccdb16e20d44670415f8512124405c81d481a30344014853f02be01cc05240d180520342025c65303a20ca2003c04b074e001c11a8219005a368422d81e481bb0ca407184cd03a9018e10c872c8097)))) (q (q (ReplayFast.packedGroup 6 0x584059827306521324060418988860a3476088f082c3078c6eb87170a3a057605780d702a3015c4c140718886192443781e31bae1c4c391850302a201c42ba899082a3140c2218ea910de078c32c8d710bb2189c14180b302da0f2c16d88f112fe0b1c0a1866510dd050e09682e5130504e6326864914b103de25b803f01ed04de109821d000904d61a08398823f032c73d8570823b025408c40bb817604e208dc3e7024903c6326811a80eb00042128075006206a4078411b8c9e295208ac98d1232294436c8a1481ef3c8412b826f0d4501d610d807481c31d241ba8c9c813f18ac02a401d803a102a03bc0310002392203ac1d11d8a01d40e88dd5049a00cc01880d901c2027c1f580fb1d360b3c0a580770762025c05ec143013902a65178a0d037a287204ec031081501de5a6809d004101d603a81d11b2e12041268033035e0c1c0f782cf01b20d24054807707aa117203ac1d11baa01d46d68f69013e0fac06c80e101f60c1418882f9046a06241fa8324813f074407080311d36103203ac1d1085a06bc309860d03a200cc12680a9041e232c0a58d9708fe375404282c50062000407083b102563a6c167800f07f60ca428f80b30a16105412e80751f8e00c4000895504f2254a03ac8f901ee271a032c31b007a198201bcea9081a00c6032803702c2081c0eb8030806f00c40dd8037022a01d405e8137046d01d601881150236027c03a80bc813f00c404f80bc813313442df403180ca0b7416c820701b202640f5803102a1041652784d114a102660328099040e025c04d811d05b207b204cc099049a088a04cc099023e088c0f5815c8133019416c82231b7204d409b8099020905a6000834a820b0b64356816903d6088c01981fb04ea05b423e810484470194103c1eb03eb000417141db895e00ba0ebc0d9033907460008424837332ec648829d17f506ce0d5889a835b0e1c6c041ab800e2ecc52a40f38de22942047c08f01e5065e1168918818f283c51d8a3d037a287a039c073018d062e0cb8cb680d313c40348422816f18cc05b407b8466075c03d8228829f17440a740498316012204ac533012902860e980a0831303840c4417382e6247a0cbcbf9053a323a0c2c277149d05de0038a09113a09dc52b417394b2286c4488a5282cb001c4be8277131d024630a822e80fb024403e872081f303e4147415f8b3a04b4678414f9de205ca081c3f90815030e17080c3018a0d1a07bc1ab139503ce17f847081e339a435a80f101e60ec206ecb3716b60a745b240bd837237ca05bc635098d02561a1815e812718cc31c863d0039024627986c2811b059416382cd143100161238004811701ec21c406987ee0a9a002c005043d00261a18406800b138410f8005049e001404a800905ea090413a81f51f16082c0e581c9060611b426c8d4b0cb60c0400081270816153414c806907360234194825908ba02441ff808b072902461c48192811b102c0008c1f07ee09541f98267011a015c0d6818506f2065a046c45d1d0a02340d6818506f22dca046c0cf179e0d445e3408b84d203dc06e40698cb6153421782990002307c26c80690652096422e82b680d3102c1fb825507e60e6c133845d00d20eb41668e8480d3323c14d87a48013001418182f5060202542368001016e00440818177154e1c4c6bc808d03b6041c0858940800b087c26c8f8b0cb6160c10581e5038e00142a481fb0012002c261840b09ee04640c18207060d0016048820b038e3e2c70a81e50b06196c26c808b012a000420584f7012607ec60f81270016053c0b28057017a02cc0348437030a06b41bc8005011a2d24155897e835b2c9412b8b26817b02f4594837916c5065e5a4825716a506165a5825716b1059648582c912390246236854f000e024c7c5865b012a00040fd8c1f0016053c15b808f01223ec414d8bae80d3196c0d682f90c720a6403482f2829f15340c1406985f60a8c03481b28117087c2a7809509b2024c2a9854d0116243c1668a2c81173e2c04a8001000e102c2c1820b03ca38540e481cb030a05941ce840f02d60e6c1ca835b0116053c0cb8bfa8117217c4ab895312a2022c47c419797da08ec5c5418585f60a8c19483f704bd02f65ae814f17e9024e0008092812b087c2a780948163114c60483cf182d025600080951fde1b5204ac65b062a07a40e48001012a0c0c13a840b07363e2c5dc8185071211745f2835b04a9025632d83150396352c0f480010a76102c27b80a7073602f404a8bb91a9208bc1c4847303a2088c1bc80cf016102f600380bd045e21a203ec07d03a906161ac818506ee0de46734185977e0dd45dd406980d211740c38185045501a60c38069032d0d6666d8cd706f62ed2161c68d05850d2607c8292868b38e41ca434180020e6a161c4f7068a0ee426082c28673000405342a786520a9c2d942bf89fe0afa196c3811e45009e011802716750cae29182a085d7002c1df429581f20a5216fc3e108c107fe69b81fe856b192406641a7856a0bac0ea41a1834e06840ea419d834606740ea40a588fa372a051c0a30602029211cc0010a3106de0db833907a608e2137c6bd04dd05e629a837d06e60de460c40fd827a394c0ea817908b903e607e80f8856f0adc5d282df19410ade15b837506ee2eb215bccb506f22ea2009c2b70025) (q (ReplayFast.packedGroup 6 0x3e72001c053000602d4611804106da30b41278d6a8007000c5a38bfd016a308c0118c3706aa021c1288245172e2fc406781f300d611dc5f5836d06ee30b46198025184a00f406980650e560fb407383ab07820bc46184087895202d461180411d8a2e5c1b6851709e630b2020c041187204645cb80b5010d046608c8c2d008230e46ea836b184504666ea80411872000411f823117e213a40f98079186e12540018b470a76308c18c802306aa0dd46198111184a15ac01784b30e4a1ca41c0847b0cbe1b941b1833f065e10741d48c3082230e2409a40418082014e7628b968083093c0018b470002153c61b8bfd000e033c01c888d184500be24c833d1a7e15aa014c0790052053c0208171033d000e10e8c370006044410e8bfd025230dc017853d023100be02982110432000c10e8bfd025207dc0178c25008a0d9c06d82b104e2032461b8beb096a305c0978bf104ae09b449782c703fe1ae2097c241025100be10e8c37069e00bc6114129825e000c5fe8007043a30dc108812900620b740b681050c66195469983a10e9a05dc09884d1036504c652a8899142e078c0e741298422086460b812f17fa001c0948131123609fc1638a168263086410e8129025e000c5fe8c370a7a30e421a8c23069e309425583230a3104a61088219025e2ff410e8c370252305c5fe800712362954165846d142d04be001821d186e04460008ec106ce0114612834f0221000e5fe80030166001c10e812f145638d436a412f80062ff410e8c37025314f471a8c3880072ff41088beb000604661278c388007087461b84b5092a14f426987250d4e34dc0018bf104862e5c1bc811183b6308a043c3791845010e1c48ede802b13cc20e8f91037e00541de841f0902183c2a88ec680831abc76780410086067a00ec0b500390126024839a803b186c04383050039021e329816c803b153c00e854b00020e6c08e854b0a1e1434043808983e2102a043c511074a044200ec54b003a143c2868653011206442248119010e058c20540898ca608f200ec54b0a1a143c044865302da0a1c00e408983e2161c0444111891e0c1a053c1a9014d02a60548a2c814f0934053400f801e022a061c63308890126286850f0a96012404980c305f20aca057c0b5015d0386278846681af3c5c05340d59c7e215a066c6750c3608e203ac21900e903064498734815f086c09b40ab837203840c5407185863a1a036c1d30689017618e831680a700c41d1400d931a003403889908093194c19483a501560824336400d80da260c024898d003e264c324800d131e1ba438a87411d52264426882cd0d6101264c681e110de003400f89930c921ba438b851d00ae0304066400d80a62644024805d13120004437801f1326263400680af028625fa057c5690b4a195c16b84f705a6112c044405d931a007c4c9864903c211e438a8685000221bc02480af13050126029899109c2195c00682c712fe169c09d827f0ad2108c225401f803e014c4c8401f80ba007c4c68ea90b0e0124437813b131e25fc3278b691305014e029898c80bb19544c681e10992017406a89910c9a1cd438a87170e8214746bd897f02a63534437815d12f9035600684df09b605f202ec98d00ba2644754804910de263c0b289830c9e03066a68b6912fd01762648655131a0784006816111220b347ee897f087e21bc6a6898902ca355427b85b1044213741c1818c803f263400f804900a6264200fc0c110de26343d187a1131e193c02e87110e2e1c74359851d0e6603544bf8d4d12fa05942918d870cee014c00f40d5931a0304437898700ba1c54342812d058e0442066c97d02ca315a024c2db009103060a48e4a815f04bc31f400d815e003447840af818202bc4c889830166147c1ab87370e320334437805d1319033605980af1322147c4c183570e621d04268864b006223c46bd888712fd02be006806d85ba23c2006c98d001a2634059806d131e14ac066898480db0784059851f06c2260a006c0b3130602bc437806d00ae263c295800d130a0ad44c940af815e3aa44c840af8c6a05847ee406d83c2193c059851f0f461e8402e82a10e221c5c38e86b30a3a1ccc2a3801f12fa14dc4c2870306e638ba00fc49503c2118c18680af0e1e362c06a80d7007612d4274801f00d6015c26a87251a6e1974036877f02621a3a006c98d016614ac2938529130a03344c8800d09c23eca066c00110de19340a880cc81833b044c7407180a623c40188ec102da263c32a80711325014e0298161055e25fc6a68735059a03040b2886f021e264c080c4430201030639a87150e82014c0b082af12fe02cc326865b0312264c143832106521b542cc86e080a70584029898f00023b04105886f11e20abc0c481c703961cd44bf899302ce1c5c060897d0a3a10b421e8431015e0354166898713160ddc09483db1925014e02988f1006201c4201899280a7058415781e102c225fc6a6897d00a60cac4378503021e264a0b0c2d9059e23c4448897e8183100c478865511220b344bf81531a9a0b3c437897d00a6263c0608c970c363262029c7350e2e14740f080af01ae014c06a897f0e661c4437786b30e2a1c043268d870a4619dc1b9838504c2132c0fe820309ee1a944c486e710d9030632685010caa3b044788891059a25fc6a6828712fa) (ReplayFast.packedGroup 6 0xf6085810700a603ba00ac00714a2110c00a4037800e29440a482a9025a0b1c5d88079007a381400681e700ba07f4028827503e9000e3f08002802b078472687130dda079c00a805103ea140c04280fd1add00560f380010bf200ac28c81f50a062e0404b823701b2024a001c0b305b6196474d81c90bf20c1c023808d00ae3aa4003800d021605247f98a15058e19a401b80030d020c2473884010236005437e8b6d147e2dbc1a78df6811b3aa4003800d016617e40a48897069a03543a88659021a0c1a03ec001000e226c03e800d000e3fcc528407d800e000444d85f914a204e45b48a1900eb0b3c0f240498092001c0f282cf05ee02a2024cec1000e00345168a2f121e0cd4514401f800e012448e8a5100ea226c00f80af059e04a450c812d058a001c12e840d1c1e007409c4049803e02bc1628075000e0b3c094850100fa03fc3268eab0e2a1c4c3a08723022601240b9407d859e0b1403a8007112e09740038a150b3a2464065811f0d120a143a28a210ed60be40b9401f858a01d400382db059e0b6412e807700f2192c268801f112e285422a8918803f001c07f80070d26167448580c11d66286c085801e80f3226c5288a19123a03c45b44077949e0c2c52a407580ba043c03a80b3071607f4439803100023aa403b805d1fba190c003808d007a0abc746407781660e2c10880750062001c754891d0b3a000448d891f0c8e02cc1c581fd10e63584042808d037a243417b800d032a246203ac0b310e6001c03a8ea9143101d6059887300ba16d40038031011a242c0878a1b16f2285202cc05d049a016202ec0591e6a01d202cc21903a101562ba809880a7021402881f4803f0c1400f404d809a334c52a404d854a04bc50b403d94a2286407886e9025a2ec438a800d0d9e0ab4142803c8087013400b84d1075900de2e18125000500ae0288001043200dc003810f1fba1994319802b04023a3c03b81e10e0a0b3404f85091c1a224409583b5158d00ae10c8665006200dc003802b00c232642058da119760a7c14d8bfb1922084427b80f4806f3aa410c802b043a00040648037028628a45288a4f09a20b34675810f1b0500de018821d043200ac000810f1fba18cc01b891b123a243c0cb80e7123e13442ba8d231f6234a201bc10f000203c402881e108f21c4c3918037059a296452a80ef08861cbc006803d85ee289201bc00101e200c40f0847903de043c02f806100a2139c702840b025600dc160803b060e05fc14580b903a900ee0f781dd05ee11bc168403782e6040450c402b82d20b6c0008519060a036c01880e30056037c0b48037086a185c30d83eb1e9a048c1d783f5062601f4655403583c2193423c87150e0239bc342859b1bc20d4c02a402f812e04f40ce4029834e0a52013c1e70361008e1278e33036a0baa00ac1f90821000e001801507be302200ac023182a00542a78029171a000c1b68c0d0c3605ea00acc1317e6009c0118c1500762cec0148b8d0006033c1b68c0d09e60f8c00a872b007a00ba00ac0030046305419383c1002a0f32013c029171a008c60a803b167614ec5f980cf06da09ec0134029804630540668002804f302c0888c0c804703ac0118029004e2cec609835501621b8c3318bf3067600ba011c21300522cec1b58c0d006a0de45c6803300f22fa401180c9014500a61bc8b8d00060dac0148c0c806b0d44017c1111815000e05a8003171a30441bb8c088007000c6048c11006a0da460680431dbe13cc6058381005e04ec609402f80762cec1a88027005e016429d80c904a2035a01acc11000630241ba8c148007128460980351d762f5c00183db0ade305402981db1675014e607800300a6302c1ee809080a70d4c259803d00a6197c02e86df17de0e046a28091829a30341b78c1080a70d4c392833b17e500ee10e8c1317e6093c21a8c09007614ec1088be900a62e341b68c0d012204445f78c0b04ae034a029c001049e034201dc24f086a302428c8053171a0ddc30d8c10804700ec24d80231b0103ae1b58c0c8163126c197802380460f0400180b118120de41ba8b8d01d63042058c3310005008e2b7802307820cca011c3c118120f34058837906d62e340118c0c818315d40604067840a1434287848700ce0aea07fc88910ae078409682cb01fe1c540a7889d060a003408581550d021b2c17c8ce30ae1053e553800d05ee06f444540ff8c9a078407f4143912e00c448c40678c0e019a014c0df00520e3409a413b893a153c1734137858a0792044c0891f35016619e803d00b1027e1b084d1013d04c62808f38825f134406040d399da034a033c4a5031e019a05cc0b902dd04a620c86d4823300cc1218e94821b0bb41e540fd86aa0dfa075c1af0c320b7a073c0770062000472b40d3893215aa061c63d018501b631e806c819b094c066406b800201aa049c00b01f902260f3810c810f07747d0406b8efa02240358215021d01ae043806a811301ac6b0824b0ef9021e3a6813480d71df4181819880cb024c044404186ce087a011cecb083a122c1ae83bd1f0603ea001c0b51846000c61c849b00820de41b58375172e30b461984a700f23b6c0758b470222309401e802306a230dc20883a3019200c43858d808047000c61c80b5184601045fe80230a7a16e4196802e80a7037c06b40258712))) (q (q (ReplayFast.packedGroup 5 0x4400c83ad002e3a140218023005a00a41668c6a805b31141bc8b98805300c406480f704ae049c66f40239a1e31e407b8c4c803312b410c8ea9003e071435482bf0016001c19b80df043a00c400c8d011a16348c6418c49069e00f200cc031000200645ee803f177500661bc8c75188609f467f401181be002c19b8007056d003601281928017007c7548d8c800f001c000801f05dd001e000801f0521000e00c830500ae3d647728051095200e478e802903f6146c070818f00aa002c279855100060ca46cf800d077a0b6c16782f7036e0a04063400385b6014410c80570072006401183051dca000425480e11eb2063c0148551085a105c0fd800b018602bc09a80031d82146c279806d00aa3c7410782cf05ee06840568133082a097406e8011028e04842bb8649005a15f424b808f0359000e18282c5000e012424682cf05b20bdc0b9800301e6162c48e402380460b6416d8109018a015c00c81e905ee09240ea81030565012616d804880af0c0400c40559aca096c2ca4019849e0062029c2090e99008e1a080508033014c167803900a2152c2a882db00320b642548f1d1dca3d6409a851b084616cc211802302460fcc133845c80a70b6c16c8051003a1032028c05907450136032848e808f18d400a403f8a7a2df201ec03f096a3c8412b8d37044a1c941f68f3307c900ee0ba8179053e2ee201bc03100c60fd4203402d8a9615442a7853b1e3a38cc01c802d041e2fd40058ca316ba30ec24b80e90552060c14e8c8c805300a40578ec50da900a605a8ec5000214ac29682fd00e602cc0198b4f1f8a0ce40d186971e7a029c01b81fb090202ac0148292806f04dc08b403583920282011c48b00d1007e02c810e802b01647ee400d87d60fcc0114003800e005400f8575059a04bc0f080350c8a000c0a4800d01fe015c755804d03821c4c05781290c4a04c2006c335001a052416780750ec2102c20686311f0a0a342198a48803f00d400a82cd0aea19140018149000e225c0ef805702be056450a8a3f0b62051401b800d003e280c03a8184803f007c7db4037800e00d444b8057002a0b342ba86450006042c0ab815b1fa213240828501025100d600a82cd0aea19140018149000e17e401a800d03b20cd40858263022a3b8c52381ef00ba28fc3b68d51028a11bc03840358002005416680030292001c01b8a4f03c200d403b81c1148216640a2805d05ee050401d81c305a20e440444037802a0b342ba8645000e17e402a873f0e4604bc17b8a210bc2360c2fe40158006001c03e8a5514a2191c01b8a191a9a0b3c50381ab0a46226c0f781530c66050401e80150019) (ReplayFast.packedGroup 4 0x1640f7800901b200340038fdd021e18c40088d9300663e2c005814b0176003c010401184ca00240058118801f364c23e8033041a0c7c01782b901d900360f78007049a07d2005c09701b2067404d8ea9017900260e880079d520844003802b01be02d4004824f00250026088803101c6036c015800903ee102c00a82f50c6a03e4005840c801308640064007800e093c01540078056001c02f806101be036c071821d0062086410880b5001a04d4205840d012a0024012830f039a00ea004c0db00120844135806f03ee038c00a82f501f2002a006c4f70139002e3188633026a001c02f80db01c60874018800110c202dc072808106be018c01a816a8013017c03080db01c600c400480830d3a006c729813f1d52102a004c01f00d6017c03080df0012021c0c0845d016a064a004c0010012011c430400980c6002c09a801f000e038c01880b5061e040c1fc847d090a13140298009001a004403d800f1e0a061a008c2d50d8a0904174400d87d6090470a400b800e017c03080db01c60874018800101f605bc03f808b00160fd410b840b05aa0af40d2886109de016c1fe828880170f6401b40078422036c030822704d6017c00f8ea91b2a157c005855d052e12b410c81c50d520afc0528007066e037c10e8031000203241f48027001a)) (q (ReplayFast.packedGroup 2 0x1405f8394800b093c27983b2800300141088005015e011400080030aa2066c0204005800602bc10f824f09521cec1fb80050a36196c21140058006143c05a80090a56002c002804f1eea012a005c0090a56143c0018045015e007402580671eea04742024009816a144432980030d1a0014022845e800f) (ReplayFast.packedGroup 1 0x383a3026a14ac05786d51d8204d4000850d0a1e14ac0264001826a1544001852b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23897 : (runProg 6 (evenMask 217) (s23897,get4 s23897 0) p23897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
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
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h82 h84 h88 h90 h94 h96 h100 h102 h104 h108 h112
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s23897 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4468,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z940 u20 20),Z5321,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 Z2271 108),Z7098,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R Z3201 u30 30)⟩,⟨⟨(R u65 Z238 65),Z4765,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5484 u112 112),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u113 Z2527 113),Z7466,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3432⟩,⟨⟨(R u65 Z452 65),(R Z4917 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 (R u94 Z1540 94) 96),Z5850,(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨Z2753,Z7764,Z2753,Z2753⟩,Z3719⟩,⟨⟨(R u79 Z657 79),Z5076,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1977,Z6879,Z1977,Z1977⟩,Z2994,Z4044⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4628,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,(R Z5359 u112 112),Z1025,Z1025⟩,⟨Z2338,Z7135,Z2338,Z2338⟩,(R u63 Z3233 63)⟩,⟨⟨Z294,Z4801,Z294,Z294⟩,⟨(R (R u26 (R Z1309 u18 18) 26) u30 30),Z5508,(R (R u26 (R Z1309 u18 18) 26) u30 30),(R (R u26 (R Z1309 u18 18) 26) u30 30)⟩,⟨(R u113 Z2570 113),(R Z7527 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3500⟩,⟨⟨Z503,Z4953,Z503,Z503⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6447,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2814 63),Z7839,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3773⟩,⟨⟨(R u94 Z707 94),(R Z5098 u112 112),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z6946 u88 88),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,(R u127 Z3045 127),Z4125⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4696 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z5405,(R u94 (R u82 Z1107 82) 94),(R u94 (R u82 Z1107 82) 94)⟩,⟨Z2361,Z7333,Z2361,Z2361⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u79 Z340 79),(R Z4845 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1390 u95 95),(R Z5648 u112 112),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2634 113),Z7591,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3551⟩,⟨⟨(R u79 Z555 79),(R Z4992 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1791,Z6740,Z1791,Z1791⟩,Z2877,Z3860⟩,⟨⟨(R u15 Z735 15),Z5135,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2136,Z6981,Z2136,Z2136⟩,(R Z3096 u44 44),Z4256⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4743,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1154,(R Z5439 u112 112),Z1154,Z1154⟩,⟨(R (R Z2400 u102 102) u112 112),Z7420,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3319⟩,⟨⟨(R u104 Z394 104),Z4895,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1468 u30 30),(R (R Z5764 u100 100) u112 112),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u84 Z2691 84),Z7658,(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3632⟩,⟨⟨(R u108 Z601 108),Z5039,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1918 u102 102),(R Z6803 u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u113 Z2947 113),Z3886⟩,⟨⟨(R u15 Z765 15),Z5180,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 Z2174 108),Z7033,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u63 Z3128 63),Z4343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4492,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z950 84),Z5326,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R u108 Z2291 108) u112 112),Z7108,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,Z3211⟩,⟨⟨Z258,Z4786,Z258,Z258⟩,⟨(R u26 Z1242 26),Z5492,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u113 Z2532 113),Z7487,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3437⟩,⟨⟨(R u26 Z465 26),Z4937,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5860,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u38 Z2773 38),Z7768,(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3735⟩,⟨⟨Z669,Z5082,Z669,Z669⟩,⟨(R u104 Z2004 104),Z6883,(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3005,Z4064⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4644,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1048,(R (R Z5378 u100 100) u112 112),Z1048,Z1048⟩,⟨Z2345,Z7149,Z2345,Z2345⟩,(R u63 Z3239 63)⟩,⟨⟨(R Z298 u102 102),Z4811,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1341,(R (R Z5613 u100 100) u112 112),Z1341,Z1341⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z7536 u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3519⟩,⟨⟨(R Z511 u90 90),Z4959,(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R u38 Z1723 38),(R Z6717 u88 88),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u127 Z2837 127),Z7852,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3799⟩,⟨⟨(R u94 Z714 94),Z5115,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z2086,(R Z6955 u88 88),Z2086,Z2086⟩,(R u127 Z3056 127),Z4140⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4712 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 Z1111 94),Z5409,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R u38 Z2365 38),Z7393,(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u63 Z3267 63)⟩,⟨⟨Z353,(R (R Z4864 u100 100) u112 112),Z353,Z353⟩,⟨(R u26 Z1398 26),(R (R Z5668 u100 100) u112 112),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2647,Z7628,Z2647,Z2647⟩,Z3569⟩,⟨⟨Z565,Z4999,Z565,Z565⟩,⟨(R Z1814 u100 100),Z6769,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2886,Z3868⟩,⟨⟨(R u79 Z743 79),(R Z5154 u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2144,Z6998,Z2144,Z2144⟩,(R u108 Z3105 108),Z4284⟩⟩,⟨⟨⟨Z194,Z4748,Z194,Z194⟩,⟨Z1171,(R Z5444 u100 100),Z1171,Z1171⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7425,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3324⟩,⟨⟨(R u1 Z411 1),(R Z4900 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1478 94),(R (R Z5783 u100 100) u112 112),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2707 49),Z7684,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3649⟩,⟨⟨Z612,(R Z5047 u112 112),Z612,Z612⟩,⟨(R u38 Z1929 38),Z6815,(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R u113 Z2956 113),Z3980⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z5185,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u108 Z2178 108),Z7056,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u127 Z3153 127),Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4508,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 (R u82 Z999 82) 84),Z5346,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z2300,Z7114,Z2300,Z2300⟩,(R u94 Z3218 94)⟩,⟨⟨(R u38 Z265 38),Z4792,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5499 u112 112),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7499 u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3454⟩,⟨⟨(R u26 Z475 26),Z4944,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u96 (R u94 Z1645 94) 96),Z5866,(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨Z2794,Z7795,Z2794,Z2794⟩,Z3758⟩,⟨⟨Z693,Z5086,Z693,Z693⟩,⟨(R u104 Z2010 104),Z6893,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R Z3014 u90 90),Z4100⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4664,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1074 u81 81),(R Z5393 u112 112),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u38 Z2350 38),Z7162,(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z309 15),Z4833,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1364,Z5630,Z1364,Z1364⟩,⟨Z2594,(R Z7545 u88 88),Z2594,Z2594⟩,Z3530⟩,⟨⟨(R u15 Z524 15),Z4964,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6728,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u127 Z2847 127),Z3828⟩,⟨⟨Z719,Z5121,Z719,Z719⟩,⟨Z2112,Z6968,Z2112,Z2112⟩,(R u127 Z3063 127),Z4168⟩⟩,⟨⟨⟨Z141,Z4728,Z141,Z141⟩,⟨(R u82 Z1121 82),(R Z5413 u112 112),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2380,Z7397,Z2380,Z2380⟩,(R u127 Z3291 127)⟩,⟨⟨Z370,(R Z4879 u112 112),Z370,Z370⟩,⟨(R u96 Z1426 96),Z5690,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2664,Z7643,Z2664,Z2664⟩,Z3578⟩,⟨⟨Z586,(R Z5016 u100 100),Z586,Z586⟩,⟨Z1822,Z6781,Z1822,Z1822⟩,(R u104 Z2899 104),Z3876⟩,⟨⟨(R u79 Z748 79),(R Z5168 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2154,Z7006,Z2154,Z2154⟩,(R u108 Z3113 108),(R Z4300 u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4753,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5453,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R (R Z2475 u40 40) u44 44),Z7444,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3357⟩,⟨⟨(R u65 Z434 65),Z4905,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1482 94),(R Z5787 u100 100),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2731 113),Z7739,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3682⟩,⟨⟨(R u15 Z622 15),(R Z5051 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 Z1933 38),Z6827,(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u26 Z2969 26),Z4000⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5189 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2214 u44 44),Z7081,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3164 127),(R Z4432 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4580 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z5350,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z2319,Z7129,Z2319,Z2319⟩,(R u94 Z3222 94)⟩,⟨⟨Z276,Z4796,Z276,Z276⟩,⟨(R u26 Z1291 26),(R Z5504 u112 112),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u49 Z2544 49),(R Z7510 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3463⟩,⟨⟨Z492,(R Z4948 u112 112),Z492,Z492⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5871 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2803 u102 102),Z7813,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3762⟩,⟨⟨(R Z697 u30 30),(R Z5092 u100 100),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),Z6929,(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112)⟩,Z3018,Z4116⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4680 u112 112),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1080,Z5400,Z1080,Z1080⟩,⟨(R u38 Z2356 38),Z7172,(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z328 79),Z4837,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1381,(R Z5643 u112 112),Z1381,Z1381⟩,⟨(R u113 Z2621 113),(R Z7564 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3545⟩,⟨⟨(R u79 Z544 79),(R Z4987 u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1765,Z6735,Z1765,Z1765⟩,Z2855,Z3832⟩,⟨⟨(R u15 Z730 15),Z5125,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2125,Z6974,Z2125,Z2125⟩,Z3086,(R Z4176 u112 112)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4736,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1133,Z5417,Z1133,Z1133⟩,⟨(R (R Z2395 u102 102) u112 112),Z7413,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u104 Z383 104),Z4888,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z5703 u112 112),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u84 Z2680 84),Z7649,(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3593⟩,⟨⟨(R Z590 u44 44),(R Z5020 u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u38 Z1873 38),Z6791,(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u49 Z2932 49),Z3881⟩,⟨⟨(R u15 Z759 15),Z5175,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 Z2163 108),Z7015,(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3124,Z4320⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4760,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1198,(R Z5470 u100 100),Z1198,Z1198⟩,⟨(R (R Z2479 u40 40) u44 44),Z7451,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3393⟩,⟨⟨(R u65 Z446 65),(R Z4911 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5833 u112 112),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u113 Z2739 113),Z7747,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3703⟩,⟨⟨(R u79 Z645 79),Z5055,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u38 Z1943 38),Z6847,(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u26 Z2981 26),(R Z4036 u112 112)⟩,⟨⟨(R u84 (R u82 Z906 82) 84),Z5314,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R u108 Z2224 108),(R Z7091 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3177,Z4452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4476 u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z941 u20 20),(R Z5323 u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 Z2272 108),Z7099,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R Z3202 u30 30)⟩,⟨⟨(R u65 Z239 65),Z4766,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1235,Z5486,Z1235,Z1235⟩,⟨(R u113 Z2528 113),Z7484,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3433⟩,⟨⟨Z455,Z4918,Z455,Z455⟩,⟨(R u96 (R u94 Z1541 94) 96),Z5851,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u38 Z2767 38),Z7765,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3721⟩,⟨⟨(R u79 Z658 79),(R Z5078 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1990,Z6880,Z1990,Z1990⟩,Z2997,Z4048⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4632,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1037,Z5360,Z1037,Z1037⟩,⟨Z2342,Z7136,Z2342,Z2342⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z295 u102 102),(R Z4803 u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R u26 (R Z1310 u18 18) 26) u30 30),(R Z5588 u100 100),(R (R u26 (R Z1310 u18 18) 26) u30 30),(R (R u26 (R Z1310 u18 18) 26) u30 30)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z7528 u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3501⟩,⟨⟨(R Z506 u90 90),Z4954,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6707,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2815 63),Z7849,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3774⟩,⟨⟨(R u94 Z711 94),Z5099,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),(R Z6947 u88 88),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112)⟩,(R u127 Z3049 127),Z4127⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4700,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u82 Z1108 82),Z5406,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u38 Z2362 38),Z7358,(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3264⟩,⟨⟨(R u79 Z343 79),Z4846,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1392 u95 95),(R Z5649 u112 112),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2635 113),Z7593,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3563⟩,⟨⟨(R u79 Z556 79),Z4994,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1808,Z6742,Z1808,Z1808⟩,(R Z2880 u40 40),Z3861⟩,⟨⟨(R u15 Z737 15),Z5136,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2141,Z6992,Z2141,Z2141⟩,(R Z3097 u44 44),Z4264⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4744,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1155,Z5440,Z1155,Z1155⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7421,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3320⟩,⟨⟨(R u104 Z397 104),Z4897,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1469 u30 30),(R Z5766 u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2694 u100 100),Z7665,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3633⟩,⟨⟨(R u108 Z607 108),Z5040,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1919 u102 102),(R Z6804 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u113 Z2952 113),Z3922⟩,⟨⟨(R u15 Z767 15),Z5181,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 Z2175 108),Z7034,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u63 Z3140 63),Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4496,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z951 84),Z5340,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),Z7109,(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,(R u94 Z3212 94)⟩,⟨⟨Z261,Z4787,Z261,Z261⟩,⟨Z1273,Z5493,Z1273,Z1273⟩,⟨(R u113 Z2534 113),Z7488,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3445⟩,⟨⟨(R u26 Z471 26),Z4939,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5863 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2775,Z7792,Z2775,Z2775⟩,Z3738⟩,⟨⟨Z671,Z5083,Z671,Z671⟩,⟨(R u104 Z2006 104),(R Z6887 u88 88),(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z3008,Z4072⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4648,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1070 u81 81),(R Z5379 u100 100),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2347,Z7150,Z2347,Z2347⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z299 u102 102),Z4812,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1343,(R Z5614 u100 100),Z1343,Z1343⟩,⟨(R u113 Z2575 113),(R Z7542 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3524⟩,⟨⟨Z512,Z4961,Z512,Z512⟩,⟨(R u38 Z1729 38),Z6719,(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u127 Z2840 127),Z3800⟩,⟨⟨Z715,(R Z5117 u100 100),Z715,Z715⟩,⟨Z2087,(R Z6956 u88 88),Z2087,Z2087⟩,(R u127 Z3057 127),Z4144⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4716 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1112,Z5410,Z1112,Z1112⟩,⟨(R u38 Z2366 38),Z7394,(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u63 Z3269 63)⟩,⟨⟨Z356,(R Z4865 u100 100),Z356,Z356⟩,⟨Z1404,(R Z5669 u100 100),Z1404,Z1404⟩,⟨Z2652,Z7629,Z2652,Z2652⟩,Z3572⟩,⟨⟨Z567,Z5000,Z567,Z567⟩,⟨(R Z1815 u100 100),Z6777,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u104 Z2888 104),Z3873⟩,⟨⟨(R u79 Z744 79),(R Z5155 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2145,Z6999,Z2145,Z2145⟩,(R u108 Z3107 108),Z4288⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4749,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5450 u112 112),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7431,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3325⟩,⟨⟨(R u1 Z414 1),Z4901,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1479 94),(R (R Z5784 u100 100) u112 112),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2717 49),Z7685,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3651⟩,⟨⟨Z618,Z5048,Z618,Z618⟩,⟨(R u38 Z1930 38),Z6816,(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u113 Z2958 113),Z3985⟩,⟨⟨(R u79 Z789 79),Z5186,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2187,Z7067,Z2187,Z2187⟩,(R u127 Z3154 127),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4512,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z5347,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z2312,Z7115,Z2312,Z2312⟩,(R u94 Z3219 94)⟩,⟨⟨(R u38 Z267 38),Z4793,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5501,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2541,(R Z7502 u88 88),Z2541,Z2541⟩,Z3456⟩,⟨⟨(R u26 Z478 26),Z4945,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u96 (R u94 Z1648 94) 96),Z5868,(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,⟨(R Z2800 u102 102),Z7804,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3759⟩,⟨⟨(R Z694 u30 30),Z5087,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u104 Z2013 104),Z6898,(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R Z3015 u90 90),Z4104⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4668,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1075 u81 81),Z5395,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2351,Z7169,Z2351,Z2351⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z315 15),(R Z4834 u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1366,Z5631,Z1366,Z1366⟩,⟨(R u49 Z2597 49),(R Z7556 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3536⟩,⟨⟨(R u15 Z531 15),Z4965,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6732,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u127 Z2849 127),Z3829⟩,⟨⟨(R u15 Z726 15),Z5122,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2113,Z6969,Z2113,Z2113⟩,Z3068,Z4172⟩⟩,⟨⟨⟨Z146,Z4732,Z146,Z146⟩,⟨(R u94 Z1122 94),(R Z5414 u112 112),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2381,(R Z7399 u88 88),Z2381,Z2381⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z375 u40 40),Z4881,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u96 Z1427 96),(R Z5694 u112 112),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2670 u20 20),Z7644,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3579⟩,⟨⟨(R Z587 u44 44),(R (R Z5017 u100 100) u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1828,Z6783,Z1828,Z1828⟩,(R u104 Z2902 104),Z3878⟩,⟨⟨(R u79 Z751 79),Z5170,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2155,Z7010,Z2155,Z2155⟩,(R u108 Z3114 108),Z4304⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4755,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1185,(R Z5465 u100 100),Z1185,Z1185⟩,⟨(R (R Z2476 u40 40) u44 44),Z7445,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3359⟩,⟨⟨(R u65 Z437 65),Z4906,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1499 u95 95),(R Z5788 u100 100),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2732 113),Z7740,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3683⟩,⟨⟨(R u15 Z630 15),(R Z5052 u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u38 Z1934 38),Z6844,(R u38 Z1934 38),(R u38 Z1934 38)⟩,Z2977,Z4004⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5190,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 Z2218 108),(R Z7083 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u127 Z3165 127),Z4440⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4584 u100 100),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z5351,(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z2321,Z7131,Z2321,Z2321⟩,(R u94 Z3223 94)⟩,⟨⟨Z284,Z4797,Z284,Z284⟩,⟨(R u26 Z1292 26),(R Z5505 u112 112),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u49 Z2547 49),(R Z7522 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3465⟩,⟨⟨Z496,Z4949,Z496,Z496⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5872,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2804 u102 102),Z7814,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3763⟩,⟨⟨Z702,Z5094,Z702,Z702⟩,⟨(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),Z6934,(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112)⟩,(R u63 Z3024 63),Z4117⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4684,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1086,Z5401,Z1086,Z1086⟩,⟨Z2358,(R Z7310 u88 88),Z2358,Z2358⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z331 79),(R Z4839 u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1382,Z5645,Z1382,Z1382⟩,⟨(R u113 Z2622 113),(R Z7566 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3546⟩,⟨⟨(R u79 Z545 79),Z4988,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1770,Z6736,Z1770,Z1770⟩,Z2859,Z3854⟩,⟨⟨(R u15 Z731 15),Z5126,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2131,Z6978,Z2131,Z2131⟩,(R Z3092 u44 44),Z4180⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4738,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1135,(R Z5433 u100 100),Z1135,Z1135⟩,⟨(R (R Z2396 u102 102) u112 112),Z7414,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R u104 Z386 104),(R Z4890 u112 112),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5704 u112 112),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u84 Z2682 84),Z7650,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3595⟩,⟨⟨(R Z591 u44 44),(R Z5032 u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1911,(R Z6793 u88 88),Z1911,Z1911⟩,(R u113 Z2940 113),Z3882⟩,⟨⟨(R u15 Z760 15),Z5176,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 Z2164 108),Z7023,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u63 Z3125 63),Z4324⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4761,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5471 u100 100),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u49 Z2524 49),Z7452,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3394⟩,⟨⟨(R u65 Z447 65),Z4913,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1534 94),(R Z5834 u112 112),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u113 Z2743 113),Z7755,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3710⟩,⟨⟨(R u79 Z646 79),Z5056,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u38 Z1944 38),Z6854,(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u26 Z2983 26),Z4040⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u90 90),Z5315,(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R u108 Z2225 108),(R Z7093 u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3198,(R Z4456 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4484,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z948 84),Z5324,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z7104,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,(R Z3203 u30 30)⟩,⟨⟨Z247,Z4767,Z247,Z247⟩,⟨(R u26 Z1236 26),(R Z5490 u112 112),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u113 Z2530 113),Z7485,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3434⟩,⟨⟨Z459,Z4919,Z459,Z459⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z5858 u112 112),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨Z2768,Z7766,Z2768,Z2768⟩,Z3722⟩,⟨⟨(R u79 Z659 79),Z5080,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z2001 u40 40),Z6881,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3002,Z4052⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4636 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1045,Z5361,Z1045,Z1045⟩,⟨Z2343,Z7144,Z2343,Z2343⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z296 u102 102),Z4806,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R u26 Z1311 26) u30 30),(R Z5594 u112 112),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R u113 Z2572 113),(R Z7529 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3505⟩,⟨⟨(R Z508 u90 90),(R Z4956 u100 100),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6715,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2826 63),Z7850,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3793⟩,⟨⟨Z712,Z5100,Z712,Z712⟩,⟨Z2083,(R Z6949 u88 88),Z2083,Z2083⟩,(R u127 Z3050 127),Z4128⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4704,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u82 Z1109 82),Z5407,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u38 Z2363 38),Z7359,(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z346 79),Z4847,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1394,Z5650,Z1394,Z1394⟩,⟨(R u113 Z2636 113),Z7594,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3564⟩,⟨⟨(R u79 Z557 79),Z4997,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1812 u100 100),Z6745,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R Z2883 u40 40),Z3863⟩,⟨⟨(R u15 Z741 15),Z5137,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2142,Z6993,Z2142,Z2142⟩,(R u108 Z3100 108),Z4268⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4746,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1167,Z5441,Z1167,Z1167⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7422,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3321⟩,⟨⟨(R Z400 u88 88),(R Z4898 u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1470 u30 30),(R (R Z5779 u100 100) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2705 49),Z7677,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3639⟩,⟨⟨(R u108 Z609 108),(R Z5043 u112 112),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1920 u102 102),(R Z6805 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u113 Z2953 113),Z3966⟩,⟨⟨(R u79 Z785 79),(R Z5183 u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u108 Z2176 108),Z7035,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u127 Z3151 127),Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4500 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z969 u81 81),(R Z5342 u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),Z7110,(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,(R u94 Z3213 94)⟩,⟨⟨(R u38 Z262 38),(R Z4789 u100 100),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1274,(R Z5495 u112 112),Z1274,Z1274⟩,⟨(R u113 Z2535 113),(R Z7491 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3451⟩,⟨⟨Z472,Z4940,Z472,Z472⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5864 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2781,Z7793,Z2781,Z2781⟩,Z3739⟩,⟨⟨Z680,(R Z5084 u112 112),Z680,Z680⟩,⟨(R u104 Z2007 104),Z6889,(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3012,Z4076⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4656,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1071 u81 81),(R Z5380 u100 100),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2348,Z7151,Z2348,Z2348⟩,(R u63 Z3242 63)⟩,⟨⟨Z300,(R Z4828 u100 100),Z300,Z300⟩,⟨Z1362,(R Z5616 u100 100),Z1362,Z1362⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z7543 u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3525⟩,⟨⟨(R u15 Z518 15),(R Z4962 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u38 Z1730 38),Z6721,(R u38 Z1730 38),(R u38 Z1730 38)⟩,(R u127 Z2841 127),Z3817⟩,⟨⟨(R u94 Z716 94),Z5119,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2108,(R Z6957 u88 88),Z2108,Z2108⟩,(R u127 Z3061 127),Z4160⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4720 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u94 (R u82 Z1119 82) 94),Z5411,(R u94 (R u82 Z1119 82) 94),(R u94 (R u82 Z1119 82) 94)⟩,⟨Z2367,Z7395,Z2367,Z2367⟩,(R u63 Z3270 63)⟩,⟨⟨Z359,(R Z4866 u100 100),Z359,Z359⟩,⟨(R u26 Z1410 26),(R Z5670 u100 100),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2653,Z7630,Z2653,Z2653⟩,Z3574⟩,⟨⟨Z576,Z5001,Z576,Z576⟩,⟨Z1817,(R Z6779 u88 88),Z1817,Z1817⟩,(R u104 Z2891 104),Z3874⟩,⟨⟨(R u79 Z746 79),(R Z5156 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2146,Z7000,Z2146,Z2146⟩,(R u108 Z3109 108),Z4292⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4750,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5451,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7432,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3351⟩,⟨⟨(R u1 Z415 1),Z4902,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1480 94),(R (R Z5785 u100 100) u112 112),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2719 49),Z7686,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3672⟩,⟨⟨(R u15 Z619 15),Z5049,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u38 Z1931 38),Z6819,(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z2961,Z3987⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z5187 u112 112),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z2189,(R Z7068 u88 88),Z2189,Z2189⟩,(R u127 Z3162 127),Z4368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4572 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1004 84),(R Z5348 u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2315,Z7116,Z2315,Z2315⟩,Z3220⟩,⟨⟨Z268,Z4794,Z268,Z268⟩,⟨(R (R Z1286 u81 81) u90 90),Z5502,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u49 Z2542 49),(R Z7504 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3458⟩,⟨⟨Z486,Z4946,Z486,Z486⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5869 u112 112),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨Z2801,Z7806,Z2801,Z2801⟩,Z3760⟩,⟨⟨(R Z695 u30 30),Z5089,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2029,Z6899,Z2029,Z2029⟩,(R Z3016 u90 90),(R Z4108 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4672,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,Z5396,Z1076,Z1076⟩,⟨Z2352,Z7170,Z2352,Z2352⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z318 15),Z4835,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1370,Z5635,Z1370,Z1370⟩,⟨(R u49 Z2598 49),(R Z7562 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3538⟩,⟨⟨(R u79 Z539 79),Z4979,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6733,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u127 Z2850 127),Z3830⟩,⟨⟨(R u15 Z727 15),(R Z5123 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2115,Z6972,Z2115,Z2115⟩,Z3071,(R Z4173 u112 112)⟩⟩,⟨⟨⟨Z152,Z4733,Z152,Z152⟩,⟨Z1129,Z5415,Z1129,Z1129⟩,⟨Z2384,(R Z7401 u88 88),Z2384,Z2384⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R Z377 u40 40),Z4882,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u84 Z1428 84),(R Z5698 u112 112),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2671 u20 20),Z7646,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3589⟩,⟨⟨(R Z588 u44 44),(R Z5018 u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1834,Z6784,Z1834,Z1834⟩,(R Z2907 u88 88),Z3879⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5171,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2156,Z7012,Z2156,Z2156⟩,(R u108 Z3116 108),Z4308⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4756,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1186,(R Z5468 u100 100),Z1186,Z1186⟩,⟨(R Z2477 u44 44),Z7449,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3373⟩,⟨⟨(R u65 Z440 65),Z4908,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R u94 Z1528 94) 96),(R Z5824 u112 112),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u113 Z2733 113),Z7744,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3684⟩,⟨⟨(R u15 Z634 15),(R Z5053 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u38 Z1941 38),Z6845,(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R u26 Z2978 26),Z4024⟩,⟨⟨(R u84 (R u82 Z902 82) 84),Z5191,(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨(R u108 Z2219 108),(R Z7085 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 Z3166 127),Z4444⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4588 u100 100),Z35,Z35⟩,⟨(R u84 (R u82 Z1012 82) 84),(R Z5353 u100 100),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z2326,Z7133,Z2326,Z2326⟩,Z3224⟩,⟨⟨Z285,Z4798,Z285,Z285⟩,⟨(R u26 Z1298 26),Z5506,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2568 113),(R Z7523 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3467⟩,⟨⟨Z498,Z4950,Z498,Z498⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6343,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2805 u102 102),Z7817,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3764⟩,⟨⟨(R u94 Z705 94),Z5095,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6936,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,(R u63 Z3025 63),Z4119⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4688,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1092,Z5402,Z1092,Z1092⟩,⟨(R u38 Z2359 38),(R Z7311 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z334 79),Z4842,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1388 u95 95),Z5646,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2632 113),Z7588,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3547⟩,⟨⟨(R u79 Z550 79),Z4989,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1788,Z6738,Z1788,Z1788⟩,Z2872,Z3858⟩,⟨⟨(R u15 Z732 15),(R Z5128 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2134,Z6979,Z2134,Z2134⟩,(R Z3094 u44 44),Z4184⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4739,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1136,Z5436,Z1136,Z1136⟩,⟨(R (R Z2398 u102 102) u112 112),Z7415,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3317⟩,⟨⟨Z390,Z4893,Z390,Z390⟩,⟨(R u96 Z1439 96),Z5705,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u84 Z2686 84),Z7651,(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3613⟩,⟨⟨(R u108 Z595 108),Z5034,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1912,(R Z6796 u88 88),Z1912,Z1912⟩,(R u113 Z2943 113),Z3883⟩,⟨⟨(R u15 Z762 15),Z5178,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 Z2166 108),Z7031,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u63 Z3126 63),Z4340⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4763,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5472 u100 100),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u113 Z2525 113),Z7458,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3395⟩,⟨⟨(R u65 Z449 65),Z4915,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1535 94),Z5837,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2744 113),Z7758,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3716⟩,⟨⟨(R u79 Z648 79),Z5073,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R u38 Z1946 38) u40 40),Z6855,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,(R u26 Z2984 26),Z4041⟩,⟨⟨Z917,(R Z5317 u100 100),Z917,Z917⟩,⟨Z2230,(R Z7094 u88 88),Z2230,Z2230⟩,(R Z3199 u30 30),Z4460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4488,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z949 84),Z5325,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),Z7106,(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,Z3208⟩,⟨⟨(R u38 Z256 38),Z4784,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u26 Z1241 26),Z5491,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u113 Z2531 113),Z7486,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3436⟩,⟨⟨(R u26 Z462 26),Z4920,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z5859 u112 112),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u38 Z2769 38),Z7767,(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3733⟩,⟨⟨(R u79 Z660 79),Z5081,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z2002 u40 40),Z6882,(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3003,Z4060⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4640,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1046,Z5362,Z1046,Z1046⟩,⟨Z2344,Z7146,Z2344,Z2344⟩,(R u63 Z3238 63)⟩,⟨⟨(R Z297 u102 102),(R Z4809 u112 112),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R u26 (R Z1314 u18 18) 26) u30 30),Z5596,(R (R u26 (R Z1314 u18 18) 26) u30 30),(R (R u26 (R Z1314 u18 18) 26) u30 30)⟩,⟨(R u113 Z2573 113),(R Z7530 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3517⟩,⟨⟨(R Z510 u90 90),Z4958,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1712,Z6716,Z1712,Z1712⟩,⟨(R u127 Z2834 127),Z7851,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3794⟩,⟨⟨(R u94 Z713 94),Z5101,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z2084,(R Z6951 u88 88),Z2084,Z2084⟩,(R u127 Z3051 127),Z4132⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4708,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 Z1110 94),(R Z5408 u112 112),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2364,Z7361,Z2364,Z2364⟩,(R u63 Z3266 63)⟩,⟨⟨Z349,Z4848,Z349,Z349⟩,⟨(R u26 Z1397 26),Z5651,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2645,Z7603,Z2645,Z2645⟩,Z3566⟩,⟨⟨Z562,(R Z4998 u112 112),Z562,Z562⟩,⟨(R Z1813 u100 100),Z6747,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z2884 u40 40),Z3866⟩,⟨⟨(R u79 Z742 79),(R (R Z5153 u100 100) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2143,Z6997,Z2143,Z2143⟩,Z3101,(R Z4276 u100 100)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4747 u112 112),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1168,Z5442,Z1168,Z1168⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7424,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3323⟩,⟨⟨Z406,(R Z4899 u112 112),Z406,Z406⟩,⟨(R Z1471 u30 30),(R Z5781 u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2706 49),Z7683,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3642⟩,⟨⟨(R u108 Z611 108),Z5046,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1922 u102 102),Z6808,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u113 Z2955 113),Z3976⟩,⟨⟨(R u79 Z786 79),Z5184,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 Z2177 108),Z7036,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u127 Z3152 127),(R Z4356 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4504,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 (R u82 Z998 82) 84),Z5345,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z2295,Z7112,Z2295,Z2295⟩,Z3217⟩,⟨⟨(R u38 Z263 38),Z4791,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5497,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u113 Z2537 113),(R Z7497 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3452⟩,⟨⟨(R u26 Z473 26),(R Z4942 u100 100),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5865 u112 112),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2790,Z7794,Z2790,Z2790⟩,Z3756⟩,⟨⟨(R Z692 u30 30),Z5085,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u104 Z2009 104),Z6891,(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R Z3013 u90 90),(R Z4084 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4660 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1072 u81 81),(R Z5381 u100 100),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2349,Z7159,Z2349,Z2349⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z308 15),Z4831,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1363,(R Z5628 u112 112),Z1363,Z1363⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7544 u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3528⟩,⟨⟨(R u15 Z519 15),Z4963,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1736,Z6722,Z1736,Z1736⟩,(R u127 Z2846 127),Z3826⟩,⟨⟨(R u94 Z717 94),Z5120,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z2110,(R Z6958 u88 88),Z2110,Z2110⟩,(R u127 Z3062 127),Z4164⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4724,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 (R u82 Z1120 82) 94),(R Z5412 u112 112),(R u94 (R u82 Z1120 82) 94),(R u94 (R u82 Z1120 82) 94)⟩,⟨(R u38 Z2368 38),Z7396,(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u63 Z3272 63)⟩,⟨⟨Z365,(R Z4867 u100 100),Z365,Z365⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5683 u112 112),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2659,Z7631,Z2659,Z2659⟩,Z3575⟩,⟨⟨Z579,(R Z5013 u100 100),Z579,Z579⟩,⟨Z1821,Z6780,Z1821,Z1821⟩,(R u104 Z2897 104),Z3875⟩,⟨⟨(R u79 Z747 79),Z5166,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2153,Z7005,Z2153,Z2153⟩,Z3110,Z4296⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4752,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5452,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7433,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3352⟩,⟨⟨(R u1 Z426 1),Z4903,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1481 94),(R Z5786 u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2727 113),Z7687,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3680⟩,⟨⟨(R u15 Z621 15),Z5050,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u38 Z1932 38),Z6826,(R u38 Z1932 38),(R u38 Z1932 38)⟩,Z2965,Z3988⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z5188 u112 112),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z2212 u44 44),Z7070,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3163 127),Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4576 u100 100) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1005 84),Z5349,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2318,Z7117,Z2318,Z2318⟩,(R u94 Z3221 94)⟩,⟨⟨Z275,(R Z4795 u112 112),Z275,Z275⟩,⟨(R Z1287 u81 81),(R Z5503 u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u49 Z2543 49),(R Z7508 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3460⟩,⟨⟨Z489,Z4947,Z489,Z489⟩,⟨Z1659,(R Z5870 u112 112),Z1659,Z1659⟩,⟨(R Z2802 u102 102),Z7807,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3761⟩,⟨⟨(R Z696 u30 30),Z5090,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u104 Z2066 104),Z6900,(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R Z3017 u90 90),Z4112⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4676,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1079,(R Z5399 u112 112),Z1079,Z1079⟩,⟨(R u38 Z2353 38),Z7171,(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z320 15),Z4836,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1371,(R Z5639 u112 112),Z1371,Z1371⟩,⟨(R u49 Z2610 49),(R Z7563 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3542⟩,⟨⟨(R u79 Z543 79),(R Z4981 u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1762 u100 100),(R Z6734 u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u127 Z2852 127),Z3831⟩,⟨⟨(R u15 Z728 15),Z5124,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2121,Z6973,Z2121,Z2121⟩,Z3082,(R Z4175 u112 112)⟩⟩,⟨⟨⟨Z159,Z4735,Z159,Z159⟩,⟨Z1130,Z5416,Z1130,Z1130⟩,⟨Z2393,(R Z7408 u88 88),Z2393,Z2393⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z378 u40 40),Z4887,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u84 Z1429 84),(R Z5702 u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2678,Z7648,Z2678,Z2678⟩,Z3591⟩,⟨⟨(R Z589 u44 44),(R Z5019 u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1871,Z6790,Z1871,Z1871⟩,(R u49 Z2920 49),Z3880⟩,⟨⟨Z758,(R Z5174 u112 112),Z758,Z758⟩,⟨(R Z2157 u44 44),Z7014,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3119,Z4312⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4758 u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1192,(R (R Z5469 u100 100) u112 112),Z1192,Z1192⟩,⟨(R Z2478 u40 40),Z7450,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3392⟩,⟨⟨(R u65 Z441 65),Z4909,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z5828 u112 112),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u113 Z2738 113),Z7746,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3686⟩,⟨⟨Z643,Z5054,Z643,Z643⟩,⟨(R u38 Z1942 38),Z6846,(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R u26 Z2980 26),Z4032⟩,⟨⟨(R u84 (R u82 Z903 82) 84),Z5192,(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨(R u108 Z2223 108),(R Z7089 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3175,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4624,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1021 84) u88 88),Z5356,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2329,Z7134,Z2329,Z2329⟩,(R u63 Z3232 63)⟩,⟨⟨Z287,Z4800,Z287,Z287⟩,⟨(R u26 Z1304 26),Z5507,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u113 Z2569 113),(R Z7525 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3498⟩,⟨⟨Z500,Z4951,Z500,Z500⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6412,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2806,Z7838,Z2806,Z2806⟩,Z3765⟩,⟨⟨Z706,Z5097,Z706,Z706⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z6943,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,(R u63 Z3037 63),Z4120⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4692,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1101 u18 18) u30 30),(R Z5404 u112 112),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨Z2360,Z7322,Z2360,Z2360⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z335 79),Z4844,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1389 u95 95),(R Z5647 u112 112),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2633 113),Z7589,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3550⟩,⟨⟨(R u79 Z551 79),Z4990,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1789,Z6739,Z1789,Z1789⟩,Z2874,Z3859⟩,⟨⟨(R u15 Z734 15),(R Z5134 u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2135,Z6980,Z2135,Z2135⟩,(R Z3095 u44 44),Z4188⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z4741 u100 100),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1153,Z5438,Z1153,Z1153⟩,⟨(R Z2399 u102 102),Z7419,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3318⟩,⟨⟨(R u104 Z392 104),(R Z4894 u112 112),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1447,Z5707,Z1447,Z1447⟩,⟨(R u84 Z2688 84),Z7657,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3620⟩,⟨⟨(R u108 Z600 108),Z5035,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1913,(R Z6797 u88 88),Z1913,Z1913⟩,(R u113 Z2946 113),Z3885⟩,⟨⟨(R u15 Z763 15),(R Z5179 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 Z2173 108),Z7032,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u63 Z3127 63),Z4341⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4764 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1205 u20 20),Z5481,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u113 Z2526 113),Z7459,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3399⟩,⟨⟨(R u65 Z450 65),Z4916,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1536 94),(R Z5849 u112 112),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2745 113),Z7763,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3718⟩,⟨⟨(R u79 Z656 79),Z5075,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R u38 Z1950 38) u40 40),Z6862,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,Z2992,Z4043⟩,⟨⟨(R Z939 u20 20),Z5320,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2241,Z7097,Z2241,Z2241⟩,(R Z3200 u30 30),Z4464⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23897 ok23897)
