import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s24601 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 878307490117713936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 8043537106642709839900) (lf 22542605918217) (lf 22542605918217)) (node (lf 663561) (lf 738671709124853780) (lf 663561) (lf 663561)) (node (lf 7449731119) (lf 738671709728833556) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 136350381572148) (lf 11476885643) (lf 11476885643)) (node (lf 96218744414351) (lf 7896071247040891846696) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448465) (lf 882810542271004722) (lf 14027448465) (lf 14027448465)) (node (lf 16712130803) (lf 7305712384087305895972) (lf 16712130803) (lf 16712130803))) (node (node (lf 29138736029715) (lf 1134986279256260624) (lf 29138736029715) (lf 29138736029715)) (node (lf 101717107957927) (lf 927847081589604404) (lf 101717107957927) (lf 101717107957927)) (node (lf 991257) (lf 666607515668217864) (lf 991257) (lf 991257)) (node (lf 115457138689183988937637950) (lf 1062942977796407338) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 990879889489035404) (lf 927833887449874456) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 68723839311901) (lf 1135023662652096588) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990891) (lf 6789140486433576091660) (lf 1990891) (lf 1990891)) (node (lf 3260741) (lf 7748515317645549535288) (lf 3260741) (lf 3260741)))) (node (node (node (lf 872488965) (lf 113262784528408) (lf 872488965) (lf 872488965)) (node (lf 57727649128457) (lf 1134992876326256668) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634058124478159274122) (lf 860278799299035172) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 111225898279995991999184944) (lf 801722101559345172) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1140973575) (lf 105564055633984) (lf 1140973575) (lf 1140973575)) (node (lf 62125695688721) (lf 9150539916047970631720) (lf 62125695688721) (lf 62125695688721)) (node (lf 5704933445) (lf 891820484734795844) (lf 5704933445) (lf 5704933445)) (node (lf 136905775554745) (lf 7453367401470543560740) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 116558702747780) (lf 9297915697060171284496) (lf 116558702747780) (lf 116558702747780)) (node (lf 35737953558553) (lf 1135023662652096564) (lf 35737953558553) (lf 35737953558553)) (node (lf 1126020867820175514) (lf 747672311913824264) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3260675) (lf 108856349261872) (lf 3260675) (lf 3260675))) (node (node (lf 855771900466610318) (lf 113254932578328) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 96716463925156082222497824) (lf 9298276019115222040654) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6778560549) (lf 828739301008605196) (lf 6778560549) (lf 6778560549)) (node (lf 3293523) (lf 990899676335603772) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11074183301) (lf 954870333855924252) (lf 11074183301) (lf 11074183301)) (node (lf 102816082649227) (lf 963856087936237596) (lf 102816082649227) (lf 102816082649227)) (node (lf 59929625468997) (lf 1098983323445657636) (lf 59929625468997) (lf 59929625468997)) (node (lf 16443662515) (lf 7748515297854340235284) (lf 16443662515) (lf 16443662515))) (node (node (lf 82209907356971112272592904) (lf 116561319460940) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 92487031301390908245950482) (lf 1116988373152989230) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135043605) (lf 108858631249990) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250203) (lf 765703200144965670) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107144219) (lf 8855301925681393827856) (lf 6107144219) (lf 6107144219)) (node (lf 136902151184567) (lf 7822284280641524072506) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353243) (lf 7305739390291907379208) (lf 16980353243) (lf 16980353243)) (node (lf 3391773) (lf 108858631045168) (lf 3391773) (lf 3391773))) (node (node (lf 417827) (lf 927847081589604376) (lf 417827) (lf 417827)) (node (lf 5704884293) (lf 860278797419986952) (lf 5704884293) (lf 5704884293)) (node (lf 7584161833) (lf 8117396131735627300876) (lf 7584161833) (lf 7584161833)) (node (lf 3211625) (lf 1099008059235991612) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2751602697) (lf 107214061273134) (lf 2751602697) (lf 2751602697)) (node (lf 7315218445) (lf 8855220874082240544808) (lf 7315218445) (lf 7315218445)) (node (lf 936862535504150670) (lf 105015306240048) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 112434676557187076642734132) (lf 7305676355290286866468) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 936836693155233928) (lf 1135024766928781398) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64324987412517) (lf 8855392014166615818286) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 134148204068959) (lf 1761367) (lf 1761367)) (node (lf 139105067245789) (lf 1062942977795948586) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127537679366701088780) (lf 9298239956233342550032) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9224227823600260169882) (lf 9150539929242110165056) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14765654176) (lf 8707754990291166740488) (lf 14765654176) (lf 14765654176)) (node (lf 3195187) (lf 134148204068912) (lf 3195187) (lf 3195187))) (node (node (lf 30239321546759) (lf 981901273039798296) (lf 30239321546759) (lf 30239321546759)) (node (lf 581701) (lf 860268902083624972) (lf 581701) (lf 581701)) (node (lf 8389501035) (lf 8707745985290935238668) (lf 8389501035) (lf 8389501035)) (node (lf 3219847) (lf 1062957271447568452) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 1080971122617221136) (lf 1335429) (lf 1335429)) (node (lf 57727649128487) (lf 783712100559470620) (lf 57727649128487) (lf 57727649128487)) (node (lf 50033081294923) (lf 81370236190740) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194287) (lf 747678906030800916) (lf 16175194287) (lf 16175194287))) (node (node (lf 1946296333) (lf 878307492667850806) (lf 1946296333) (lf 1946296333)) (node (lf 1071961176664260774) (lf 9298023796645367906344) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438020456222141603906) (lf 101162049855544) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880279) (lf 828752495416639524) (lf 16577880279) (lf 16577880279))) (node (node (lf 46732801155093) (lf 702640711807500304) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669479) (lf 1080969471201902644) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 738665108900970504) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023663) (lf 97863514603568) (lf 2023663) (lf 2023663))) (node (node (lf 221199) (lf 1080956277062172696) (lf 221199) (lf 221199)) (node (lf 8389107741) (lf 1080983764853276748) (lf 8389107741) (lf 8389107741)) (node (lf 1990819) (lf 7453223273088327909388) (lf 1990819) (lf 1990819)) (node (lf 3260747) (lf 9002893914660080746552) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2483134469) (lf 119859854393368) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 9150404801462079504412) (lf 92919941079177) (lf 92919941079177)) (node (lf 51132458688581) (lf 105014366797860) (lf 51132458688581) (lf 51132458688581)) (node (lf 111225898279994892218925104) (lf 828743699323617300) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 5301723143) (lf 954868685058244672) (lf 5301723143) (lf 5301723143)) (node (lf 4362477585) (lf 9298122875837170237480) (lf 4362477585) (lf 4362477585)) (node (lf 51132995624981) (lf 945863686705791044) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712122552) (lf 7674737337554715590692) (lf 16712122552) (lf 16712122552))) (node (node (lf 12282159251) (lf 9150368766067990708240) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136281) (lf 1135043453861691444) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605909) (lf 828737101985349640) (lf 68725718605909) (lf 68725718605909)) (node (lf 3211529) (lf 6979813424) (lf 3211529) (lf 3211529))) (node (node (lf 4362346525) (lf 131948911951896) (lf 4362346525) (lf 4362346525)) (node (lf 96718788228421268019740704) (lf 9150666041026793046100) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16443547845) (lf 909804095509233676) (lf 16443547845) (lf 16443547845)) (node (lf 3473755) (lf 909835981346619452) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9597689991) (lf 1134996726765027356) (lf 9597689991) (lf 9597689991)) (node (lf 1053937981793255562) (lf 1134992876326453276) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 100344827939109294114947084) (lf 860288695038050342) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846315699) (lf 9002956945263654748180) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429036952849055752) (lf 131948912148547) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1089973376620322978) (lf 7822284274044454305838) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 117112149942421) (lf 945870277333106768) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727732084797) (lf 882796790993518630) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12550643867) (lf 954842291477512208) (lf 12550643867) (lf 12550643867)) (node (lf 1116998273120780456) (lf 954868679756578880) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 139103053766813) (lf 936823494652952584) (lf 139103053766813) (lf 139103053766813)) (node (lf 3490079) (lf 111057654333488) (lf 3490079) (lf 3490079))) (node (node (lf 1466531) (lf 1116998268757737496) (lf 1466531) (lf 1466531)) (node (lf 125357547602052) (lf 828737104602660872) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315742763) (lf 891789696731414540) (lf 7315742763) (lf 7315742763)) (node (lf 3441009) (lf 8707755023276515573828) (lf 3441009) (lf 3441009)))) (node (node (node (lf 92918464454789) (lf 981880387217866798) (lf 92918464454789) (lf 92918464454789)) (node (lf 4094042125) (lf 954855485616848936) (lf 4094042125) (lf 4094042125)) (node (lf 1712209) (lf 107758515421232) (lf 1712209) (lf 1712209)) (node (lf 139104933028069) (lf 801730896981262372) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570207763) (lf 1117024662070427760) (lf 5570207763) (lf 5570207763)) (node (lf 64325524332597) (lf 9298276001523035996206) (lf 64325524332597) (lf 64325524332597)) (node (lf 118211594469526) (lf 6272523563778688778248) (lf 118211594469526) (lf 118211594469526)) (node (lf 139105000128748) (lf 891806189405831210) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 85837127663781805736230924) (lf 819740897712504856) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723839311931) (lf 9150666030031676768320) (lf 68723839311931) (lf 68723839311931)) (node (lf 942183) (lf 936823496263729160) (lf 942183) (lf 942183)) (node (lf 3506487) (lf 1062947375842558002) (lf 3506487) (lf 3506487))) (node (node (lf 100617059377319) (lf 981902372551442456) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047094343) (lf 76972189679628) (lf 7047094343) (lf 7047094343)) (node (lf 8389501005) (lf 7674755338759085572108) (lf 8389501005) (lf 8389501005)) (node (lf 3473789) (lf 936857581124190278) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1335431) (lf 107214061027352) (lf 1335431) (lf 1335431)) (node (lf 31339370061861) (lf 819740897712701468) (lf 31339370061861) (lf 31339370061861)) (node (lf 99739700883462732043010058) (lf 882810540257738772) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 882786895388868628) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720907) (lf 864793393975787578) (lf 86321394720907) (lf 86321394720907)) (node (lf 3288719401) (lf 1116985074618302504) (lf 3288719401) (lf 3288719401)) (node (lf 133605092925651) (lf 111063492804668) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577650871) (lf 882795691481989156) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840616371454885892) (lf 9150287701274697891856) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653869361651925158) (lf 119852807847988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139083) (lf 7305649318299359805448) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067577) (lf 891813885987192880) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319067) (lf 864786790262095896) (lf 1319067) (lf 1319067)) (node (lf 516143) (lf 1135039055815114828) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 747674507178983436) (lf 7852597349) (lf 7852597349)) (node (lf 3359055) (lf 936849884542795832) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630814725) (lf 138549404860440) (lf 4630814725) (lf 4630814725)) (node (lf 101166412513444) (lf 9297996768450533867548) (lf 101166412513444) (lf 101166412513444)) (node (lf 51132458688525) (lf 909817291058266148) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175169744) (lf 9002839851673342902292) (lf 16175169744) (lf 16175169744))) (node (node (lf 11745239183) (lf 1080969474624847936) (lf 11745239183) (lf 11745239183)) (node (lf 62126769446953) (lf 9150666016837537234984) (lf 62126769446953) (lf 62126769446953)) (node (lf 6241820741) (lf 107759119622212) (lf 6241820741) (lf 6241820741)) (node (lf 8389615675) (lf 936838889426518052) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429905047) (lf 954842291477315600) (lf 14429905047) (lf 14429905047)) (node (lf 31339638497305) (lf 9150449851752004452406) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725718556749) (lf 936823494652854280) (lf 68725718556749) (lf 68725718556749)) (node (lf 3490065) (lf 909834881834975280) (lf 3490065) (lf 3490065))) (node (node (lf 10805813393) (lf 100060658843672) (lf 10805813393) (lf 10805813393)) (node (lf 565315) (lf 9150666042126304673878) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 76972793659404) (lf 7047274535) (lf 7047274535)) (node (lf 3244381) (lf 936859778536783932) (lf 3244381) (lf 3244381)))) (node (node (node (lf 11208351879) (lf 1116985077504344104) (lf 11208351879) (lf 11208351879)) (node (lf 4094042155) (lf 8855392004271011168284) (lf 4094042155) (lf 4094042155)) (node (lf 100948774286038799349235726) (lf 1062954526560845862) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727597867093) (lf 747687701318516772) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 88520417976457) (lf 1117005970372755534) (lf 88520417976457) (lf 88520417976457)) (node (lf 33538930286643) (lf 9298023799943902789678) (lf 33538930286643) (lf 33538930286643)) (node (lf 134705007206549) (lf 1062963868517261392) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329235005) (lf 828753597881057318) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627467) (lf 7896134284241535614992) (lf 12550627467) (lf 12550627467)) (node (lf 33539064487979) (lf 1116998268757835840) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053717661) (lf 7305793433487435923464) (lf 139103053717661) (lf 139103053717661)) (node (lf 3260709) (lf 114356189265968) (lf 3260709) (lf 3260709))) (node (node (lf 88255274414891845003001860) (lf 117653516156952) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5839118407) (lf 891787499385962504) (lf 5839118407) (lf 5839118407)) (node (lf 15906726091) (lf 76972793757708) (lf 15906726091) (lf 15906726091)) (node (lf 3539313) (lf 8707773037675025088580) (lf 3539313) (lf 3539313)))) (node (node (node (lf 92368641532038) (lf 1116999921649516590) (lf 92368641532038) (lf 92368641532038)) (node (lf 7315365925) (lf 7822239234749645635624) (lf 7315365925) (lf 7315365925)) (node (lf 7583965263) (lf 115455096930352) (lf 7583965263) (lf 7583965263)) (node (lf 9298276040563618513108) (lf 891802890870849572) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12013707411) (lf 756683904919994384) (lf 12013707411) (lf 12013707411)) (node (lf 33538661720085) (lf 963870381587218484) (lf 33538661720085) (lf 33538661720085)) (node (lf 712789) (lf 7231754255613330292744) (lf 712789) (lf 712789)) (node (lf 1056891) (lf 1098971775351881770) (lf 1056891) (lf 1056891))) (node (node (lf 88521223348365) (lf 1080949679992307736) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094124061) (lf 963883575726948428) (lf 4094124061) (lf 4094124061)) (node (lf 1925349) (lf 1062924286098735112) (lf 1925349) (lf 1925349)) (node (lf 3408193) (lf 936849882932019256) (lf 3408193) (lf 3408193))) (node (node (lf 127005875314855) (lf 1117012562409111576) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047012361) (lf 882782499154460684) (lf 7047012361) (lf 7047012361)) (node (lf 1135039063399416036) (lf 8707800028486463782924) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3383707) (lf 8707809069770579001418) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597579) (lf 105564055535640) (lf 1597579) (lf 1597579)) (node (lf 57728185999397) (lf 927827290380206108) (lf 57728185999397) (lf 57728185999397)) (node (lf 1053962173398212802) (lf 945860935041040404) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129722695729) (lf 990873288056373268) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 79174300680324) (lf 963877535123947578) (lf 79174300680324) (lf 79174300680324)) (node (lf 35737416622121) (lf 8855364989270316662824) (lf 35737416622121) (lf 35737416622121)) (node (lf 8929206032956583854226) (lf 120959097602108) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528306077753) (lf 90166933291044) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 954848892909928580) (lf 7822176171160722800656) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737953558581) (lf 963883575726948404) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003407855771) (lf 9002749773083725561864) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658034753) (lf 101162049536048) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269911) (lf 1135002771930857496) (lf 1269911) (lf 1269911)) (node (lf 1564847) (lf 8855392031758801862734) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 7231889365801174908940) (lf 7315693637) (lf 7315693637)) (node (lf 3539279) (lf 891820483057057852) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13221568645) (lf 837759151358033948) (lf 13221568645) (lf 13221568645)) (node (lf 101166412497032) (lf 9150449837458353291292) (lf 101166412497032) (lf 101166412497032)) (node (lf 44535388872717) (lf 990882084351082532) (lf 44535388872717) (lf 44535388872717)) (node (lf 7718199347) (lf 945837291111677972) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222791) (lf 1135014321366990912) (lf 11745222791) (lf 11745222791)) (node (lf 32439284441139) (lf 837765192095268910) (lf 32439284441139) (lf 32439284441139)) (node (lf 5704818709) (lf 909835982755938374) (lf 5704818709) (lf 5704818709)) (node (lf 16980599003) (lf 8707854084876131860516) (lf 16980599003) (lf 16980599003))) (node (node (lf 3825410057) (lf 864770298393133072) (lf 3825410057) (lf 3825410057)) (node (lf 66524816023593) (lf 8855392018564662329398) (lf 66524816023593) (lf 66524816023593)) (node (lf 12839492372788973043788) (lf 7305712368694143107080) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3326229) (lf 1062957271447273520) (lf 3326229) (lf 3326229))) (node (node (lf 1319057) (lf 864793387331960856) (lf 1319057) (lf 1319057)) (node (lf 1630403) (lf 860268901815189512) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 828739301277106188) (lf 16577781927) (lf 16577781927)) (node (lf 3514795) (lf 114356189265980) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 837765199141748782) (lf 13356032135) (lf 13356032135)) (node (lf 2885984269) (lf 9298275991627431346204) (lf 2885984269) (lf 2885984269)) (node (lf 131405666967755) (lf 105014769451050) (lf 131405666967755) (lf 131405666967755)) (node (lf 112434676557187077582389332) (lf 8707610890496253411364) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 720655664502898824) (lf 1117009268907638868) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33538661834789) (lf 1116988373153185838) (lf 33538661834789) (lf 33538661834789)) (node (lf 1098999269653364884) (lf 1062970465587028060) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 114852675792889672121417788) (lf 1062940778773151782) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537050976269) (lf 9298113855443775946768) (lf 33537050976269) (lf 33537050976269)) (node (lf 855786745484361882) (lf 8855365002464456196160) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 778319) (lf 882780300735184904) (lf 778319) (lf 778319)) (node (lf 3424553) (lf 120953259130928) (lf 3424553) (lf 3424553))) (node (node (lf 1026913085091496068) (lf 138546787221528) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1035941177349128326) (lf 990866691188293640) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250187) (lf 7453367388276404027404) (lf 16846250187) (lf 16846250187)) (node (lf 3252619) (lf 9002956971651933814852) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10403029131) (lf 105564055535668) (lf 10403029131) (lf 10403029131)) (node (lf 26941189349415) (lf 9297996775047603634216) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436448785) (lf 129749620613168) (lf 5436448785) (lf 5436448785)) (node (lf 1135041812513980628) (lf 1062939679261065252) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12013756563) (lf 79169937670160) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 954865381221548084) (lf 1499191) (lf 1499191)) (node (lf 8120885273) (lf 630578721601978376) (lf 8120885273) (lf 8120885273)) (node (lf 1007727) (lf 7674737340853250474026) (lf 1007727) (lf 1007727))) (node (node (lf 8117288054694580748428) (lf 92362466721816) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738221977629) (lf 963886874261880908) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925351) (lf 6789068428839538032652) (lf 1925351) (lf 1925351)) (node (lf 3522881) (lf 1098979471933276216) (lf 3522881) (lf 3522881))) (node (node (lf 8486322024707295297670) (lf 7084306414808068325404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 860229) (lf 76972794044428) (lf 860229) (lf 860229)) (node (lf 138554573168868) (lf 738671705970737172) (lf 138554573168868) (lf 138554573168868)) (node (lf 107212047581200) (lf 1062970465587101788) (lf 107212047581200) (lf 107212047581200)))))) (node (node (node (node (node (lf 1106053) (lf 954870333050617872) (lf 1106053) (lf 1106053)) (node (lf 57727112241189) (lf 8855193845887406506012) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047094281) (lf 860278798225293332) (lf 7047094281) (lf 7047094281)) (node (lf 16175194347) (lf 9002749779680795328532) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624369291) (lf 136352529055796) (lf 13624369291) (lf 13624369291)) (node (lf 131403384971431) (lf 8043645199630836695080) (lf 131403384971431) (lf 131403384971431)) (node (lf 132505178595473) (lf 105015306682418) (lf 132505178595473) (lf 132505178595473)) (node (lf 16712130791) (lf 7748434241857140441124) (lf 16712130791) (lf 16712130791))) (node (node (lf 29139004497941) (lf 6198808649475800924176) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957911) (lf 954868679756480564) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 8117233999950018412552) (lf 1794139) (lf 1794139)) (node (lf 2056439) (lf 828760191729549360) (lf 2056439) (lf 2056439))) (node (node (lf 270363) (lf 954855485616750616) (lf 270363) (lf 270363)) (node (lf 4094074909) (lf 981902372551442508) (lf 4094074909) (lf 4094074909)) (node (lf 1925315) (lf 738667308729532428) (lf 1925315) (lf 1925315)) (node (lf 3293509) (lf 8117450199120411656248) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409359877) (lf 116561319460888) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999369) (lf 7084369465202851627036) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388921925) (lf 860280998322323492) (lf 44535388921925) (lf 44535388921925)) (node (lf 111225344864161882050265136) (lf 7305712375291212873748) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3154255887) (lf 107215269232704) (lf 3154255887) (lf 3154255887)) (node (lf 4362477609) (lf 9298113868637915480104) (lf 4362477609) (lf 4362477609)) (node (lf 7852433491) (lf 909834889686761540) (lf 7852433491) (lf 7852433491)) (node (lf 16712122612) (lf 7674728330355460833316) (lf 16712122612) (lf 16712122612))) (node (node (lf 1237015) (lf 7084333429808762830864) (lf 1237015) (lf 1237015)) (node (lf 66524816023607) (lf 1117012562409111604) (lf 66524816023607) (lf 66524816023607)) (node (lf 1126020317460381850) (lf 765686706665242632) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3285391) (lf 111055640952880) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 116553870114840) (lf 1318945) (lf 1318945)) (node (lf 96718788228421268288241712) (lf 8855401042256591503444) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443613413) (lf 76969840869388) (lf 16443613413) (lf 16443613413)) (node (lf 3342675) (lf 107759119401020) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13221666949) (lf 963877533110681628) (lf 13221666949) (lf 13221666949)) (node (lf 129205167055019) (lf 981870486714155036) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132458639373) (lf 860280998456541222) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880275) (lf 8117450179329202356244) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429028706310520840) (lf 117660831105100) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 102816619585683) (lf 1135002771930906670) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510330785989) (lf 1062958370959122502) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846250171) (lf 801731996492890150) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107389979) (lf 9150449830861283524624) (lf 6107389979) (lf 6107389979)) (node (lf 136901614297257) (lf 9150449853951027707962) (lf 136901614297257) (lf 136901614297257)) (node (lf 14832853149) (lf 828737105206640648) (lf 14832853149) (lf 14832853149)) (node (lf 3473693) (lf 1062958370958917680) (lf 3473693) (lf 3473693))) (node (node (lf 1351843) (lf 954868679756480536) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 860280996443275272) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8121032745) (lf 828739304229896204) (lf 8121032745) (lf 8121032745)) (node (lf 3285391) (lf 7453376426261984362564) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2751668233) (lf 927848737299611694) (lf 2751668233) (lf 2751668233)) (node (lf 4094042149) (lf 9150368779262130241576) (lf 4094042149) (lf 4094042149)) (node (lf 1071971074416656526) (lf 105015708942384) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 139104933028083) (lf 7674611236765148987428) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 936836693155217544) (lf 1117012567442522202) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 64324987412501) (lf 9150539919346505515054) (lf 64324987412501) (lf 64324987412501)) (node (lf 5839151175) (lf 1099008064269221996) (lf 5839151175) (lf 5839151175)) (node (lf 139105067180253) (lf 801734196187250730) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127663781805736280084) (lf 9298275985030361579536) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222026805) (lf 9298113881832055013440) (lf 35738222026805) (lf 35738222026805)) (node (lf 1704096) (lf 9002902895471056437256) (lf 1704096) (lf 1704096)) (node (lf 3309875) (lf 1099008059235991600) (lf 3309875) (lf 3309875))) (node (node (lf 56628540153895) (lf 1080980466318344216) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047012421) (lf 860278797688422412) (lf 7047012421) (lf 7047012421)) (node (lf 68727060930637) (lf 7453376395475658784780) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391869) (lf 9003074065242245660740) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1597573) (lf 1116999919636250640) (lf 1597573) (lf 1597573)) (node (lf 31338833174537) (lf 7084333436405832597532) (lf 31338833174537) (lf 31338833174537)) (node (lf 58829979623499) (lf 860285395295158292) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943823) (lf 801722100888240148) (lf 16040943823) (lf 16040943823))) (node (node (lf 42333143965709) (lf 963877534855512118) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176664260750) (lf 954855485617045544) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438002440724053245970) (lf 1098983324787834936) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880247) (lf 828752498369429540) (lf 16577880247) (lf 16577880247))) (node (node (lf 46732801187861) (lf 7600761199080276983824) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 1116998268757737524) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 6789140484234552836104) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023615) (lf 1098976173398310960) (lf 2023615) (lf 2023615))) (node (node (lf 188431) (lf 1116985074618007576) (lf 188431) (lf 188431)) (node (lf 532543) (lf 1117012562409111628) (lf 532543) (lf 532543)) (node (lf 1597603) (lf 7674584201973245181964) (lf 1597603) (lf 1597603)) (node (lf 3391821) (lf 891813888269008952) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630618117) (lf 131952334995480) (lf 4630618117) (lf 4630618117)) (node (lf 101716168335497) (lf 7084387479601361141788) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551710789) (lf 882810541331480612) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507192107217) (lf 7231952420594004721684) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5301985295) (lf 954870336271843392) (lf 5301985295) (lf 5301985295)) (node (lf 7583834161) (lf 8855419032465845207080) (lf 7583834161) (lf 7583834161)) (node (lf 64327135158341) (lf 990899682979577924) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712106168) (lf 891802893152731172) (lf 16712106168) (lf 16712106168))) (node (node (lf 14429642899) (lf 9297942718657935556624) (lf 14429642899) (lf 14429642899)) (node (lf 35737953542185) (lf 864791189114060854) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718605901) (lf 74770817613832) (lf 68725718605901) (lf 68725718605901)) (node (lf 3375377) (lf 129749620326448) (lf 3375377) (lf 3375377))) (node (node (lf 2214797329) (lf 136347495333912) (lf 2214797329) (lf 2214797329)) (node (lf 12953567392) (lf 9298239993616737894484) (lf 12953567392) (lf 12953567392)) (node (lf 16443547813) (lf 936825693676109836) (lf 16443547813) (lf 16443547813)) (node (lf 3490139) (lf 936857579513495612) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10134560903) (lf 1135014318951071772) (lf 10134560903) (lf 10134560903)) (node (lf 1053944578863022218) (lf 7822347314543632957468) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344827939109294114897932) (lf 105014501015590) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16309182643) (lf 9003001981259928535060) (lf 16309182643) (lf 16309182643))) (node (node (lf 79724190736521) (lf 136352529055820) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089971177395601554) (lf 8043645202929371578414) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470319253) (lf 990906273606893648) (lf 134704470319253) (lf 134704470319253)) (node (lf 70926889558077) (lf 91266444820518) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14698127515) (lf 981863889644388368) (lf 14698127515) (lf 14698127515)) (node (lf 136352328261814) (lf 963875879145537600) (lf 136352328261814) (lf 136352328261814)) (node (lf 16980353237) (lf 990866690986704904) (lf 16980353237) (lf 16980353237)) (node (lf 3522847) (lf 1062960569982206000) (lf 3522847) (lf 3522847))) (node (node (lf 1351717) (lf 1135012667535654936) (lf 1351717) (lf 1351717)) (node (lf 1026937276495052932) (lf 105012487749640) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7181262891) (lf 909804095509331980) (lf 7181262891) (lf 7181262891)) (node (lf 3457393) (lf 7674755369545411149892) (lf 3457393) (lf 3457393)))) (node (node (node (lf 756683911430455428) (lf 981891932828155950) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7315365937) (lf 1080956277062271016) (lf 7315365937) (lf 7315365937)) (node (lf 5436465229) (lf 111057050353712) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028053) (lf 828752495148138532) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5570453523) (lf 1135043456478969976) (lf 5570453523) (lf 5570453523)) (node (lf 31339638464533) (lf 864791188308672564) (lf 31339638464533) (lf 31339638464533)) (node (lf 135254360342678) (lf 630578717843881992) (lf 135254360342678) (lf 135254360342678)) (node (lf 139105000128732) (lf 936842186350624810) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 86322065875085) (lf 864776894657298456) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094124085) (lf 9298239982621621616704) (lf 4094124085) (lf 4094124085)) (node (lf 942187) (lf 8707800026287440527368) (lf 942187) (lf 942187)) (node (lf 3359035) (lf 1098976173398392882) (lf 3359035) (lf 3359035))) (node (node (lf 96218610196615) (lf 1080981565829988376) (lf 96218610196615) (lf 96218610196615)) (node (lf 5436399625) (lf 860288693293219852) (lf 5436399625) (lf 5436399625)) (node (lf 139104396091627) (lf 8117477196528920117260) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506557) (lf 1062958370959196230) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1597575) (lf 13086654488) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 837755296490618908) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291179273090748661770) (lf 882786897200971796) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040714415) (lf 891794094777827348) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321394720901) (lf 878307492936286266) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362477615) (lf 1134999473396219944) (lf 4362477615) (lf 4362477615)) (node (lf 133605361361107) (lf 114362027737148) (lf 133605361361107) (lf 133605361361107)) (node (lf 2039929) (lf 891802890870947876) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670547) (lf 6420223621556246741008) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 131948912148532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 7674584199774221926408) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067569) (lf 909828284765110320) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319063) (lf 95662612267032) (lf 1319063) (lf 1319063)) (node (lf 1581247) (lf 1135043453861691468) (lf 1581247) (lf 1581247)) (node (lf 7047258181) (lf 747674507984289804) (lf 7047258181) (lf 7047258181)) (node (lf 3408207) (lf 9002956965054864048184) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9463472261) (lf 138551552344088) (lf 9463472261) (lf 9463472261)) (node (lf 92919873962120) (lf 864776895462899740) (lf 92919873962120) (lf 92919873962120)) (node (lf 59928551710733) (lf 936838888822538276) (lf 59928551710733) (lf 59928551710733)) (node (lf 1990771) (lf 882786895388966932) (lf 1990771) (lf 1990771))) (node (node (lf 13892722831) (lf 1080971125838446656) (lf 13892722831) (lf 13892722831)) (node (lf 62125695639569) (lf 9298239969427482083368) (lf 62125695639569) (lf 62125695639569)) (node (lf 7852499029) (lf 1062957277017636932) (lf 7852499029) (lf 7852499029)) (node (lf 8255135803) (lf 8707800041680603316260) (lf 8255135803) (lf 8255135803))) (node (node (lf 963870385950048390) (lf 1080943082922737680) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524279119913) (lf 954863182198439990) (lf 66524279119913) (lf 66524279119913)) (node (lf 51132995575837) (lf 74773770403848) (lf 51132995575837) (lf 51132995575837)) (node (lf 3522833) (lf 936856480001851440) (lf 3522833) (lf 3522833))) (node (node (lf 12953329821) (lf 954863182198259736) (lf 12953329821) (lf 12953329821)) (node (lf 614467) (lf 9298276023513268551766) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 1062926485121531916) (lf 16040911047) (lf 16040911047)) (node (lf 3277149) (lf 945866977925742652) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13355835527) (lf 1134999476013858856) (lf 13355835527) (lf 13355835527)) (node (lf 3288686605) (lf 8043744272225569259548) (lf 3288686605) (lf 3288686605)) (node (lf 100949364644900102929465358) (lf 1098983323579875366) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727597867061) (lf 6789149506826970382372) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114908697043081) (lf 1135020368882270286) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638579237) (lf 954858784151928878) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470204565) (lf 115461539561554) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852675792889672658419804) (lf 882796790993616934) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698111115) (lf 8855364976076177129488) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550665754) (lf 1135012667535753280) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135028616763703452) (lf 7453367386077380771848) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3309861) (lf 1062963868517138480) (lf 3309861) (lf 3309861))) (node (node (lf 125905424130181) (lf 119852807847960) (lf 125905424130181) (lf 125905424130181)) (node (lf 127008023109831) (lf 909801897895477256) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726059) (lf 1062926485121630220) (lf 15906726059) (lf 15906726059)) (node (lf 3178869) (lf 936856481612562500) (lf 3178869) (lf 3178869)))) (node (node (node (lf 92368641532036) (lf 1135002774548742190) (lf 92368641532036) (lf 92368641532036)) (node (lf 7315169293) (lf 8043600163634562908200) (lf 7315169293) (lf 7315169293)) (node (lf 5436465169) (lf 12818645040) (lf 5436465169) (lf 5436465169)) (node (lf 1135043461982863588) (lf 909817289648767012) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161191059) (lf 783705503086870544) (lf 14161191059) (lf 14161191059)) (node (lf 64325524299813) (lf 1116992771199516724) (lf 64325524299813) (lf 64325524299813)) (node (lf 5839167513) (lf 7305541231908302716936) (lf 5839167513) (lf 5839167513)) (node (lf 1056879) (lf 7674728333653995716650) (lf 1056879) (lf 1056879))) (node (node (lf 121506840682637) (lf 1116978477548142616) (lf 121506840682637) (lf 121506840682637)) (node (lf 8389107771) (lf 981897974504865868) (lf 8389107771) (lf 8389107771)) (node (lf 1990885) (lf 1098953083654569992) (lf 1990885) (lf 1990885)) (node (lf 3440961) (lf 990893079265771576) (lf 3440961) (lf 3440961))) (node (node (lf 100617059360903) (lf 1117024657037197336) (lf 100617059360903) (lf 100617059360903)) (node (lf 663621) (lf 891817738975625228) (lf 663621) (lf 663621)) (node (lf 131957302051044) (lf 8707854071681992327180) (lf 131957302051044) (lf 131957302051044)) (node (lf 3408255) (lf 8707854105766852788298) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335443) (lf 107215269134360) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 954848888547082268) (lf 57727112224777) (lf 57727112224777)) (node (lf 981897982089117834) (lf 990873288258060308) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129722499121) (lf 81370840170516) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 85771571798154) (lf 981886984287633466) (lf 85771571798154) (lf 85771571798154)) (node (lf 62125695688745) (lf 9150512894450206359592) (lf 62125695688745) (lf 62125695688745)) (node (lf 8929206034056095482002) (lf 129755190755388) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121131065) (lf 1062939679261163556) (lf 8121131065) (lf 8121131065))) (node (node (lf 116558702747794) (lf 8043537100045640073232) (lf 116558702747794) (lf 116558702747794)) (node (lf 31339772813337) (lf 1117005965339246644) (lf 31339772813337) (lf 31339772813337)) (node (lf 1126020867820241098) (lf 747672308155727880) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8657969217) (lf 1062950674377408560) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269903) (lf 100059182432280) (lf 1269903) (lf 1269903)) (node (lf 1581121) (lf 9150539936938691559502) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 7305676342096147333132) (lf 7315693605) (lf 7315693605)) (node (lf 3162451) (lf 909834881834975292) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10000375941) (lf 864780749122306076) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 9298023790048298139676) (lf 1400875) (lf 1400875)) (node (lf 59929625501773) (lf 105014367158308) (lf 59929625501773) (lf 59929625501773)) (node (lf 16577896691) (lf 990873288056471572) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706439) (lf 113262784528460) (lf 13892706439) (lf 13892706439)) (node (lf 30240126951443) (lf 864786790262145070) (lf 30240126951443) (lf 30240126951443)) (node (lf 7852433429) (lf 945864779774967878) (lf 7852433429) (lf 7852433429)) (node (lf 16980598971) (lf 1062939679261524004) (lf 16980598971) (lf 16980598971))) (node (node (lf 84626873552489231146975240) (lf 7600923328666862616592) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524816023577) (lf 9150666024534118629430) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839352759550854397980) (lf 801715507442368520) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3424537) (lf 1098986069003108400) (lf 3424537) (lf 3424537))) (node (node (lf 1581217) (lf 954865381221548056) (lf 1581217) (lf 1581217)) (node (lf 1663171) (lf 666607518017028104) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 7231952416195958210572) (lf 15503777959) (lf 15503777959)) (node (lf 3162467) (lf 1062963868517138492) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1122313) (lf 864786796906020910) (lf 1122313) (lf 1122313)) (node (lf 7315218469) (lf 7084333443002902364200) (lf 7315218469) (lf 7315218469)) (node (lf 114912858300559) (lf 882810541734133802) (lf 114912858300559) (lf 114912858300559)) (node (lf 112434676557187077582258228) (lf 765702099828031524) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 7674566190327676371080) (lf 981902379597906006) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 33538661834773) (lf 7822347324439237607470) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098995421161226388) (lf 129749620686911) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 114852565098911132447113276) (lf 828755793683021866) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51129237020685) (lf 8043744265628499492880) (lf 51129237020685) (lf 51129237020685)) (node (lf 1126004372998078634) (lf 9150512907644345892928) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832771233) (lf 8707745983091911983112) (lf 14832771233) (lf 14832771233)) (node (lf 3359023) (lf 1062970465587003440) (lf 3359023) (lf 3359023))) (node (node (lf 125355399856260) (lf 954876376337989656) (lf 125355399856260) (lf 125355399856260)) (node (lf 1035945575395639430) (lf 105012488110088) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250155) (lf 7674728317161321299980) (lf 16846250155) (lf 16846250155)) (node (lf 3424633) (lf 990899677141106756) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11476770955) (lf 107215269134388) (lf 11476770955) (lf 11476770955)) (node (lf 25841409253391) (lf 864783492532666408) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843418129) (lf 134153237332016) (lf 62127843418129) (lf 62127843418129)) (node (lf 1135043461982748884) (lf 1098968476816900132) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14161240211) (lf 954842291477086224) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 1116994970222805044) (lf 31339772796967) (lf 31339772796967)) (node (lf 991317) (lf 8707493781512778776584) (lf 991317) (lf 991317)) (node (lf 1007711) (lf 8707755008982864412714) (lf 1007711) (lf 1007711))) (node (node (lf 990879889489084564) (lf 819747494782369816) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 68723839311925) (lf 981901273039798348) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990887) (lf 666609714691473420) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 7305793459875714990136) (lf 3547567) (lf 3547567))) (node (node (lf 1384489) (lf 756690504405811228) (lf 1384489) (lf 1384489)) (node (lf 565257) (lf 1062954524816015372) (lf 565257) (lf 565257)) (node (lf 1957999) (lf 6567779561946705330196) (lf 1957999) (lf 1957999)) (node (lf 878297594512916496) (lf 1099008059235991656) (lf 878297594512916496) (lf 878297594512916496)))))) (node (node (node (node (node (lf 1138821) (lf 963877532305375248) (lf 1138821) (lf 1138821)) (node (lf 31339370061863) (lf 9150341751067296202780) (lf 31339370061863) (lf 31339370061863)) (node (lf 860169) (lf 860280997248581652) (lf 860169) (lf 860169)) (node (lf 16175194343) (lf 747678905225494548) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624500363) (lf 138549404860468) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971407) (lf 8855301938875533361192) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174948497) (lf 882810542673657912) (lf 16174948497) (lf 16174948497)) (node (lf 16712130775) (lf 801730900605157412) (lf 16712130775) (lf 16712130775))) (node (node (lf 46731190542357) (lf 702640710196887568) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669491) (lf 963875879145439284) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398278219) (lf 6125057697579801018376) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056431) (lf 97860561813552) (lf 2056431) (lf 2056431))) (node (node (lf 270351) (lf 963862685005709336) (lf 270351) (lf 270351)) (node (lf 8389107765) (lf 1080981565829988428) (lf 8389107765) (lf 8389107765)) (node (lf 1925283) (lf 7231862344203410636812) (lf 1925283) (lf 1925283)) (node (lf 3162443) (lf 882806689014251576) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483101701) (lf 117658683621400) (lf 2483101701) (lf 2483101701)) (node (lf 89464347826477860678582280) (lf 819740899189112860) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59928820162635) (lf 105014366699556) (lf 59928820162635) (lf 59928820162635)) (node (lf 111225898279995991998988336) (lf 7748434233061047418900) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5301739535) (lf 927847087293972544) (lf 5301739535) (lf 5301739535)) (node (lf 3288670225) (lf 8043744278822639026216) (lf 3288670225) (lf 3288670225)) (node (lf 5704933397) (lf 909834883244310596) (lf 5704933397) (lf 5704933397)) (node (lf 136905708437688) (lf 882795693897973796) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3691192343) (lf 7822203192758487072784) (lf 3691192343) (lf 3691192343)) (node (lf 31339772715033) (lf 1117024657037197364) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810525) (lf 765686707470549000) (lf 1810525) (lf 1810525)) (node (lf 3293443) (lf 114354578489392) (lf 3293443) (lf 3293443))) (node (node (lf 2214830105) (lf 117653515960344) (lf 2214830105) (lf 2214830105)) (node (lf 96718788228421268288241696) (lf 9150548947436481200212) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906676933) (lf 882782497342357516) (lf 15906676933) (lf 15906676933)) (node (lf 3359067) (lf 1062957271447273532) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221798021) (lf 981891931620196380) (lf 13221798021) (lf 13221798021)) (node (lf 837765199679471754) (lf 1080949679992700956) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59928551661581) (lf 105014500917286) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880243) (lf 9002893894868871446548) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907429036952849072140) (lf 119859854393420) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 133603213631667) (lf 864786791067549742) (lf 133603213631667) (lf 133603213631667)) (node (lf 134705007206611) (lf 990902975072010314) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846119099) (lf 828753594659766310) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361555) (lf 9298023783451228373008) (lf 10537361555) (lf 10537361555)) (node (lf 136902151184553) (lf 9298023806540972556346) (lf 136902151184553) (lf 136902151184553)) (node (lf 139103053766869) (lf 882780298319200264) (lf 139103053766869) (lf 139103053766869)) (node (lf 3490077) (lf 936859778536783920) (lf 3490077) (lf 3490077))) (node (node (lf 1368227) (lf 963875879145439256) (lf 1368227) (lf 1368227)) (node (lf 125358554259650) (lf 105012487651336) (lf 125358554259650) (lf 125358554259650)) (node (lf 108807751488355205487820840) (lf 8707691942095406694412) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375473) (lf 7674737355146901635140) (lf 3375473) (lf 3375473)))) (node (node (node (lf 79790579942186610048679940) (lf 963865988708352046) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288637453) (lf 819747494782468136) (lf 3288637453) (lf 3288637453)) (node (lf 1071971074416623758) (lf 12818284592) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 136905641320661) (lf 765702103586127908) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1204243) (lf 1135026963804553306) (lf 1204243) (lf 1204243)) (node (lf 33538930286629) (lf 9298113871936450363438) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116164807) (lf 5460866824533992112136) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664527069) (lf 828755793951522858) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127663781805736280076) (lf 756690501989793816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362575931) (lf 9150548936441364922432) (lf 4362575931) (lf 4362575931)) (node (lf 843877) (lf 8117477194329896861704) (lf 843877) (lf 843877)) (node (lf 3359031) (lf 828760191998033970) (lf 3359031) (lf 3359031))) (node (node (lf 56628540203047) (lf 1117009263874179096) (lf 56628540203047) (lf 56628540203047)) (node (lf 4765294601) (lf 860280996711710732) (lf 4765294601) (lf 4765294601)) (node (lf 8389533805) (lf 891789699013197836) (lf 8389533805) (lf 8389533805)) (node (lf 3416479) (lf 909835983359918150) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138823) (lf 107212852920344) (lf 1138823) (lf 1138823)) (node (lf 57728185999399) (lf 783712102170083356) (lf 57728185999399) (lf 57728185999399)) (node (lf 50032947060747) (lf 860288693830090772) (lf 50032947060747) (lf 50032947060747)) (node (lf 16040943791) (lf 828743699055116308) (lf 16040943791) (lf 16040943791))) (node (node (lf 5167521805) (lf 1116999922186387510) (lf 5167521805) (lf 5167521805)) (node (lf 1071961176664227982) (lf 981877083783921704) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438020455122562727954) (lf 107764957872188) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781975) (lf 8707691955289546227748) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980732527781374738436) (lf 7822122127965194256400) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135801968418983) (lf 1135012667535654964) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139091) (lf 738665109706276872) (lf 138003542139091) (lf 138003542139091)) (node (lf 1958079) (lf 101159096746032) (lf 1958079) (lf 1958079))) (node (node (lf 778255) (lf 1134999473395925016) (lf 778255) (lf 778255)) (node (lf 516155) (lf 1135026961187029068) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 738667311682322444) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457357) (lf 8117477220718175928376) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483200005) (lf 131954482479128) (lf 2483200005) (lf 2483200005)) (node (lf 101716168319113) (lf 837755297698627612) (lf 101716168319113) (lf 101716168319113)) (node (lf 42336231399437) (lf 891817740586237988) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175186156) (lf 7748461254658811691028) (lf 16175186156) (lf 16175186156))) (node (node (lf 9731956875) (lf 981890282822516800) (lf 9731956875) (lf 9731956875)) (node (lf 7583703057) (lf 9150566937645734903848) (lf 7583703057) (lf 7583703057)) (node (lf 46734814781461) (lf 990899676537126980) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056315) (lf 8707755005684329529380) (lf 2056315) (lf 2056315))) (node (node (lf 12282159239) (lf 864770297587728400) (lf 12282159239) (lf 12282159239)) (node (lf 35737953542169) (lf 7822284278442500816950) (lf 35737953542169) (lf 35737953542169)) (node (lf 51133398229021) (lf 882780298319101960) (lf 51133398229021) (lf 51133398229021)) (node (lf 3408145) (lf 134148203708464) (lf 3408145) (lf 3408145))) (node (node (lf 4362346521) (lf 138546787024920) (lf 4362346521) (lf 4362346521)) (node (lf 106115624272032) (lf 9298276022413756923988) (lf 106115624272032) (lf 106115624272032)) (node (lf 15369543845) (lf 945832893065068556) (lf 15369543845) (lf 15369543845)) (node (lf 3539291) (lf 108858631045180) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11208302727) (lf 783718705078321192) (lf 11208302727) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 7896134290838605381660) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 882810541465698342) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 1098959680724336660) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059469) (lf 954876383787122766) (lf 114908697059469) (lf 114908697059469)) (node (lf 1089973376418857106) (lf 8855301942174068244526) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134705007206597) (lf 114362027933776) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329366109) (lf 1098969576328527910) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627475) (lf 1080943082922934288) (lf 12550627475) (lf 12550627475)) (node (lf 136351858475176) (lf 981890277923455040) (lf 136351858475176) (lf 136351858475176)) (node (lf 14832803997) (lf 74773770502152) (lf 14832803997) (lf 14832803997)) (node (lf 3178789) (lf 1098989367538040880) (lf 3178789) (lf 3178789))) (node (node (lf 3557105701) (lf 113254932774936) (lf 3557105701) (lf 3557105701)) (node (lf 1026937276495052932) (lf 882780300131205128) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040960235) (lf 936825693676208140) (lf 16040960235) (lf 16040960235)) (node (lf 3482023) (lf 7748542345840383574084) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79174032212100) (lf 1080971124630487086) (lf 79174032212100) (lf 79174032212100)) (node (lf 7315267597) (lf 7084369471799921393704) (lf 7315267597) (lf 7315267597)) (node (lf 62127843434573) (lf 114355585286192) (lf 62127843434573) (lf 62127843434573)) (node (lf 136905641205973) (lf 90163980402724) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10134659219) (lf 1135043458626453624) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864357) (lf 100060658843700) (lf 64325255864357) (lf 64325255864357)) (node (lf 135254360244374) (lf 6789032397843495747592) (lf 135254360244374) (lf 135254360244374)) (node (lf 139105000063196) (lf 93465468174378) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 121506572230805) (lf 85767007469592) (lf 121506572230805) (lf 121506572230805)) (node (lf 33539064504349) (lf 9298276011418640646208) (lf 33539064504349) (lf 33539064504349)) (node (lf 106994141370981130044981282) (lf 945830695518486536) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 891810589734125618) (lf 3350935) (lf 3350935))) (node (node (lf 127005338443943) (lf 1117010363385823256) (lf 127005338443943) (lf 127005338443943)) (node (lf 860231) (lf 105012756185100) (lf 860231) (lf 860231)) (node (lf 139104396091621) (lf 909804097522712588) (lf 139104396091621) (lf 139104396091621)) (node (lf 3539325) (lf 1098987168515031110) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204363) (lf 107214597963800) (lf 1204363) (lf 1204363)) (node (lf 57727649128485) (lf 864776894657495068) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291233316286277107722) (lf 891794096455729172) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8855513644349823500462) (lf 909808493555744788) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 702640716170477700) (lf 102265520750650) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719377) (lf 7822347321140702724136) (lf 3288719377) (lf 3288719377)) (node (lf 8929206034056162730178) (lf 114355585286204) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528440393785) (lf 909817289648865316) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 117108525670533) (lf 7084306408210998558736) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 136347495530548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855819) (lf 738665112659066888) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067521) (lf 945857082320945200) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319055) (lf 954858784151683096) (lf 1319055) (lf 1319055)) (node (lf 1564859) (lf 7896161339924160348238) (lf 1564859) (lf 1564859)) (node (lf 7047258149) (lf 765688905688498188) (lf 7047258149) (lf 7047258149)) (node (lf 3457359) (lf 8707854095871248138296) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10000343173) (lf 783715955829489692) (lf 10000343173) (lf 10000343173)) (node (lf 828755251310133384) (lf 7822284264148849655836) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 51132727140421) (lf 945860936114782244) (lf 51132727140421) (lf 51132727140421)) (node (lf 7852679251) (lf 891794094777925652) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222795) (lf 1116999922857476160) (lf 11745222795) (lf 11745222795)) (node (lf 62126769446929) (lf 9298275998224501112872) (lf 62126769446929) (lf 62126769446929)) (node (lf 6241820693) (lf 1062957271447494724) (lf 6241820693) (lf 6241820693)) (node (lf 16980599027) (lf 945846088681275428) (lf 16980599027) (lf 16980599027))) (node (node (lf 1677893641) (lf 1116971880478572560) (lf 1677893641) (lf 1677893641)) (node (lf 66524279119897) (lf 981884780365316150) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718556701) (lf 1062924286098276360) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178773) (lf 990899676335603760) (lf 3178773) (lf 3178773))) (node (node (lf 1319069) (lf 1080963973643681816) (lf 1319069) (lf 1319069)) (node (lf 680003) (lf 9298276037806919712880) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 1098955282677366796) (lf 16040911015) (lf 16040911015)) (node (lf 3293533) (lf 990902974870536252) (lf 3293533) (lf 3293533)))) (node (node (node (lf 11208417415) (lf 95668450787374) (lf 11208417415) (lf 11208417415)) (node (lf 7315267627) (lf 9150666010240467468316) (lf 7315267627) (lf 7315267627)) (node (lf 100949364644900102929432590) (lf 105014769352746) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528305913909) (lf 747687702123823140) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114909770817677) (lf 963886881576763476) (lf 114909770817677) (lf 114909770817677)) (node (lf 31339638579221) (lf 963865983540887598) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269653364932) (lf 115455701016658) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 114852675792889672658419772) (lf 936839987327369254) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698373275) (lf 8855391997673941401616) (lf 14698373275) (lf 14698373275)) (node (lf 102816351084699) (lf 7822347334334842257472) (lf 102816351084699) (lf 102816351084699)) (node (lf 778331) (lf 7674728314962298044424) (lf 778331) (lf 778331)) (node (lf 3162407) (lf 1098992666072973360) (lf 3162407) (lf 3162407))) (node (node (lf 92370051022980) (lf 131948912148504) (lf 92370051022980) (lf 92370051022980)) (node (lf 1035945575865442498) (lf 936823495659749384) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943819) (lf 1098955282677465100) (lf 16040943819) (lf 16040943819)) (node (lf 3277173) (lf 8707800059272789360708) (lf 3277173) (lf 3277173)))) (node (node (node (lf 5033271307) (lf 1135014320159031342) (lf 5033271307) (lf 5033271307)) (node (lf 7315365901) (lf 9150404808059149271080) (lf 7315365901) (lf 7315365901)) (node (lf 62127843434513) (lf 6980100144) (lf 62127843434513) (lf 62127843434513)) (node (lf 1135043461982863572) (lf 936838887815643172) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12013723795) (lf 79168327057424) (lf 12013723795) (lf 12013723795)) (node (lf 64325524299797) (lf 864793387331960884) (lf 64325524299797) (lf 64325524299797)) (node (lf 991319) (lf 7453115184498247565320) (lf 991319) (lf 991319)) (node (lf 1056863) (lf 882798992432857130) (lf 1056863) (lf 1056863))) (node (node (lf 121506572181645) (lf 1134992876326060056) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570860061) (lf 1080977167783411788) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 6051198665889813790732) (lf 1876163) (lf 1876163)) (node (lf 3473729) (lf 101162049568824) (lf 3473729) (lf 3473729))) (node (node (lf 8486285992611741450374) (lf 1135039055815114776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094341) (lf 945860934504169484) (lf 7047094341) (lf 7047094341)) (node (lf 138554573168874) (lf 1062926485121990668) (lf 138554573168874) (lf 138554573168874)) (node (lf 3473791) (lf 1062960569982451786) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1597587) (lf 10939367448) (lf 1597587) (lf 1597587)) (node (lf 31339370061833) (lf 1080949679992504348) (lf 31339370061833) (lf 31339370061833)) (node (lf 1053955576127045770) (lf 81370840555540) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129454063665) (lf 1062930883168043028) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 85771370446980) (lf 1080966176089964602) (lf 85771370446980) (lf 85771370446980)) (node (lf 35737416622097) (lf 8043735271623384268840) (lf 35737416622097) (lf 35737416622097)) (node (lf 1744981) (lf 134153237332028) (lf 1744981) (lf 1744981)) (node (lf 8121032761) (lf 1098968476816998436) (lf 8121032761) (lf 8121032761))) (node (node (lf 116558232961156) (lf 8855193839290336739344) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524279136309) (lf 981901273039798324) (lf 66524279136309) (lf 66524279136309)) (node (lf 990912328639266970) (lf 6789149491433807593480) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3219847) (lf 1098979471933243440) (lf 3219847) (lf 3219847))) (node (node (lf 1564827) (lf 105557411659800) (lf 1564827) (lf 1564827)) (node (lf 35738222010417) (lf 9298113889528636407886) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852564549) (lf 765688909446594572) (lf 7852564549) (lf 7852564549)) (node (lf 3227987) (lf 936856480001851452) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11074117765) (lf 878307490923020316) (lf 11074117765) (lf 11074117765)) (node (lf 3959808043) (lf 927827290380402716) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140365) (lf 90166933577764) (lf 51132727140365) (lf 51132727140365)) (node (lf 16846332147) (lf 1062930883168141332) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892968591) (lf 116553870311459) (lf 13892968591) (lf 13892968591)) (node (lf 63225610018867) (lf 954858784151732270) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327672045637) (lf 990900776048754758) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315739) (lf 1098968476817358884) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269787) (lf 7822284257551779889168) (lf 1269787) (lf 1269787)) (node (lf 66524279021593) (lf 9298276005921082507318) (lf 66524279021593) (lf 66524279021593)) (node (lf 12839492372788973043740) (lf 828737102253850632) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3490073) (lf 936857579513495600) (lf 3490073) (lf 3490073))) (node (node (lf 303139) (lf 1135009369000722456) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 860277697908342792) (lf 1728707) (lf 1728707)) (node (lf 8121098345) (lf 7453313345080875483148) (lf 8121098345) (lf 8121098345)) (node (lf 3195235) (lf 129749620686908) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1140924423) (lf 878307492130979886) (lf 1140924423) (lf 1140924423)) (node (lf 4093992973) (lf 783718699239850024) (lf 4093992973) (lf 4093992973)) (node (lf 131405666967751) (lf 891817740988891178) (lf 131405666967751) (lf 131405666967751)) (node (lf 112434528969722038816768052) (lf 765702100633337892) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 936828446616682632) (lf 1080981571400237142) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325524299827) (lf 7896161322331974303790) (lf 64325524299827) (lf 64325524299827)) (node (lf 9003002017000365523092) (lf 129749620686943) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 114852675792886373586534460) (lf 93462515286058) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51131384569877) (lf 8855419019271705673744) (lf 51131384569877) (lf 51131384569877)) (node (lf 1126004372998078618) (lf 8043735284817523802176) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1802448) (lf 7674737322161552801800) (lf 1802448) (lf 1802448)) (node (lf 3522863) (lf 1098999263142838320) (lf 3522863) (lf 3522863))) (node (node (lf 1368103) (lf 963883575726948376) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 74773770788872) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 8117450174931155845132) (lf 15772246187) (lf 15772246187)) (node (lf 3449251) (lf 8707854102468317904964) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13624254603) (lf 13086851124) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 7600923341861002149928) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7583965201) (lf 134148203995184) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 6789203550022498926628) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 1080943082922508304) (lf 14161436819) (lf 14161436819)) (node (lf 30239992635415) (lf 1135009369000722484) (lf 30239992635415) (lf 30239992635415)) (node (lf 696345) (lf 6051198663690790535176) (lf 696345) (lf 696345)) (node (lf 974959) (lf 936842187961401386) (lf 974959) (lf 974959))) (node (node (lf 990879889489084556) (lf 864783491727163416) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362575901) (lf 1080980466318344268) (lf 4362575901) (lf 4362575901)) (node (lf 1892547) (lf 6272631652368769122316) (lf 1892547) (lf 1892547)) (node (lf 3178821) (lf 7453367412465659838520) (lf 3178821) (lf 3178821))) (node (node (lf 26940786663461) (lf 7822176177757792567324) (lf 26940786663461) (lf 26940786663461)) (node (lf 7046995977) (lf 1098983321835044876) (lf 7046995977) (lf 7046995977)) (node (lf 7584211023) (lf 6789140490831622602772) (lf 7584211023) (lf 7584211023)) (lf 878301992559493136))))) (node (node (node (node (node (lf 1204357) (lf 1080953530431176720) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 9297915703657241051164) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 105013292957716) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 6567788569145960087572) (lf 16175194319) (lf 16175194319))) (node (node (lf 1155085) (lf 138551552344116) (lf 1155085) (lf 1155085)) (node (lf 855780147877691534) (lf 9150449844055423057960) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131955422773392) (lf 105015709335608) (lf 131955422773392) (lf 131955422773392)) (node (lf 16712130743) (lf 9002812838871671652388) (lf 16712130743) (lf 16712130743))) (node (node (lf 29138736029701) (lf 7084252365015470014480) (lf 29138736029701) (lf 29138736029701)) (node (lf 101717107859607) (lf 981890277923356724) (lf 101717107859607) (lf 101717107859607)) (node (lf 104575551798932480008470554) (lf 6272631650169745866760) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056383) (lf 936846584397054000) (lf 2056383) (lf 2056383))) (node (node (lf 778273) (lf 981877083783626776) (lf 778273) (lf 778273)) (node (lf 68723570810909) (lf 1117010363385823308) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990851) (lf 7305649320498383061004) (lf 1990851) (lf 1990851)) (node (lf 3244363) (lf 8707746009480191049784) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409392645) (lf 117660831105048) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335525) (lf 7822239228152575868956) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535388921869) (lf 860288694903832612) (lf 44535388921869) (lf 44535388921869)) (node (lf 111225898279995991730552880) (lf 9002812830075578630164) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5301723147) (lf 927848738507571264) (lf 5301723147) (lf 5301723147)) (node (lf 7583703081) (lf 9150548923247225389096) (lf 7583703081) (lf 7583703081)) (node (lf 64327672045651) (lf 936856481008582724) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905708437688) (lf 8707745998485074772004) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5838921751) (lf 8855220860888101011472) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136297) (lf 1135039055815114804) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398294605) (lf 8707628889501600137224) (lf 51133398294605) (lf 51133398294605)) (node (lf 3326211) (lf 120952453562416) (lf 3326211) (lf 3326211))) (node (node (lf 2214830097) (lf 119852807651352) (lf 2214830097) (lf 2214830097)) (node (lf 96718788228421268288176160) (lf 8855419056655101018196) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15906676901) (lf 891789696731316236) (lf 15906676901) (lf 15906676901)) (node (lf 3391835) (lf 1098986069003108412) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1105927) (lf 1116999920441557020) (lf 1105927) (lf 1105927)) (node (lf 1053944579064422562) (lf 1116978477548535836) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59929625468941) (lf 860285396503117862) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846315731) (lf 8117513229723985657876) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849072136) (lf 131948912148515) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 837769598262853778) (lf 7600923345159537033262) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704470319301) (lf 111057654505546) (lf 134704470319301) (lf 134704470319301)) (node (lf 2072701) (lf 91263492030502) (lf 2072701) (lf 2072701))) (node (node (lf 10537361547) (lf 927820693310636048) (lf 10537361547) (lf 10537361547)) (node (lf 105565532897448) (lf 927847081589702720) (lf 105565532897448) (lf 105565532897448)) (node (lf 121510733455517) (lf 891787497708158984) (lf 121510733455517) (lf 121510733455517)) (node (lf 3522845) (lf 990902974870536240) (lf 3522845) (lf 3522845))) (node (node (lf 1400995) (lf 1080969471201902616) (lf 1400995) (lf 1400995)) (node (lf 116561454579844) (lf 74773166424072) (lf 116561454579844) (lf 116561454579844)) (node (lf 7315742795) (lf 882782497342455820) (lf 7315742795) (lf 7315742795)) (node (lf 3408241) (lf 891820485338775620) (lf 3408241) (lf 3408241)))) (node (node (node (lf 92918464454791) (lf 963877534318641198) (lf 92918464454791) (lf 92918464454791)) (node (lf 7315267621) (lf 864783491727261736) (lf 7315267621) (lf 7315267621)) (node (lf 1071970524325265550) (lf 107764957872176) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 139104664576213) (lf 8707628904894762926116) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3422724115) (lf 1135026965952036954) (lf 3422724115) (lf 3422724115)) (node (lf 33538930286613) (lf 9150666020136072118318) (lf 33538930286613) (lf 33538930286613)) (node (lf 135254360342726) (lf 6051162634893771505672) (lf 135254360342726) (lf 135254360342726)) (node (lf 1139548161054703836) (lf 882798990016872490) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 85837127663780156267462668) (lf 85765396856856) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738222026781) (lf 9150566950839874437184) (lf 35738222026781) (lf 35738222026781)) (node (lf 942181) (lf 8707773004689676255240) (lf 942181) (lf 942181)) (node (lf 3424567) (lf 9002839868166017318962) (lf 3424567) (lf 3424567))) (node (node (lf 88859811120685952419553314) (lf 1135023662652096536) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 663623) (lf 105012756086796) (lf 663623) (lf 663623)) (node (lf 7584194637) (lf 8707754992490189996044) (lf 7584194637) (lf 7584194637)) (node (lf 3441021) (lf 8707773038774536716358) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1204359) (lf 95668450738200) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 7822203199355556839452) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233317385855918146) (lf 105013293056020) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911055) (lf 81367887380500) (lf 16040911055) (lf 16040911055))) (node (node (lf 5167620109) (lf 1135007172595253302) (lf 5167620109) (lf 5167620109)) (node (lf 8781505959233624260750) (lf 1080956277062467624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410953392339) (lf 107758515421244) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577781943) (lf 9002839860469435924516) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980840614172431630340) (lf 8855139796094808195088) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 116553870311476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439131) (lf 7231862342004387381256) (lf 121510733439131) (lf 121510733439131)) (node (lf 137455464202430) (lf 882806686598234160) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 86441664369572614215221262) (lf 95661001654296) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516151) (lf 1117024657037197388) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 8707601870102859120652) (lf 1876069) (lf 1876069)) (node (lf 3490125) (lf 8117504242315940200504) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630683653) (lf 136352529055768) (lf 4630683653) (lf 4630683653)) (node (lf 828755251310133384) (lf 7822257242551085383708) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59929625469003) (lf 891802892548751396) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175186128) (lf 8117396136133673811988) (lf 16175186128) (lf 16175186128))) (node (node (lf 9731956871) (lf 981891934036115520) (lf 9731956871) (lf 9731956871)) (node (lf 35737416572945) (lf 9298140890235679752232) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327135158293) (lf 107764958167108) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615707) (lf 8707773020082839044132) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642887) (lf 79169937899536) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023605) (lf 8855301946572114755638) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718605853) (lf 891787497708060680) (lf 68725718605853) (lf 68725718605853)) (node (lf 3457297) (lf 891820483057057840) (lf 3457297) (lf 3457297))) (node (node (lf 4362346513) (lf 864791188308672536) (lf 4362346513) (lf 4362346513)) (node (lf 1597507) (lf 9150566962934502342742) (lf 1597507) (lf 1597507)) (node (lf 1099008066820014244) (lf 990868890009862156) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3178845) (lf 1062958370958917692) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13355786375) (lf 963877533915988008) (lf 13355786375) (lf 13355786375)) (node (lf 3288686629) (lf 8043735265026314502172) (lf 3288686629) (lf 3288686629)) (node (lf 44535523139655) (lf 105014501376038) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727329415221) (lf 9003074038853966594068) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 114908697059465) (lf 963883583041880142) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929061901273685835922) (lf 9150449847353957941294) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330671253) (lf 114356189388880) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329366077) (lf 828753594928267302) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111123) (lf 1116971880478769168) (lf 14698111123) (lf 14698111123)) (node (lf 136352328261800) (lf 1080969471202000960) (lf 136352328261800) (lf 136352328261800)) (node (lf 16980353181) (lf 1062924286098374664) (lf 16980353181) (lf 16980353181)) (node (lf 3195173) (lf 945870276460675120) (lf 3195173) (lf 3195173))) (node (node (lf 55528894308389) (lf 116553870311448) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 891817738707189768) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 945832893065166860) (lf 16846266603) (lf 16846266603)) (node (lf 3506545) (lf 8117477227315245695044) (lf 3506545) (lf 3506545)))) (node (node (node (lf 92368171745412) (lf 1116988376039227438) (lf 92368171745412) (lf 92368171745412)) (node (lf 4093943821) (lf 819747496258879528) (lf 4093943821) (lf 4093943821)) (node (lf 44535523155985) (lf 115461539381296) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104664461525) (lf 882795691481890852) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10403094675) (lf 702640708586242064) (lf 10403094675) (lf 10403094675)) (node (lf 64325255864341) (lf 954863182198259764) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108003719927611542) (lf 630578718649188360) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104597410012) (lf 1062942977796046890) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 121506572230797) (lf 954848888546885656) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860085) (lf 954876376337989708) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892581) (lf 8707854069482969071624) (lf 1892581) (lf 1892581)) (node (lf 3375425) (lf 882806686598266936) (lf 3375425) (lf 3375425))) (node (node (lf 100616656707719) (lf 1135024762163740696) (lf 100616656707719) (lf 100616656707719)) (node (lf 581641) (lf 882810539720867852) (lf 581641) (lf 581641)) (node (lf 1135039063399416036) (lf 8707773006888699510796) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359103) (lf 8707800062571324244042) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335435) (lf 107214866432024) (lf 1335435) (lf 1335435)) (node (lf 31338833158153) (lf 85767007666204) (lf 31338833158153) (lf 31338833158153)) (node (lf 129207314800843) (lf 936853735786283028) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 936830091722620948) (lf 1974385) (lf 1974385))) (node (node (lf 702640716170477700) (lf 927843788759089210) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583703087) (lf 8043708250025619996712) (lf 7583703087) (lf 7583703087)) (node (lf 8929188018558074372242) (lf 115461539381308) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121131113) (lf 936838887815741476) (lf 8121131113) (lf 8121131113))) (node (node (lf 85771907383428) (lf 756683907336044560) (lf 85771907383428) (lf 85771907383428)) (node (lf 1515577) (lf 138546787221556) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 8707601867903835865096) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658034801) (lf 990893079265738800) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564833) (lf 1080959575597105176) (lf 1564833) (lf 1564833)) (node (lf 1564855) (lf 8043735292514105196622) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 765688906493804556) (lf 7852630117) (lf 7852630117)) (node (lf 3490127) (lf 1062950674377801784) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11074084997) (lf 89620667072540) (lf 11074084997) (lf 11074084997)) (node (lf 101166412513416) (lf 8855301932278463594524) (lf 101166412513416) (lf 101166412513416)) (node (lf 59928820162629) (lf 945846088077295652) (lf 59928820162629) (lf 59928820162629)) (node (lf 7852679219) (lf 909808493555843092) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706443) (lf 1135012670153392192) (lf 13892706443) (lf 13892706443)) (node (lf 1466419) (lf 819750793317351470) (lf 1466419) (lf 1466419)) (node (lf 7852433477) (lf 1098986074036666436) (lf 7852433477) (lf 7852433477)) (node (lf 16980599019) (lf 990882084955062308) (lf 16980599019) (lf 16980599019))) (node (node (lf 3825410069) (lf 9150404794865009737744) (lf 3825410069) (lf 3825410069)) (node (lf 35737953443865) (lf 1116992771199696950) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718491165) (lf 1098953083654111240) (lf 68725718491165) (lf 68725718491165)) (node (lf 3293461) (lf 107759119401008) (lf 3293461) (lf 3293461))) (node (node (lf 12953329809) (lf 1116992771199516696) (lf 12953329809) (lf 12953329809)) (node (lf 1614019) (lf 860264503768612872) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 801717703512834060) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 1062960569982206012) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 819750800632234030) (lf 13355901063) (lf 13355901063)) (node (lf 4093992997) (lf 9298239962830412316700) (lf 4093992997) (lf 4093992997)) (node (lf 114912858300615) (lf 860288695306485802) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727329169461) (lf 747687705076613156) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114909770817673) (lf 981901280086278228) (lf 114909770817673) (lf 114909770817673)) (node (lf 64325255864371) (lf 1080959575597350958) (lf 64325255864371) (lf 64325255864371)) (node (lf 990909030104334484) (lf 120953259155548) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 114852675792889672658288700) (lf 945847188192903206) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1286173) (lf 9150539902853831098384) (lf 1286173) (lf 1286173)) (node (lf 138001260109979) (lf 7896134310629814681664) (lf 138001260109979) (lf 138001260109979)) (node (lf 778327) (lf 8117450172732132589576) (lf 778327) (lf 778327)) (node (lf 3211559) (lf 115455700910128) (lf 3211559) (lf 3211559))) (node (node (lf 125355601207458) (lf 136347495530520) (lf 125355601207458) (lf 125355601207458)) (node (lf 963883583311200390) (lf 945830694914506760) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943787) (lf 7305793435686459179020) (lf 16040943787) (lf 16040943787)) (node (lf 3309941) (lf 8707809066472044118084) (lf 3309941) (lf 3309941)))) (node (node (node (lf 9597722763) (lf 102265520603188) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 7084387486198430908456) (lf 1433647) (lf 1433647)) (node (lf 7583965261) (lf 129755190755376) (lf 7583965261) (lf 7583965261)) (node (lf 1117027414004498644) (lf 90166933192740) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14161207443) (lf 864770297587499024) (lf 14161207443) (lf 14161207443)) (node (lf 64324987297813) (lf 102259682132020) (lf 64324987297813) (lf 64324987297813)) (node (lf 712729) (lf 8117197971152999383048) (lf 712729) (lf 712729)) (node (lf 1007735) (lf 8707746001783609655338) (lf 1007735) (lf 1007735))) (node (node (lf 720662262378037388) (lf 783718697226534936) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362575925) (lf 1117005965339246668) (lf 4362575925) (lf 4362575925)) (node (lf 1876131) (lf 666609713886167052) (lf 1876131) (lf 1876131)) (node (lf 3506497) (lf 1062950674377441336) (lf 3506497) (lf 3506497))) (node (node (lf 8486322021408760414342) (lf 1135043453861691416) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436383241) (lf 105012756545548) (lf 5436383241) (lf 5436383241)) (node (lf 138554371817700) (lf 9003074034455920082956) (lf 138554371817700) (lf 138554371817700)) (node (lf 95668450910254) (lf 9003074072938827055186) (lf 95668450910254) (lf 95668450910254))))) (node (node (node (node (lf 7158066364012550996100) (lf 13086851096) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728186064937) (lf 1116978477548339228) (lf 57728186064937) (lf 57728186064937)) (node (lf 1053962173196812426) (lf 1098983322371915796) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 111225898279995991999184976) (lf 1098959680723877908) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 85771571798148) (lf 1135009371618508858) (lf 85771571798148) (lf 85771571798148)) (node (lf 62126769446959) (lf 8855392010868080934952) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241820755) (lf 891820491177246788) (lf 6241820755) (lf 6241820755)) (node (lf 113643749955258445950943288) (lf 7305793448880598712356) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 954848892909928580) (lf 9150341744470226436112) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737953558569) (lf 1080980466318344244) (lf 35737953558569) (lf 35737953558569)) (node (lf 1126020867820241050) (lf 747672308961034248) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3227907) (lf 107756703416368) (lf 3227907) (lf 3227907))) (node (node (lf 1237135) (lf 5100699672) (lf 1237135) (lf 1237135)) (node (lf 35738222010401) (lf 9298122896727891165262) (lf 35738222010401) (lf 35738222010401)) (node (lf 7852564517) (lf 8707628891700623392780) (lf 7852564517) (lf 7852564517)) (node (lf 3277139) (lf 945863679390810172) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13221601413) (lf 927848736091652124) (lf 13221601413) (lf 13221601413)) (node (lf 58827831894059) (lf 954848888547278876) (lf 58827831894059) (lf 58827831894059)) (node (lf 59928820162573) (lf 1062939679261450276) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662547) (lf 1098959680723976212) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187857) (lf 116559171977292) (lf 1187857) (lf 1187857)) (node (lf 63225878470707) (lf 1080959575597154350) (lf 63225878470707) (lf 63225878470707)) (node (lf 51132995510293) (lf 108864469794886) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315707) (lf 9003074047650059616292) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959660571) (lf 7896071233846752313360) (lf 3959660571) (lf 3959660571)) (node (lf 106115288719529) (lf 864793388137316410) (lf 106115288719529) (lf 106115288719529)) (node (lf 14832853205) (lf 7231952413996934955016) (lf 14832853205) (lf 14832853205)) (node (lf 3375389) (lf 990900775847247920) (lf 3375389) (lf 3375389))) (node (node (lf 319523) (lf 105558217064472) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 738665112055087112) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 7674674273965792755724) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309923) (lf 134148204068924) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1677860873) (lf 95668450983982) (lf 1677860873) (lf 1677860873)) (node (lf 7315365931) (lf 7822203205952626606120) (lf 7315365931) (lf 7315365931)) (node (lf 1071971074416656582) (lf 1098983323848310826) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 112434676543674628493180980) (lf 7231889378995314442276) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 936836693155233932) (lf 1117010368419266646) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 29140480991253) (lf 8043735274921919152174) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653250196) (lf 134153237332072) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139105067245805) (lf 93465468076074) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51131384569869) (lf 9150666003643397701648) (lf 51131384569869) (lf 51131384569869)) (node (lf 1126004372998013082) (lf 8855392024062220468288) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1802400) (lf 891787499989942280) (lf 1802400) (lf 1802400)) (node (lf 3162419) (lf 129749620686896) (lf 3162419) (lf 3162419))) (node (node (lf 30239724216359) (lf 963886874261880856) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436399685) (lf 1062924286098661384) (lf 5436399685) (lf 5436399685)) (node (lf 1941613) (lf 882782499758440460) (lf 1941613) (lf 1941613)) (node (lf 3187075) (lf 9003002007648207601732) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11476787339) (lf 117660831105076) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122137102) (lf 7822284270745919422504) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16174948559) (lf 105015306321970) (lf 16174948559) (lf 16174948559)) (node (lf 7986667575) (lf 801730897652367396) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 1116971880478343184) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 105558217064500) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120868889) (lf 666607514862911496) (lf 8120868889) (lf 8120868889)) (node (lf 909407) (lf 8707800044979138199594) (lf 909407) (lf 909407))) (node (node (lf 990878240020267148) (lf 92364077334552) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389140541) (lf 1117009263874179148) (lf 8389140541) (lf 8389140541)) (node (lf 1892515) (lf 738667307924226060) (lf 1892515) (lf 1892515)) (node (lf 3227973) (lf 7674728341350577111096) (lf 3227973) (lf 3227973))) (node (node (lf 31338833174565) (lf 7895963154052764991516) (lf 31338833174565) (lf 31338833174565)) (node (lf 860241) (lf 860277698713649172) (lf 860241) (lf 860241)) (node (lf 7584210991) (lf 738671706776043540) (lf 7584210991) (lf 7584210991)) (lf 864780748316999696))))))
set_option maxRecDepth 524288 in
private def p24601 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xedc1e45037876e40da819c399206540ae1ca902a85130e64144428f87320a3a0eac1c303a9075e0e181d6848b071c1224249838e0922123c1c7048d0f1e1db83c6879b0edc1e643c5876e0f12210c3bb0841106e1dd841a88330eec20c50138392404a188c39706210c4e1cb8312862b0e5c18a4495877a12521b0c39506c10d6e1ca835a86b30e541ac41f7838a07da0fcc1c503f1092e0e3824a858f072416342cb83920b2a24dc3bd09350f6e1dc83da861f0e5c18742cf83920b3a164c1c905910b360e482cc849b071c12643dd87720f721ecc3b907b10f561dc83d487af0ee41eb441d8776107220fc3bb083d12661de8498a14b169c82e508f838e423a2c5c58b214907662d581d8a08b072482247c180861f02860c08b16291f76304862e8e771f7439d406b816201aa3acc7dd0eb142fe11e8afa8ecf1f743b350bd80a2068285dc6090c5942e60a48176a16f06cc1d550b58e6e1f5a0a9c5eb0bda1632090c153024142ce05c80b5003d42c60058575203542be2a5855e9e4f386479381591b5d42b615282a7128142ae25184bb096e390224bc3bd092d42a61cc80b12065429e0d48367027e058a3a3c77b0e8d41d635d835a8487090c1ad43cb80720f2a536c6050c0616323edc7dd0fb526be4d78a6d12fa0c8c4bd4a6d86760ca453649af867a0c9c19c89ae9a97352c83a815d02be339283acd0302b233da6a5cd0119de056c6a54fd98b5a41d2598ce45094a3f6224bc64b092d26de59889b6892f03f424b50a58afa004c0fb435d872a0d72598cb31066e0c8453a4b31950e0c9459850a3808a0f324dbc9b713160c7c4e450a181e6126284fc2cf003e09040a8835e8b7316e42da870e85830704160509d85422b3a84dc26b04ea35fa84cc3bd01e6125a84bc6bb06b940861de84968eb740843ad5095814609fa1afc39506bd424e1ca86bb06bd42460a4817ca11f1774042824aa11b1c4432986d6851b0e6414641db838616ac0ed508ba116367c6cb82551ba5367e7ff82511b3d422e6ca8da304be36ca805c2692015422614490878c2218342c64deb827204d46bc4ddd9bd6421c6ee842b1be5421e6f5908708523782843c42f1bd737bc6f584411bb12bce70681351a510c7618e908721122bac19d8af2a1130c841948b0aa10f0c744d5899b06462672842c041022d420e38186a8a1033b241078f369fbb10c42168fdca0ef070c83b507f8b320f0a3c1c7b70f0541f62d586728e6f1edc39b507b807a075283cc33d0cb941de01e81da8e731db439c5075808a406a823c393208d41ce0dd83aaa0e31c4c35785e30a561b64312906f8fc61f943e3506d8162037a835c715074941a60db83aaa0cf3f2c38750658372027a3afc1350976043a071c7df0ebd0376071819501b9418e09a8e1083b3070c02081d8a0c306ec2b140db8166036a17fc38f05fd417e1dc8053017a0f7282ec03d2035416e03e841aa0b317e400f81450341415e3b790558fe21d6a3a0c7e50e813fbe81087909f971adc35a858c813f02c4070409b8136001404f41f5838a07d26f4c07d0839376e6f48fd51bb63f2a6f4cde9085a10ac6f84de99fde11146f443ad87260eb2829c189018941460a085089bb710cc2158ddaa04b02f4812504f80fa107a826c6bd0926147a825c6b302860d4a824c54d0abd0f2602183c8a08f06ec1d650458c9603f416547e1816206dc06c41818c761634341867682ff05fc0c881808e9f0cdc1928b2a8b2b16540e847298e9e1f8439450438076045a820c6bb0e1d40fe2ba856f07b11e1606980988efb1e143ef877ca07b0034002806ca0771a4409884eaa0730ed431a80e9091940de01f83c8a06b06540c9828d0e120c4a819c6090519048635c851e82370484003811aa06340c4133826519f540c6673826d1a2d01ce03d809480e301cc0018070a05b0eec816502fa052045a816c5dd010a1072815c6c306b540a607780ed0341409e1db85a507914096309846285170e6414550238c26119a7c6c1c91f1940863f887c4a03f1f7c3c2501b838607623c6c7cd0f191f061db901a8f3f10bc79a47238e461e7a38ec71d0f81407634b8db48ec316b480b47578eae1f843b0501b8b52134c1e5428787320a1a80cc3b707911d563ef8754a02f070c0ed472f8f9a1cba2fcc12b025e007a2fac5f90ae217d2094c12d0252007a1d5c39307554056051829d018d11262f4808d08910e9e1c583a6a02703c4165467b80ce01a400f46758cf615cc33a431da026405419a831d135d40568098b3106362722809c32f06320cb44db5011a01e36541398ee0a01f099c132824f1b3d40366bf8e7904c2396a805c26d04a63bba804c36b16813e36078864105953df67be8f83085a3e327bec43108863df2802c4451f35400e180834a858b07142bd82c503f13d9e7b39003200936de6db8d8305c23752801d0031d3a0b4c7b54f679ece0ba416882e51d0d400e16b82ed1cfd21b643688b310020a8442e486da00621b414e8808a00f39b41708f04a00b40147b3cf6705ba0bcc73e4f679d1e0b647b350059d123d941708f78a0070a7c15a87faa003014402a81a09c8f0a7c15a89289aeb00fc1e64cfd894212c47234021a00233f401080251ae933f68008cfd00523392800c023004e00b46734fff84ea09ac12f8d949ffb097c13582711cb5) (q (ReplayFast.packedGroup 6 0x1d148294095806602528b1c48f09d545861808232a2bf121c88cc6132231457608181a502c5456e35786d8a2b3026c2fa8db2a2af00d403651558572412a8a9c2b906a5454607882c6a29f04c4276514da1660a3289fc3bd0776147288cc0bd051919fe33f82fea1df40948478934a17f003c08b50ad8e4e1e620a7c14f03411fb609f86b10fda059238ec03b00e515b638e856c964707a414482870e12067c1894935817a42b20a3c14708d22c8c8648934a12306d42b04f53872a44fa598c0350e92007a594c19b01c12c9601c83c6964744640a347c58296150c0be41478f8a051c8644b1b8ae2160433b4b15806e2c2e2d3901695f704140b04ac1874e059450fc7450eed26ae05280c48f8b051c8398b0b126a0aa4792837d143e0d9457d814906fe2ca484987c500f60264019803f110734c479983fd1ea122067a982711ce91f160a382a9166236aa379c5e31355051e3798485028d07ce0f982c3003d051e8398b0b164a0aac8398b0b21de2c948398b0b0e361bcc2408b1b0bfa2c540dc88831102051c56083990162179c8a7862516521f443bc90e706fa0d9450f8afb229a052484886bb03420d740bd809101262c8c3754147a0e62c2c3798481163602ac592871b0bfa2c542f3914f0c4a2ca43e787c50f2e415485f4145828a051c33d513781264162890c145028e007a881c14d03411e4e3d387929f1b17040309050964704a47c646f3964624d437990b722412c8e49a91370de606d48a8847f162a2c6c04680a5018a1cb43c58b230abd42fe300913b220642fa591c5250a86153c5918b29081211228a8c6f3036a45342af514f8d8e0dfc2fa8f2aa29b2c948398b0b0a9e2c5459485f50bce0dfc795514b9b5e36942148da8a29308f476e5147885a3ce28a2c6890e1d450e20491418c02114a89fc6bf06ba44f6322870ea277180413e51398082405a89bc1af20e62c2a89ac04f00d944ce899844308623cc2899cf35085a3d1a898c6b920d7150437649ab814617fc83546f3943e24d48398b0b13562c9423f8b1b055224d48398b0b143e2c5404586f315f60d9c897c09b1b451bce0d390731616029404580c50e5e1dd48968b290e561e4488186f306fa4422896c3810e2a0e9a4d5c9ab20e60df458549aba0e626ac585512b8e0a0d7a894c5d3048d449e38a9125874e1b64891c7c30ee144861548b0aa23f017c06351038d76440a88ec03f078d446e143828d0c1a092a88cc4791629440e229840708122c8c2a09102a22f06ec2af511583124422889d0550e5544462a0855ea13f1acc204850888ab02ac22a49ab856a43a43bb87310352427c02f89aaa21f1b1429150d98bfa4362886c0a508aa0fc4313510b800e0b2a884c3a721c60312883c5ff053e43a4882d0cf0c4943b62f187130a6e050435784090db243b4284510382aa14823f6c6d90e8f1d1c3f6509582ca42540625101809a07d2829d05302c943fe2d283c4a1fb438c1d350fb836a153c2b050f9836a158a87bc46920c1075e2d381d6a1eb052c29050f38b760f6a878c6af0a1143be0d689aaa1db1db43f550eb82aa1b1429046298e1213b2311c6290de6188a874c1a921cf1c6c1d350e58df21892871c7310eed4386058828aa1bf153c86350dd806e406a86dc0b1218143660528452a1af1f2c31350d580fa0272869c6b90a4143462fe83d108a9433e3bc87d0a19b1494865c1b90abd43260dc85628e7b1cf43bb50c7836a157a84fc469213d43163c8872aa183182414550ad8c260a2a84fd0c10191426e300827ea0a3031c8288626a12b1cbc3a150898e461e0283fc20f1ced1d26024804b03411c963928748a0d7031431290518e661f4281ac6af0f6d405605280c69fbb181c3174d9f806e0752598c08d162926de3048288935f03f432582cc8feb072484f47f3873242223f8d0ab16611fbe1348d9e8ebf008c3af47e5854642b2121c39904851f8e2198fdc8fbf09c484d47d9872242523eac9af136d1f361c5906a8f730ec483f47b78aaa41423d5c197206916560de859487530e2c1d4427d872209f23bdc1af2029079e0df81e684ff0e4413f44138766104a0e8c1bd03a10e961c583a487470e2c1d143a187160e821e1c3b10785122e1da848a89130ed424445078aaa141a284c5550a11114e2ac84528e4f1dec39347798ef61de23aec77b0eb91cce3bd8732831f1ee40c747458f721d123c7c7b90f1d1e5e3dc87968edb1ee43d547318f721cc239ec7b90e7900063b680008e4b1edc39247b58f6e1ed23d0c7b70f411f2e3e687ca8f2b1f343ca47c38fca1f8a3d3c7e50f4d1e2e3f2878a8f771fc43dd47a58fe21e923c8c7f10f211dae3f8876a8ecb1fc43b247bf8f861f523d9c7c30f651ec63ec87b08f0f1f643c3474b8fbe1d2a3cdc7df0f351c063fa87008f7b1fcc38047bb8fde1c022b6c7bd0ad91d2e3dd856c8e931efc2b6418f8e92063a393c74b031d000639380008e4b1c9400047218e42000238fc71f00010e3602184cf07990d4e1c6835288a3156422844558ab21152208c3b3082110561d98414881f0ecc207448d876a123267ec4b919f941d61ca907487970edc1e54d75876e35d2851c3b72145425e1ca9096a1430ef4850507b838641ea82dc3bb20b5413e1dd904ea09306d482450c3809e40fa825c38d209537a61dd8de88793) (ReplayFast.packedGroup 6 0xb3c0e783b5062e07fc2e48c19235e307c60684ab0c6a07443a887bf0d2517260e783b503fe35d401882eb03a21d443df8bb920f22f0c2c086410b9231ec1278c5ea0f313045e186330d27197434990789773073c01881ff05d607443a98737059e2fd407484ad23990ed66ba8031047e0ed416791d717722fd45f08c1719bf46bc5fe4bb9977200c416791af19a6337c60bc2f7235a07425dcc3fb1772034c1f98c16a3af073c0fe81fb072e0e4c1a38c629aeb08fc16782b7039e32a4608802d1aea1d2c8d681d123ab07f463351ad8c6a12bc074874d0ea61d443cd87370f7e122c08784f90cb935d617b8cae994713e4245474b856e32ba11fc395072e45420f2c1e5047e1d2a2e5c1fd03fe318a2e4c395073246b21dac3f9056e0e541cb83b522a232bc17b8c10876b0b3c65483b517de073c2d88203056e06fc1ca839707320b1c8a882c9195e039400a8c110c66160401684af049a165462d874d0f361d2c24685c90b96140c6598d751945474e62d91d184f2319a8e7c3950732174c8d644158a0a10528e6c137021d472e14a82a91599472615082b51321303617682f71819471e349865ca0f30e5c1c9831c979f15e42fb4bbd872a0e5c1cc824720f209120e7cbbd179e073a8dcc5a30dca19c2532d1b914c947162f791c38b0219ca8dfc003001e047265fc39707260d22657c395072e32dc5f18c80979f2f3c65f8caea35b01ec1264cbfa35a327e1f08cbe979f46b41fc83ed193d2ef60e78bbd07320e5c2b781f9009a46b45e783ef080a32fa5e7cbcf07da2f6a8ddc9d7236346c459b51b58af210728d8c32106522d425dec1cf177a40628d7c395072e2f8a62ec59105c646ba616c6a906392fce2ac80ab031d2f0e1ca839705912ef68d68395072e0e6400180050072011401f81f90af209345f98bbd18ba09646164bbd872a0e6412683ef177a09645e151af8c6e311a5f9cbf717e60fc45db51ad872e0e64645c5bb00b207e2643cc870d3a1a6c66f4c87990e1a5c64550b58832106c83cc579001a07e26bac5d1209d314e0368c51801a025a625c04f07b5311e34b84bb0cb931162d484cd1ae90b3e1ca839701fa192c1674c218ba217ba597cb6906522cba601c3950732266a3b1c395073244a2383c32306421c1a193c63701ce0c9c160876301c61cdc3e99079021d0c9e19283270e0f043c85a865c839f1c1c0e78c51189609ac62241cf98060e541cb8c4b039e0bd416d8c53188e2f8e32082c8839f073c6108c4317c6300c6258159032e06740bb8393142a073c6108c43072a065c0ce8c4b06fa05dc1b28a129887169c83b4afd86ce2bf2383d1ad072e0e548a88c47039e30840208399202e15c42d3824718a2310c2ef8c530e0e0e5462586e905ba1b3c1a88afca35b073c6108c4f8082076a626c3930695073e62781cf07f231328d4c6e50ce92f0631f86e50cf12bae50a8a1306d228824bdc697028d073e0e781cb12f608ca4cdc07b048925ee01c9019188a16941338c5083b318e4075848a839f073c62391a903b10b4e3df8750839f073c610839707260b4c0ecc39723620e4c5758a65073225ea0e7d1b1072e0e641c981d91892311c7ec8c4d039e46c41cb839318a6266c60191bb005e13045e08aeb0c6e0b043b180e30e6e1f4c087865d067646ba624c395072e0b241638573000e406a5e0d1a905c6311a4cdcc53072a0e5c1c99151236a311c16b8c49069346cc1a441cf839e314c2cf859d237d073e4cd8c210b42073c62687c11805266e8d8839707320e4c0ecc1d915d629944bdd1ad156d073e8e18bc123620e5c09a897b039e266a8e1c58f21ba30842d08c4d238300e480c51bf98423f6462651b1872e0e4c1a391b0879716a41e551bd8c6e19728ddc395072e039407382c7188d428631f90a0a36346c41c98c49237346e418f8325133946e64bc832114cd46de1cb8393068d46d662983970726313c8d9814706921a6462451b38e161a8a8d8c3970e160e4c8d48c47236230840ec8c5305ae31243518348a36346a4623839707260b4e16991ae83b346a462383970726076460182d5235f0d1c62451ad853231128d5c0370b56406a8d4c395072e0b2416391510ae619040038c032036314c17b8c20a34f11fc2b151098e3606bc15a9108a27b071c0e282888c93192489e46b18d621b628d2c08b034e05928d1c5a9206d46860dc84850ac1467e333866f210d46762408562a33706e42428562a333158c0ca8462a28302ac8a051978e1218b2394c72903a146560aa86c50a3d464e33586a6a32302b4057801ea31f438c1d4518d890e158a8c5c1b723130d141d65187842e39da3f6c3750fd946168c291871d16084c78c51878442086c73551859a52350c10a8d0aa30701ec04e5181a30209cc1368e76a30336c41338d8c9b0346046d082671b014606139826d1cd545fe6e282651d1945f675d8f5f04ca37d28bdc5bd15693fce2f286dc9f9f04c427740fb9bba1f8c7e784451fe503de07d80f7034145e68bc85e713e945e62f485e513a945de001800d013945d60d6837b0e2a0cb41d251738e2a1abc2959124a2e30e540a481a0a2df05241af428f83d20a3a8b6c259184919fe7368da304b23b72093c1270cfd45ae03d91698ba609228b3c149212d459682a876f07511bce0d3871301161bca829c1a70e62))) (q (q (ReplayFast.packedGroup 6 0xff46a44df19f9e09ac1348df09f9f37341368fba9f6b0a0c0fa800d04913bae775826b04a23bfa775cfbb04aa3baa615c47d18550c9e177832683e707240f94c59835e316232cc5970cb1038e17080e29d5346048be4e158e263fca379c47b0de535d638d9106976f00ac5db4d69872a4102561c02b15852fce1c88bf29abb02ac8a141438286427a640c47121a104b60968c8098470df461147c5835244b2361c1b50f89090e36182429aab132c8504ce384c6093c7764cdf84c6093c7754cb787d20fd474f4caf807e4352655d1850422087c68a4ca98aee15d42b78033009e027404c83dd01a2032c82c4ca38a16107a64ec691229d326e2a19090993301ec03b828a992f015c1eb4c938b660f62648c70d0e1204bc2768c8380a60682640c1ef0625317e10e8223230d316614e83a120ae1f62057c1b1015e0682629cc8118a6317c1f88c5898a732046298d5507d23562640cc811905321611680709903317c6408c589907314c6a84c8198be100c7e24c5998b23f4a62fc3f718bd31fe1f183f51d51317e1fe83e51fd1316620183eb1f8d314e6298d6907c63572629c3f507be357a2e5c5cb039d312605981a0904f07141dc85bb1f95209641288270b19311e0d481af035a23ba3cec7b10f393106620844108563ed2620cfa1085e3e6a61acc3518822c0c08189c29883042c082899c986b25ac50a8109146930ae2fe80a50eee1dd439887970f964434063460b8c161632614c5e50e261892611c2ab21d1307e0418513083d306603d824a982f10942278b7498230134036456b8c8219ca20ac5050ad6105232ec22d00dd0f362d484cd07990b4e257865c83a30b4c0e84c0f8b0215cc2fb4c0b80f60922602c5a5206d17162d690768adb15b42e246598d9a196232ac65517552ffe00a811697fb03c408b4bfb8b5a428a5fbc5d304952fd6856845297db00d41158be5809a01ba5f1c64117c303c41664bcf8b562f2e01b90168f0f16a48e0471f8e3e1e1c1604bc18ade2f3a5dbc42d07851d8632082cc808b01143b04af78b5641da561c44307852b06055913a957310c40ad8a40956f0ea4504d0d70ee91e8689186d68f0703c484247578b4e43723aac2f703a11d362d391388e97174420c4737809e0f5a392c53708f6022c0d3871307020ad488a8ac08e0f1c5435791248d2744cc8a546399aee38542168e108c6f07140e182308c67016487945918b22311a087c7370f42328c087441580ea10c420a459984b2349a2b5c56b0919146e35c851a8ad3174c2f945658ba2107226ec5dd083d104e1108e7a876b052c29143b1a0760b2a160c0750b8e0b021a8c2611cc10b06219841284f30c04165424d8f461ce4087423f810602141af41e78d223f3a0f2c5710ade115c1ec81e3801a10720f0c015013903961da80e503ca07840f1863303ce0b6416f8c0e83cf18cc2d08031093a079c607870701ce1d4c39b811102ae0fec1f98bcb0762324a0f3c6330b4200c424e85690ea61cdc0f380e70222055c1fc83fb07e62f6c1d88ccc83cf073c1ca8399180630141a882791571078e3498bec83c307941da80e517de32040e78c1103c20bec64282df005a32340f185690b3632cc8e7825718b5078e6468c811822039c16f802d093a0e5c1c9874d0ea61d443cd87370f7e0444087815d1956078c65b834b0b3e18dc8e341e381ce12742628ca90c7209320f0c1cf23aa00b416f80e7039e07840f140e38b3e18dc0e882c101c61d320f1c1e30e9a07442b3856505821d5c0f341e38eaa038c11f41e19806474a0dfc1bf03c2078c39244bf83522b02256c10f0a0219721d8c0d317850afe019809c83cb0ed407284dd18fe32346078bed0062168416f80e70e0e1d4c39b878303ca326c15f87b9022210ac0ab8c9100fa027401983fb17950afe25c8c0e83cb00c42d08c7f181e0b7c383874d0762473c62c81e5095a12fc2608c971932166464e41e5839e06fc1ca839707322bbc57c8abd057e0792383c1cf03a207f463244dd876a1374349c25704e22f943b18bfa89bb0ed407284dd01ca320416c81cf072a0e643498c5b06a2474455c4693a39e09c4659463387f2320a2b4c1cf03a207f412b8c0318a909e613c8c0689bb0e5426e863318160b6457c83510ad118ce1ca839305e22be41b28b0289bb137425c8c0a89bb137425c85688b33168c5e045699806301226ec2d906a20e541e08af6876b30ac1fc8c3a86d31c641d4424d89ee122a11fc1e70ad20b02072c3b501ca0b3c1ca8397058e454416480150c820e542c08399049a308c6208c3518562ffc25681cf18520bd411f8279184908fe1ca839907262af455c8abb09ba0da41b38ac30aa22822072c395072e46bc164857301ca41dc5fe40e5872a0e5c16382c90ae616041cc8015049a18cc072823f0b32073c349874b20ee2fbc5f28be704f2130401782ef072e0e641c98ab70e0e2aea3a5d07717c11a4e1ca8397059215cc624869320ee2fba349d07717d608b45db83fd17ed16661da85990b3a165c6158bef188632ca2ccc3b5072a0e5c3a5859917c631045fe8c4319c50ed615b83b50b42167c65743b5876a1a4c66f8d75047e0ed43498be1059e2fd40188c17039e07f45f34c0d801a02625e1c03318a52ee60038015012d1a4e1ca8397058e1726003801501310ed66ba8031047e) (ReplayFast.packedGroup 6 0x1c063808a57833e0362499c0e10166185234ac54b0dcd08fe0db83ac83a71c243514073847e01cc0e9826b1d320954135826d208e15c438287090b561ba43528fbf1eea3744776807b04920a0c34a8cb719511a56135826d1ba2411c30d82ab055a179434a8fb9128a034c11b492183d20c4a380c5710ade1c3487980d9189202c430a41d384d6074c74c46cb85520a94542469585560ab42f282a7124241a4544454787f634320e9c5ad0a8e08b40e9826d04d609546e88fa31a9a3bb434a86c987ee3ee234ac5711faa30622a3c26d04d641ec6e84073847e3ef42a38073208e1c1437485750e1a3fec7cb82e9073a1a5452b8b0d04d20944156829706e60e246fa8f01125a2e4457a8a1500f60a0c0d88285029208dc0d0835d01ea19ea34acf97073a1c243528ffb19b6337482387050dd215c42fd826904a237d4780807b1f6a092476c8613040a29f45448a87150a1b2c364869514f61c0423689328a8f16ac75d4073847e3ef42a380731d7527e61fd8ea68da302c414340738e0a1ba42b8822d03a609a41288a571bea3c0415582ad00f6306412482850da20eac85b81b700e51b464fc8b0d128a0e0c3688a3a93f30e241c28a15125a1b460d88fd501c1151e38286e9047e3ef42ba857104a2305c8428ebf1cce01ec60c82490c260a1452b82511cce421403d870d0e0a0aac15682a713f242dc0a48a7b205a24545448a7d06ba3abc04981b10da210240d08eb9150617e42918547092d305e134907b1be924ce3e5861e918f10b47fa423f8ae208fc463861904d6095449985ab210a3a2472e807b043e09241418231214524ce463823f04aa09ac30c85710e0a1c2437486a51266421474e8e891cba01ec34c821f04922ac4141823092671c243528619208e24cc60b8cb7996e0cbc19689f2996f051c19d89a8982f2da45848335138d24ce2d68c170e121a9412a826b04da186482385711ef23dbc6dc8ee500f60924141823719520aa44998d6b196e25826b5c5e90ca62e3a499c933196f034c1fa8f7099532dac5b486531611305e38486a50c32411c60b821f150a2ac419d8988982f095413586191dca3ed4767820921ad231e11f90470ae2231c2d485ab1d4e3a6c8428e8d04a2087c1ce8e6700f609241418231150a18741568eb307fa24540698d16918f08fc82387090d4a231c74d8e8d1d7e094410f839d0d32399c5438b6904620a0c3c248c78e121a9438286e9208e231c52b82ab182e0e142de8b6c982f16f40a34b9195760e1456848c78e121a9482385750ae61c147e08f770d32087c2d881d3028e0b5c1778f691c7a03c45f082cb025a007c0a8835f04821e145b4829315cd1e161558297159d16c655882ab150d15b61418614847f15c43868785196e18641358255047e421472e807b0492184c141902d04663a5476a8ca91d2e305c749423f996e1e14135826d0ae21c142d6822d03a616c42b688c7047e3f54464cdcb0856371a463c26b04da231c6f884371b8d231e72c807b01320274124864f816206c4070456d8f0a07ec65b85ad0b56089c11681d30b621c14374826b04da427c2b68fd51f9d16c612a826b04da15c42d8909f183217861fe8d248b633b9c60c8dc68adb09ac30c858f1722231c4648b130bc20fd47d38ed30c9e194c2d8856c996f1e142b8870d1ad616a42d58e9b210a0944733807b0492184c14182331daa32a465b8eb29ad71e142ba85710e0a1ba46b58e9b210a16bc128803f1cce306403d8ff30132027411980cb0cf603440a4917101ea0d726b5c5ad045a074c8868d6b1faa424413491249cab10b46e94d6b8b5a395452b861d1ad5443611685ad0ae239541348251221a3064892cde1222b0ff467d510d9dee0ff4693510780f602627f9c705007e3fcc72c50f38322066c06c4fd58ae615c43828e5900f6092404e8099050a052406a90f29ad735ac1fe8fd4a1e70d748b88303215b03d41654e5986be45bc0a8809c9cab16b484847858f0a396430c90a3041209ac12a8e551f6a3972851c5710e0a435c54786e9210a09ac12a85a91d223974215843718323a5411f8e969cb31e142b887051d363964856861d151e421412890a31cce1ba403d85a904923a9c3098423205a3aba72cce9b041239647da82511ccd42b63c28eb31d361c1484282511cce01ec85186e90b523a9c76a83fd1a2d428e3c290a31d3541e668b8ed581a6364e0198098847f1c1422c823f0839347e0d881768f0b1c142d685ab0dd21e1430e8d1f21ae08241108ed504d6364a76ac2a3054a2d3c834894c9b2715c42b78437087e10946a28ed31b8e42b47cd4d1f8f0a187438285ab0dd2295c2d683f51f491e1683c826b20f2186438285ab0dd209b412a90d7041208848798ed51a3e364c760803700f61e12879cfb520f6422a86bca8f0bd22aca868c3e31b9142b688086131bd141e638285ab0dd241e485182a714ad428e52b82ab13f242dc544838514cd41e67dd85ad1f4a0ff41f190791a9d428602783d8a13f371c1fe8cee94af295c1c2837f0712287485b8b0894af2c9c1c1837714ae42dc5b550919f4a0ff46a75085a10a09ac1348d8ea10b360c1368e9aa0f33ebc82bc45d21853ed62b8856f1f6927e615582ad13f20eac0db89210712240a4fcca89071227e2820c1b101b13fce1418c0a9f9f3a5c2d6822d1f3a)) (q (ReplayFast.packedGroup 6 0x17b402f80c10e561e44229840920d62b2a329c6090ca62b3c3a384fd1591194e1c28ac50e22194c0b38a0b09fa4124564492b92523a944954a5b9d4a250a491c64d0d452456479829311ed1d1e384916e8a93152487a4167811e040c2f4853702ce1d1c36e4913a18a0302152c345208d0a46039860920e60a9448982a30522248a489c2a512260a4c48a42a5854a0aa414a8a5a9de73bcc2028f009de716943158efd07fa3bca75fc1310629112e1f2844a9d4b19a43514e959722446a6efce951bbe287274ac103020a2c7a6efc10914a134ee0f4823080e741cc0394c7f85c60bdc742451f9a2a0b8469d42a78322147a039c0730b461c243518ddf054e31fc74a89c698ff01cc1538ddf13e613ec63f89e29d2b0aa447e4ddf80e6168c38486a3054e01cc59d8c7f0a02415a63fc1b90abe152c2fa4b3b8a0213f45d4493386760c8459d47018e023ac2153c2ab054d16c62a584de854f0a9c15585b08feb437c2fa45b180e6168c38486a30fea16c415688f7224a01cc38485f509f213fc49f912d215e152c0c98e950ab91fd62d880730ae215bc8ce86150bea0aac0dc806900ce16942d385a30aea15cc38281d3126611a42b0906d21f6377c2a5809d04560a0c0f480150fea3d9c77a8146926706e42d285a7126627244df85bd18fe0f0485789c2926706e428084fd12653a8e09584989bbf06e483690fb1722027263fcfd31d4a034c1328dde926742bc5b0478f8e02093c77c83e31de51c0663f8ea28b6301cc2d185df0e123afc36591cd214606e4499870108d217d404382a3151e3ed450191d3054626242d8878e9f6b1c142a786ea8f1f06b438c837d074a1ddc3c791cb215e2a7a2d8c709062e3ed435285b0a14701cc8d691cd1d7e01cc2d38a850b62428c1a79184a39b0aac8e651d583320c528e6cebf054f1b2c03985a30e120a9c2fa91cd23a71a8c2d851cd837242bc27d8a7ea3970f04299844aa35b168c0e94ef595fe0aac58185bd07823bd41278ea49d7f3afc03985a7046607a42d187090d46169c1a582389d7f3afc4934729870628da10fc10302cd02568348095052e0aac4c84095938e0a4c4cb40658e520192039c57700e60994133821f012a15bc8e58613239a42848e991ad1be9474e2bb821f012a01cc8e591cd23a3034c86451cd8396473411951cf86aa06828e6c24f04ce098c1418eeea39715c42b7919d0c293afe2b8856f1d7e18528cec1b92339471e07c81a0a35f10ac3dc514b82aa053424c409580e602548a551ad87da379a77fc131062539366748d9b07e2367253ec00f00d9254e6fa8e4d1bc104b66fa8cfb07e2379a04ac073025a15c42b7809504ce093c4a986151816349c8d68a7d1dfd46b62018f0092a7184c2439060812b40f485b8094825b01cc10f91af12a604b44934953849e099c0e589270c26121c493861312a646b28d7c92700e6093c133821f03960aac15691af025b04b41158fd4a35f184c49d8471090e46b677f8283046504b601985730e0a1c24036903d001e01240f5812d012a446c0a482cb06b93fd67fa8df5085a3f8210fc21f229601ca8c3c1a907021f328c0c1b901b145be33686a2a28703dc24c421f843e41a48a14a7d88ba29f27e4cd271dee0ff4780421f80e6087c15182a722dd087e8a18073049e099c131821e9ac33f246b083e11ab53f261fd83ef1f9129f677d83f11e01087e53086130ae21c147778c1900f6087c54c8de9151e3edc2048aab02aa14842a1809d006600ec4c48d4f026a38f210fca610c2615c438282ab14fa087c0698d4f1bd229ec7db8409150605542908543013a00fc8bec3fb1f49087e5308613043e3eea8b7c1cd1611060e081813a82cf059c0c18168a2a306e48a7c4690ac5450e03991432295393e29291169c9b0f8c6f346199c9e1864726514b84c6099c1328dd2a2871b2c89dd0b7013544ce1ec80b9050d44b615582ad1279449615582ad128544360a6867a9fab00cc7ea8033220e0a1a10fc2ab054e11c453e4205843e081472b4927924e0aac15682971245428e7da82a3067a271a7dac98906762a1276ccebb1f6a345a4efc4f509f6277a2d8c5b105460a9c5b44d8f9db2363a84fcb4f05262b5a848c07d0131415e4af82a916d13fee01c806c8c3b3fcc75483e30c3a09b46c24ff39b0e09b475647e587f23612365c6cb0fca0aac15689149fab02d404c4d13845a367a687cb7d0bca2e02566cacd08020fcc6874acd9d460fec6894a6194c20aac14b82a714b529865668a85052629820fac05903e93f3e68282091a293ed61fe8ea69f4f00fc04e4f698bca179c5494e619ed2305c12a8e6507e239826c7ce6704a6363a5c8c0b517213e5e6058f699a2e09546834ed984da09546be49539db2254c235894c9db30aa42398b588d2b1c1434a46558ca6195255fc50115cd25065848293157d249e8e589410526249a566c2a305222b32365c6cb0fca2472769c501028d3afe24089329d731c243544e9f800a00340374e95a0ae13b2688c04d00960c52628c00318a132de1f68d108c3b3aec75683e31d4d186e30e861b196d187675d861d1d653a367468d0f07c23442746c3ef07f63a7a72cc43308a537c638486a3069535ae22e8cdb80b20f6260bcebb182e345a65bc6191d6124ce0dc85710ade41944994c1787e23ab25c8c07b050d) (ReplayFast.packedGroup 6 0x22d608b84d68fc722d441745458a8a1b9a07dcddd01f61f8c22384431fa135ae2a190c68d63178c3584cdf8326157a654c54b0dd52ec61b6836f147505a60818168860f08e41838232974b06b40d2890696d738a47b282df1d112d9e565801e93db1c344f690bd03f1265e5dc904291e723cc4cb40fd81fa12625adc5410dcd23fe5ad88ff12860cd447b48ff865a0cbc47f4b5b828e24b419d88f495cf00cc03648f38a0223ca4cbc99716b62da414e8ae696b7391c84e499796b6257a479c997239223dc14f88f2932f271c47e829d132d2d6e7238942968725ac1918968965f22241918814916b22d4190888c96531b948654acf8b4617ba565c70d158f03d48e34abf819e43224e2c4f51389295e0a8910c81bf06e4059848101bd28de81d834a874b1c641d24a318c820b2a230c0b308c126d64da8323138d24ce4998b2e93db015448749eb93d60fe42028d4493d73e8c1fd8d4c93bf277c27b850109fa2e924efc9df13ca13c44f649c18b660f524c8c19314ad24562b7891492c33de471482e31ec911ae453846b114525761b1837906f628c24a2c1931ad52026320880882d30de472a8a1f02d124562b88614921f1c3438284929057190483e481980f201dc0d047ed80a60f62388c5d704911a5604081a0892716e40fc429184ce3bba0b3c16b0139025614881670d2a0254249461983222ca20b3c82b02ce1e3c2494491a0d229820b3c6950fda0a4c2488291103225040b390490c322da20b3cb6b070a2da43888ca9146e059c5a7482b8a021fb41498945103341a424948099272136a403c33514cd1ffe66f8e9704a2398a3f6c49105221a5455f478f837242ba3c2c54f23411a568cd84938522124c8398915052a0aa44c84493852241cc280849312520aa45674493852a0a4c4a144918522124428090690f09124630b9073124d0a46039829109261824415882d210e184c4f986110e121a5424884f513d51a5630489f309f6278a249c29120e61824308861300e60aac40d88191392421c3c7860f0d2a124a3c7c9c10b7a1c2465589cb0bca124c248878f1389124e27d89c285231824039849305221fb4368860f0ffe1a5428088e88fff18242498b3a8fdb1824249907320ae0a4430487ff101201cc56386090fda0aa427f89548fdb182430c4291892641cc30486110c2601cc38482910da21404403908717623e5a148c0730c1232ac249907320ae1fb41548961035a0a443bb874506fe13fc4aa90490136243c4a68537011e05942f481411be614fc4ae47ed8c1241cc249807319561fb45b59049146e026c5a78389011e17a46e947ed8c12124c83990570c3313fc5af4493892618640dc90af0fd9186624990730c1201cc40487ff0c322b1e3078694927f01cc3074493892641243f6d073055614044a24619a0e60aac1568ac72249124e15590730c12184c039893f0da21864280880716b62db451c8b51210e179438981a50712023c29b90ed0fda2d9c2498b428f1f0f543c74619855641cc30c894589fa2d8230cd0730556186427f8b628c3301cc8398609195617941558c35023619d471e8619070a1944581493f80e6182465582ad055641cc38491250d9620243ff8945120e421c2f28389125a0cd47bb84f906962b2c49f4ff389ea26927f5c4f513dd3ed627a89849763124427b8bb09f2f182459d4efd820604245134ef98bca179c58b44938a7e124c8ca4ef58a96445a779c2551cb93a96805908a916336048bf488990360ca44444807916a0aac47447fd8ffa0ca43fc47ff8ffe201c15488b08fff0aac15687fe90133a9445982a910113a9615582ad10013a8e01d809c9cc300441ec4e5583520de41d247a7838a070c11746b38af6160430a41438ab2050c35987a69c0f15148264d8f82a209226b5c19f01c1336e29f855e995717342f847bd8bae302a3d3c7a70f79183e2e685f28c17183c3054c179f6e39547d24ad18016006404e4695a33e1a52565c1e9026240ec325831494b707a41a18efe89231244097c4eb09ce04bc1ec493b877a0ee4273493983920ef4325858c8f5707a43d5492b806601ba3e6d03b068d1b460e381c50da11e4e03985f2843b32ac10e91848f1f0f447f54747865a051a380c4ed1d46139a329c07f049118760a187931ab904b60ef8e0680e704b48cd807285230dfc19d87cc843f023c10f4221842a07f469042078442081c1098e56825b01cc304870920e6194c3c7812d05220a4c49542918e12296c4a2412d8f1e01cc30490730ca62454096829312521d1c27e8924825b1e3c32990731272250c2f48747125a1c0449e8657025a0f04565412d80e60a4431884690c0e18242b8856f025a099c49d8ad1214240f45928ed50c392b467cb9030927701cc31886090ae215bc02d82331ad639846058ea907e23fca3c7c0730c1241cc3298501122904b603982910c6218242b8812d0f1e40f41248ed514151e3e8188d171816093c693470180e60a4483986531272181c49d846b0c1215c42b785a70b4a18ac56890a1207a1c04124824f0f1e3bf2568cc5319b608ca565c5ad0b563f8a096c05b00e618c430485710ade08cc6b58c17049e09947798c0b02592b1e27f893c8ca701cc839860905520a544c886531575282e8078d8e8ca71824562808d0c0e2b1c23780a503561c142fd865315a2)))) (q (q (ReplayFast.packedGroup 6 0x372360c155221d1af635e86c10b19482e3038462a41302cc2325207896632b229dc41102b61e243d9853a99c312ec60d4c798ba2163232ec5790be5163e01b865c895b33843ce85a5095a0ffc66e453984ca31e2256c5ad0b1e0ffc61e840117ba11a459284ad19aa130c2ae44ad893a18d429c848919ae1e8c3cd84cf0e721f4c60e802d05ee03a425647af881e1ebc9024539887614e2208c5590aaa1042902c555240912262aa85570c6a12223cec3f307fe32c229cc5550aae18d425385390f3a122229cc5550d9a129c29c508980fa007a3dcc5550aae12ac31a90890f7148163668538a113422424445c780ee01f4231440f8ab215542e3840e882301d42084ce187fe3382901c49d078d48060ad853a8f5f407c3d751ff8b4a0f228fec4cf235947ee33186690c1547e61cb86870e1d479615491e4a3ef12143174e51855e1c6c72844dd810a1372241c483016240cc8f6c05923d947d634286a48ac3181c2b0819508c947ce0048017013147c680081f8a3df02340478904a3db16ec1ec4d5f87c2357a8f5c68d09d91a263448146a3cf182481991e7051147a632482c89fe70f8469746898a023fca323cf5b1e8e10cc6d746438c8e190c38744ef8d121c3c32384eea3cf02d4125463d8c7a18ec38751e5835e478e1bf83a6a13702ac84d51e18d061a042c651df8a4a1582063c1af018d47762a5855ca31f1a1435140c7a31e031a8edc2b51111476623f8fdca3af19ac3514f5d8cc61a8a072c179010e0392762c68509d939462ff80a31f1904be2b78573025e1c0424c800f07b108667ae84b11e7507fe76281ff0432083472849c187aa27048e9c5b70e1d44f6319828d0c262702859d13d003e42cc026828c9da32a1c48f82b5156108462de8a6a83fb07f41088ed08eb706bc690427f8bfe09fc3ad8b2f8e2e2cba8e6d18f018944b631f84949cc344b41548e60a25b44b449e5009a0120ddc1b28af8a0134024581512d85562552730d12d16bd15fe2bf8e60a39713c446c50fda1fa03228e4c57b0fd9442623a91089d8b3c647628e6aa38f2a842de8a9ea35b010c1e347a186f61c543d09174a343176420c519f856217f42388626a2ff1c0c351516f8e061b8435151058e3644141d1512580722f92284c4090bfa1c4c2f1852b0d5e187c3e7876d0f2e14240c48452a237056c0af8e0ea0ff17043114edf9b62096476f4fd39e6e36c42168f489f233dfc1fc8f908de70a843794a0b94163f4a2b6c5d70ad908863158220974b06ac5d24a5b8d0e296a22ac60108a9152635c85489dff1a4477f41f58b7607d25fac55917e9043e074810e9f1b11f47c650119e323c3c1f18f109d9700cc069901083ff3b2c0ff8e76a0fb11746494ec584063b12808d0fb01393fa678d8f0f088a36826edcddb1fd210dc21f84251bb1085e10b907d20222d4283ec339067a26fa6dfc1b90ac110d622184351b7d40c634d869d1ec1404619b89d6a01b001c007806e9f9f3f3c8184fd3a01a41f480882591b651d6683f84b70972387a112c2250eb21dca7e7cfd31f9d41b675d906d1be93fa67f4842708723f427f4cde1084637ba7e9c27504be09c46be4fcf9f9e360c12d8d969f9f09cc7e74fc59fd23f141f68fd29fd30fe41f08fe880230024008806ea157013c6494e4987c20fe41f98fe88fe31fc485584b9094239221efc3df07ea3eb2886c5a523811cf639e83a08f6314e43bfc7b10efd43d65a490bd86fa28fa14cc29905622b8206dc1b90902036a68dc0b101b1081e1038d1a94bf297c444456d8b6a15b2851cceb07f6369284ec97f14f60c84537507da01a096c8084fcf84c209d472e4e57a0fa09841398d069a43297c8734d1d99da0ff46dd4d0b99e233cc1f18cf89a0b170c2e08ba894bf433c312412182421592110c5a50c1d081e10382211f9d088e52f8a7f053e2a7a10bc97f15220cec53d420b8416085c68a8d05041a342a10bc217043207fc69042179a3a350a105d09d0446082c10b8e56a13b4274729820f1d15427610d82011da134761018d1ca0ff3cec25d8e109a3741fc6998d1b1a1141fe84e907f1ca1427610d82011d9541ae69982191a11078600381e09a37086c1018d1a910718d432f43f791060fdc1fa84031a590fde69983f71e6d32461ea8c930fc641ac2878c909a8b170c2e08b8e8d931b246a68d4507ea3522364c6c908060ff47ce46c98d923e8a83ecce904b6339a836c2591e01166667d85991a2d3fde14187109fc73fdc7f184a31fad3fde25084b71fed2d9e0e48b66a0d7324c3f1800f093103f632580fca017402c7a083e11e6d402e1f683f91e5d2d0e7708b429ffb3ff469983fb1e6d3ff620283f91a593cf679e900b1e6e0f7c7a04f3d9e663cf41f18f509dc33ff477082571cf1415e76e82611e553ffe12e8fff1dc12d0e76e8f2b04b639b2504c71b141243a24b9cb4312e540c66e98eef04b23a6a59fc371167d2d0e19d8b42a01f002400b809c965f16f431347e38e1216cc09789c081cf039c3f148898e360ea2191c323067626c234ccdb10d3236d2073cb2f06762222071c0e701c5189638d8624a0170fa41fa8f2e9f2f1f2c3104e638e36188272ac1351c51391e38d86211b1f433c8734acba0ea363c84b4a298e0a0534565836092e728a419089729be706b40d489729bbb0ef400583b7003a) (q (ReplayFast.packedGroup 6 0x1c4c29b83bb077a43b423688af0d82224c35887eb0fd21e5c3e5845507da187a1dacd0b20d221ec68583b50c1247da1dacd0b076a206c83483bd077617c436088af107a22e41c3927b114e00740098019001622cc876881e8be30ed4685881b20d220f445c83870aea00642c1800b202e092c86d85f115a23f3a40dcd0b20d2342c2c5c1b90abe152c28dc8ab09fa206a284c5410a350f9657d881a876b49ec68590b7114e02c42ba858307ca142445c83b50c12492c45185f7216217a473c45098aea160c28485f31a1602c41f281b1073200642c1858a8a13342c05883e503620e6400c85830a12162e85490db0496473c8b34509a4f642dc45388a30a1222ca1f2cd0b216e49ec45385750032160c1db83b907760ef41da90a921b6162c12588a30d8222bc2048ded117217dc2f48e791fce3f4411483e51acd37b668583b50032160c86d824b0b0e00741659166876b42dc93d88a70aea160c45983b5114617cc284c5e70776152445788a308123d2c7db83bb0aea09a41318def20ee3aba1dad0b7116615d42c188b90be242dc93d88a70bca0edc1dc83bb077a0ed41b988930d8222bc45184090a123f9c1f18fd0876b342c85b927b114e00642c183bb077a3edc93e824b21c21c141da8deca4fb49ec85b88a7003a004c00c800b07760ef4360927d115d39e600c858307760ef49418e791d363edc127927f1ddd39e61dd83bd04c60dcc7578e7911254a0e00c858307760ef45a18f4b24ff092c73cc6c11bdb49fc45741cd839a39e216cce2705b1342e8398d0a8a370eec1de851a9a17200493d88a71146342c41e913f115e102493a808d1bb30edc1dc83bb1bc637641f18dec9a17228c400801300320edc00583b902ae022c04b881b00da017c68552819002228c00c83b700160eec2a785410a9620f404b88af1156022c20483c11bb105960458164a27f150c89f527f803a004c00c800b24fb102440f527b8c260ee41dd80bd08cd49e60cc819302f549de342893aa27f052c89f429590020a5442e5023817a408a93ac01900160262939c42d118149c62b7857b180505e688e91ad02f12bf61c08aea92bb2bac4ae8afc9f8318cc88c8736892312440278fc11d4202c40384fc1a4e201c271ece3d1d360bdc7e04e879d0e0bcc16c4e879d0e380c16e8dfa9d0f0b6c17a8e86a4e347b4027892b01bd3a8688c8c9305193626371870e94c3168c9344491892201c2014c0291b1200ac7504029805200c46ec4491a4e2124406b83ab14c108262ed8248840b16dc3428c4a83fb07f41028208a4e31214248c4910c5e49be30390aaa4db17342e7870e9da33b4415982b111ed440e140910317ed49ae158893ca4d3421c2c685d30515499e2e88ca30b4631e433385f6a39f0c2c8e752659bbe25c408589a8855f0abc4c452638dbe1b8c26f51938d0e464a8e1c5cd0ba643824e3c57123850abe47e82af138d3b46478897d056a26225b4c12b24a5257e33186690b19250e768895f05660ac44a1495f92be0abc5b4526192aa2a7c1578b5ea4b70acc15a8a7e968b0e1c5a24f899f02128c7c44e459c8a12cc7214e8b8bb60d721eec5b70d0a0f7214dc22d23550a6614c8ac905362d7a729c5d324b502b605980ad083908260fe8e5304123a2a92fc0950c5d07f610a81fca4bb326404e49c3a0e6270a087c4a5021d496e5fb824700fe0a32783d0451e0d496634286a8a4af02c4146525580da00dc11852538d0a13aa284c46d0a1149462e98c189fff1b4c83786208fdf422c3f78ffe8fbf1f7c13190848fbf1f7c73c826f1b653afe3488ebe9e173c2c16f8e1e8933131424c524f806e2f92288c5d90a22107a926c5430235468628891a083cb079422b9019000600148da83d8893318fc28584989c4f0b8417982f71c410b6616c82df05e23daa16cce3f05b2389a925c1e9051943f60d7837d011243f2871d0e301854926190829f14bd059609f837502c91af62b886bca48f0ad44984aeb95d625745d88a2a958712f456152458a163552921c5730bdd490615a84751a4148fe2d185f2897f023c25f523d86f2051a91dc5a70471328e26f8ca309b527ce0029026819324cc4f940c3818606140645109814a44223cfc42b0f3d48e68f68c9ca46f0b8c73d46b18e261ac27f7cfef1ab948d605e91438c86450a34ac24500fe1a52919c34124631a1c354481f9146228400f481d903e207400f522fa45e1d1c4eb522f865e0cec4cf522d937e2cac18d8afea4573e8c7ce83e91f3148a62c285770bed489e0a38501133d48962f385e9175532ce2f385e9176932362c185750bdd319e2b783da98b70d0c3544c0394da18b25f7cc67191a32cc62d8c0304da2fba62dcc8d1966319c12a8c5a991b319c646876304a2316a911d03d0ac94886814921f806a047288dd11b1aee05746d141d18b3e0744441448d81d212bc31a848ca43b2624501810314d5486e36a86f90c4148660a581b50a8605ea90bc1930759485634284e6a24719b4332858c8f3b29b431744ad8f3a12b48919213899a4832891c4690ab9422601990888d7b160433c4521a2460e9a20bc6bd0b1a105c290520f8aae290224bc1550d82125c907521182aa483e362835c82d30cb40b4520d8b520f1263cc3bb0b4631e2670c4b319c12ffe0028bfe895b0ffc256879d238210045ee510fa382) (ReplayFast.packedGroup 6 0x161c2ba83b7077a127427f867111da154c4744029a1be152c40684fd1081000628280a724ee039c15b814309fa070428280e7056e029c0a184fd07720ef427481930ac6048c3c692770a4a02a407581a508d20e3c1d783b70776102401480010f521e548a0850111da21c447490ed07020ed20a1c3b912761c241dd83bd09d2067c23381990e06148c3c6838f0cfa49dc292882f1052208441687170bfa050c1ae8816814f0ee4282893b0e120eec1de84e9033e119c0cc87030a461e341c78193024649dc0f380e70a4a1ac42b1919b08d2162c283882910421fe40d380a68a0f14141dc83bd09d2064c2c5856308d2466c07386b10f1a0e3c091927703ce14940d280a9014e03aa0e0c54b0a022362075c3b9077a13a40cc83bb12761c0c29192770a02238a053c3b70776102401480a681530ee449d870907760ef4274819f08ce49dc28088d0814f05042aa83af00021ea43d687950ef21c9c8a080a50ff6202c3fe8742800305040e087b70a0e1be407581d917ea1e8c05380a900011ac693b858b0c3e1404406854d1045187e46c854d108d162e93b86d68a0b162c2a688430a4a41cc0b285050a962382282c5870aea160c2be838110fe20940819175143e187a096c38122ba287c8ba40e781ce04b428288430a9a162e46a85870aea160c2be84fd1049154e2f18fe28a0b04b4282851b89ee13c4411450989e2235a230c3b907760ef423045058a9a13dc40644619fe2138c7f3412d825a13d409680e70b0e15d42c1857d08c223842a588d509fe2092230c3b707720eec36388c308c220148cd88dd191a178c2de8fe1118e254a230c4611186022c1db83b9089737241f08dc6825b039c1dd844b11be04b446a854b0a7e230c47088db08c21414467840921da372c46e808b23362012282d27b233a117c43388050de62372230c38710fd04b60ab8587003a004c2ba85830afa002c24e850508c20ed40b28867208e0d141a088250232213c0fb887f11160b2c0964505893a00741db800b1002204c08f8e3288c30de443f444b88961184282837d02c914160ab8587003a002c8238505023e142416583412395142628482f10a351186225815701ce152c1be8165208e11841c3850488c3161c00e800b11da0d044198887022e0b2c2c5444b803a004c00c800b0aa61ac43b2842d10361184268887d08960ee41de88149037055c3b2881324e6154a40ace3509c638e2409c01d00160ef424e88010942047c71c4801876e0ef425284b91f3d1da67e684e31f8511861db83bd09b6055c2304765876e0ee41de8f9f09c63e62358c3b9077a37242718dce8aa70ee41dd83bd1f52138c7d940e787720eec1de81e7127613a493b867d0e061c2409181990326067c291846701ce1e3417f87690eca1dbc2a9882f11c623444008847034a05045f98871076a461c35888ec900349dc417854d09fa23622a9c93b07720ef42748193077606643818523003a002c35888011026154c08e817690271534280880c900324ec1dc83bd09d2064c33e81e724ee039c091878d05fe1d943b7876903320eec3818523033e1c2440083b90776119c00e80130032002c40e88c5117606940a0874317e62182358c54b0d61200649d83b9077a13a40c9856308d219f40f3927701ce048c3c682ff0eca1dbc3b487970eda067c1dd870908ce066438185230a4a204c414883310022082409c3b90776119c1de8523034a1d0c4098815230e41cc0b2481591a63574473481390ea218c4358801881240d23c6c3b9077a49dc0f388150a022232073c31701cd1d0e1da837d07491ac693b86b10daf13f427d882e8d6349dc46c85011045187e1dd83bd214e058c44c86c111b5058e0d4814102c517c635787150dad04b6081812c8b17212c47081030a11146e1dc83bd1d06138c740450987720ef471284e31c45141627b881286231a1c18844ab82920d62242c03109560742073c3ad01cd11ae57e895c88c3007400581168897040c40e43e58d0e316a14ac7030dd107fe15490fc83fb07f40ff416582ca22e42c5816511720a5400c800b21be025a14ac80102ca22e41f282950a9e112a14ac3b5052a21b41db83bb08c10f960b288b90a1222bc1da829510da0eec1de83e51b5214146d644618d26228a1f2c3e5076a0a544368dae87cb059445c8509115e0ed414a886d1166217440080a30a4a153c2a588a3107a22ac23d81a702820314396874107c9112e451808b10790a5600e80130032002c40f829502ca22e422f9281114d0a5693a83b5076e0eec14a869282cb059441e844b0a9a146a225c165218e20f20b2c6c708c232340b2919b100105961de83bb0d8e1184646845f114e11ac3608893076a217405585df114614dc0d3808b08de059439f87430f221cbc3c6845508960302230c8a3076a21741dc83bb077a12141ba88930d8211ac453845f11661bcc230880088d722bc4518537076a21742268409206a1ea43ca846b1ab91216451815700320edc00583bb0be222cc2428ddb2336025a242c3b510ba117c45380ab114614dc0ab8019076e002c1dc83bb077a11a42428801012e069c04580fb1bb2102445786c10a7e224c455816507821d0c6eb872f07de030222fc3b90776181c23f845e8be30ed442e83b907761bcc40085f1114e118624084608be30ed442e85e30bfe))) (q (q (ReplayFast.packedGroup 6 0x7e000801e8b0700042c645438a86445a2bed2371cd115ee0e78c3b041a309a2b0c19d0e1d070e2b981c286830ad41a043a386fe0e8a009c5ff002511ae1cd846a8a8b1ae42a24553835e3942293c59d1585148e0d791da895711fc2b043af8d023d721c8c4ad18d90d862568ca6862312b45ea42fd895a333a149c4ad19950a462568c3284f712b4668423d895a33220e3c5b31921070e2bd8808831f0e6c4b94169835a05a209ec3631761006e2da89ec802f00c40e3827b002e08f476e8031002e006c09e8293216e0a4200dc27b038e00c400b823d038639742bb85850be6063a00bc01704f647cc1b04017827a006c00b846921f5005e01881c9038e006c83a82fd113a41a4448829f112a09ec09e8577002e161400490fb0a9e120420e88972032152462083af11350c3e2f38d2085fb006c3c2813c85f702cc2314291803604f401880170b0a43ec23f88a108d210744528549115a187429390491151095e6ca82571afd09ee09e90b704f607240e3801b20ea0a441bb887685230d9413dc1c9038e006c83a889106d621e20aac68523ad04f60e481c7003641d4291900f06c1006e018813d047a006c0e3922902aa3bba09ec13d20e600c40e181c711220a4c9148b4282ab071c0e1801b006208f472e82670bbe2d0a09ec1550279063e7778267168505560e481c706b20524807413d86c2006e00d90730392071c1bf8389052212ac41d401ba0e607240e388b700360d941be889f0956212200dc03120e622dc14981c70036214c09e81df111e154c8a4889e827b00c483988b705260c3a00dc0310b1207240e18577038e221400d889f047a3b8c72e82b905c2223c77883110ce5006e0189073116e0a4c0e38edd05f60c5c83988b700620a4c0e481c706b2052442481a907421ddc0aa88e50aaa154c447813d20e622dc42481a9110a00c41c8801b038a00244188117024a040c0c7827b1c110bee0189073116e0a4c0e481c705f608f444f815506b2154c0a488e5027a223c42485550352221418c82fd0eee0e8217dd073116e07240e281c71d823b8c77282fb111e0c44475833b10610bf60188391039207140e383191eca3b3c77282fd04f6063a188c1c9038a0d0c1884575895a32522a9c1c9038a071c1ad83590e064752297c79708a9148e291836b070620e2291c87706e220da28dc71523c90ede0d6833707710d060d7871b076d0a4645b8373112100660d78018806300c436881c52232071c4db8287032a4632018c0310386071c1b083411686146c12782908a37070c0e384f99de63a6a1b0c1c3038e0d841e6840b9b06094c72e43cd849e09946cb43618386071c33f43418aee16141a085f2806300c442d837710a90d061a0883524521e148f9434182ae403a15ec525218d06fe35c86ea80630af442b81bf006221640e481c3038e215415c8e7f1dc6093c782430f838a3b1a15ec80f0392071475f8865057a0d0427c886e857b07240e29217061d0aee38985e50da906fe018885910aa0db485b8834806307240e384ab106a21540188103101d00c60e481c7095641d41ac819103360d6c1d681bf10e60d840e281990e060c5442b883510aa0e1c0aa88690a5e00c20dfc393001240ba018c8550fee16240e481c30aee005c0e280091c7638fc7108dff1c12144433983cd057a0aec42f8e37068a38cc205840d109a00c42d081be86c320d442a83870392006c0e18009101e045c0818e271bfd05560aa8360894b146c25084a51c55146e71684b91f01142638c80c68a0f1a1c1a343a38e2a0a8c1d145058dba1bc436d4327805e167419344f186ba0d642ed8c0a897f18ac31e417b832a066c2a7817a893f0dec5244461a2363c9a1bac37516190d860e481c70d8a0d8222fcda91e6211147a543bda4c2496c93589188777311c1d043b98e362ada157ced1055d0ede61591da876b35041f18d42875f17fc7f78624871f395c2cc42b38ef6444c3ec421f9efa37020b2cf5b0f3e3d1a08cc1410a5a0df425f40eb862e411a073c0950c5902a61c1821e814f0cc419e8146805302c4925401d85663e32005c1dd213500061dc83bd001613a40c980010abd00662fe9240801700048638001003a0edc00583bd116a006442185830afa15d42c38825000200741db800b077a235408c810519fa390c24f8e408033000400c8ddd0a3500668638001800200a48cd8019014e02a200cc0190016153404b40a9871e03ac28240a7871e141427880292336117c00080870032002c04b815702e6153489f90f90756029c054880308d2059420480a507a206bc073845107f6244a014c38f005214121c7c38f02ae1ac21c7cad10001079e7c484b709423e4a000c0010aea002c80b41c18e2a031a0a1c3ff1f8d048e1e8845480271c6c14f86268003004c00040eb89e22302073c3b707720eec1de8768815323342a6883e814f21142a6850880270ee41dd802908be466c28d854d0a7e004c27b880d105220843fc83d10812022c6f140298a3615342a5853f191a004c27b882d101a20cc41485e308c21024410927b233a204437987f8802700740098019001613dc40e40018a0a000400e80130032002c40e92770a02232a000c0a70a0a49dc2c38575076e0ef40008029191a02a4406882d106615342f188230ce23f8a054d2770152140430f40a9991a) (ReplayFast.packedGroup 6 0x8542f082790c120f342e98399002e1b2c36385ed0fba1ffc6ea881503da054c2c486490c861bac6db8dcf004212146e34021a3820e3401081d11af5205613c85ed0bc2182413282630732005c0388cef07e2372431985bb104e45140a947ff8bda12fc36f88468d97098c1328dd104c609941e685d310b61b262d285f684f30f342e985e10d9602c43c987ff180a1b2c131827901a627aa0e8c4af03a109e63ff83cd24a2178436580b104c61b242fa88150c32038411c90970362202c0f08278902b01ec9288399002e034430f8585220603d484b46c9980a2054364485387fa371a3c9c79305191b2e1e682630bc21ffc60286cb2232121c42b86c88b1b19cc2c646cb8ffe0f3492885e122761b2c0f485f5013617248b3880b05951ffe1e685d304ca098c3ff826304ca219a3ffc8091b8d0f3612782630bc224d41e687ff136e47b47748ce3180a0f8c77347ff8bc2214c131824f079a301477385e1126a121c3ff83f519c5218e8e185f290a7470c3c990e090930c1420a42aba13e0aac14b8ac48f7b00fc88345e18bc2212484287bd10a609441358e67181615c481b8ed890a7178442490851d36095472e8c0b0ae21ef42a388648f7b1784424908510a609441358e67181615e43de80851d76215c06982fb1d6642841f48eac90a7178442490851d36095472e8c0b0af21ef40428e9910a6034c17d8e97214221761f48e9290a7178442490851d36095442b8e5c909f09441358e669093213c2f0885d22d630144368849109e178442e916b180a151c436484f90ba45ac42780d30ffe1784602886d10a609441fa8e6490a721748b5884f01a61ffc2f08c0510a621b242ec5e110ba17844318269081645a400290270fc9218e2f0840b22d20014431440b881609441348d7c909f1784427886f22d6301443688710a8e2126128884890e340f476a486f8bc22174437887104a209a46be8ce722d20ff400290271b0921c62f08d831a1a094c1fe8e5d1d2227cc8b4486f8bc221c4128826910de35f2438c5e11b06094c72e886fa07a45a2427c5e1109e45ac60287ff10da0fd474c82511cc921b674882511cbd213e2f0884f10b9218674b84031a19217674c82691b19213e2f0884f04d20ffc6c5484f8bc221361ff8e968bc3099c1278263109e217442680d30bc23bbc7de8d4f181615c443045e1849e098c42e916b1dda3014773884f109a034c2f0484d90ba213c133824f04c621347778fbd181601ec2b8903710d73e941fe8ed51a9d2136127826322d630147768ee707c60ff47748d25009e213242ec26304ca099c6e9885d079921a66e3886787f23742427c84f20d2213c89d8866909f219c133826310d2213c042916b0f7a302c7dd8fbd05f615e420183e91a9e42847d7484f90ce099c1278263109e3bba434c867049e098c493863122d6213a433c26304ca37441ff8dcc8f1b37341fa878d1b8d219681b8e9090c7409c1fc8e9090c30ff442fd0371f4921768b480051ba2409c42dc3f91b8d21661fd8e9090af00cc883485585de3a72429c3f51d31213e3ff8c0507e63b9a426cae70799212e75c862e90930fec68348478b72160a422c6a90d56168c33948398b4617da078c0f1003d15f641c857c9087210c42288f5021623ba422c10502122412421c8fb1262040c486484187da369a41fc2eb05de39ea41ec2a9055a2c2241dc0f50265032649989b5019120e617b8f0a906f22c441b47558b3e00b43aa48379b023c6a28ccb05134a0c8457844158c920b2a1a8c351082a379c12c8efa882b096c1398d9a822314642b0402781d2056c01384150e6a044241ac2f105e6387a1a8cd8706a23ab2419c1511063053400f44c7898e4832417c32106762cda057c0af22ed109e6d28f33084e3cc2416cf3d21560fda3c6c631180a169488742d985b21e346ff482984820544895828a903b169400042138396207410982151ae52096272850d0a1e1c3c3ce907c904700d4817482183520cb40c1481f814a17f400e481d9cf63d8410d8d36843b0c5c62f821d20d5206e0b5902e902f1e741ec481580662f92409c003217d105680f879b0829204601a8116901f16f42e08a04901b48bc5a889bf066a2bfa405c5810ae617ca404c5a50be520160018c0c90070e5435d85b290030f1c1e28003207d09f60528601053a09f23fec613073248d22e5c5411b7d15ee2e5857a8ff71c5429b808b02d107d60fa8c9c8ff3495403847f78b5a44e23f9c4471e711f6670f8e0b05c237e23d6c7770f2e048a3d4c1d30c5d03960ce819701c91e7602b8c828f2b0aac6904085810a1774124430f8bfa0aac187478d9d3a0b8c73f40bb8176007a3c2c0931a3d059e31f914b212d01e603c81668d8337a436047698e26178c8ad47658e121a923a1c53f0abe064c8b145b38b66474a000c00124d11c9e0008a608e2f00044af46f3800249c236ec00122991b6e00091228daf000484444178002105a368c00118051b16000879c8d6300048594681800244da33dc001224119ce00091e08ce300048fd462580022d9a30fc00114ad051600081448c170004305461d800246422fcc001210d07ce00081f28b6b000459841538002054a2d0c00114d9166600087f28b1b0004833458b800241620c0c001030116260008fca825300040944587800217e22c2c0010cf5)) (q (ReplayFast.packedGroup 6 0x8dc02c8221126a47b47264221808a169c80b803709061824823823703d207b40028399002e174c5fb85830d7e1c3c339831c80b3098c01085a7202e00dc11b81ed04d20264022904700b2099c1108483073a241c1c1892c84c709a413580990042011411682630553378488a8df484c7008411383990b4e405c00382630c1226dc81985d31ca6066c2fb82a91ad1098e01085a7202e000c116822704d2094404c838d2232324c726828504c50e3601085a7044e15a41444099804241dc62180730132118c1c6862d208e249a1c6c02120ee15c404c8c0b188601142f0840b071a09541fa80d31dd51786128826b1e023bdc1fa83fd1dd6034c6934463804241dc2b880991816310c022822d04aa09441358fc88133008483b8073007a326404c802120ee01cc0229257045227ac010803d002e41dc0398c9924ae07ac00f822904d6008483b857100e6438460c814d016232641cc8c43007a011400b8d61227a161c0d080d503624354231454f8712272a0e8c13903a1151e7d7826d1b91113e7d2826d1b8d0aae01080451d4a021403b82aa879b113c34e869b1f7d094e6e382531dcd09561e6838d22fa0ff412a45178a2e3e8c1f68f988a2f0f841fc8fac87bf48ac1ef8fb907c63eaa27cc587192d13c600b861f06bd100e2fb86b50b050fae8be826d10a637421f4c3eb1a9a0fa46a443eb88063eb41f58fb8880713c41f4c3e90806351a278c3f11f55118e2318485a3da314a241cd1d1b85095612a8eec889f3de434b8f748843442c80b440b9dda09547de43cd9a9e0954692438d9dce09547d242ad9a9e09b467742a99092425a110c2a90441091603d84f104890a8e692825319dd0a0e3b2862c84cf005c01085a704ce202c0004267833606543a6817684430ab4394883c82e705cc13582691b89074609b8d0082f7395469e41739b7209b47bb4077982e09b446440598b4e218a010c021044201dc1c6807b02e605ec13580591daa343202cc021044201dc1c6805902f609ac3de885882f708840b98077071a01ec01090790042088403b838d00b21ef44fc405982e6088401085e10162034c02c828d00e640dc0bd826b10b234320bdc22102e617840588059051a01cc81b80d300ee008476c4059844205cc2f080b100ee0e3403d8021073205ec0698d0d01aa005c74c854707e23a44749803f00b105ee11081730bc202c403b838d00f600841cc801704d6034c68b80d51d763b641f8803f1d5a016604e863300b21a020b9c22100ee0e3403d8173006602642f082a3223205cc0bd802101620a3485581d110ba3a620e8c02100ee0a8c2f080b1051a01cc854861104420e3403d8e9502e6074430d91190e0a099c855817b04d60a0c756844f1d5d0a8e1108173009a2b9c110817301a205cc0268077071a17841408221006605ec03d80210732005c1e6826b1d320fd41f48e9105463a4a1e6c04d00660e6475d83f507d23a9c75682a39f8247b42c58caf204905ee03b80211d2e09ac759417380ee00840b9826b10c23a620b9cd171d66100c75d4077844200842f08c0500ee44645c882a31faa05cc2108099013640cc001803b02f63a345e083d8854742a41514077844217841e6840b0066034c76a910700ee3264860893e8817088420583cd180a0084746847f23d9102e11083cd0bc224fc64c840b084317d42438099013606d42a78935017a00ec93c917124a1102e11083cd180a0084746848123d90f362f087dd02e608842f0893f1932364c64c80330d620e6406890e124a2440c0a680f5212e17d20b9c221180a0084566416f82e605bc0d042678bba108413385170bba423c133893906b90e36010884f09f10a8e05891c30f2507ce0588399012605248b3917103e640042c3883a85072a64151906916b1099e03d85dd211e1b042104263927e0a32127c04f23da3a82110c22104d200846c6824f080a339a127c021044209a46c69085221a1f92110c5e1049e446401090850816174c1cc8e9904c6099c686854707e23a4474982210d920a3472986bb0b661fb2133c021210a4434748802107f23a62131c021109a3a62127c021210a3a641318e9307e20f8c1278d0c84c7008474c840b0bc20a0c14090850ba60e6400b85bb0c66098c2a38e910b4a1b2440e82658b124512131c021210a0fe4127d10d1d210746382801700660344033861f0c4a0d72010c26704c600841328dd30bc23ef40e8824f01620a34039838d10bd093e131802104ce3ef41278eef04ca374c03d83cd0f7a21aa1e6cfbd07fe3eea0e8c2630042099c7de824f1dde09946e9807b0bc20e64140828303a20f3406984051a9d0f361c68fa5007e005c7dd83e908063ebc6a780590b76312c8f680d10b1632bc231438d87ea0ff47dd80d31a9d07461338263049e00847778fbd04ca374c3de8fa507c60ff47d78d4f00b22b9a010c021180a074213cc5a30ffe17da0e8c3cd04c6008403d81d11daa27aa10acf7905ee38a2010c26304ca00842f082792066066c88c83cd0ba6479c3048dd11ea608542028cee842b005c10a85ed02a6470440190d11b8d085636485f71b8e430c86841d184f21f742f0402184f20f342e9826504c617846e8802103a2120c6e482150bda0fc41f18cef2382371a10ac6c907c6371a0e8c2790042098c132878d1ba1008613182651ba2) (ReplayFast.packedGroup 6 0x289c51a896f14a215fc507432788663692106c20d1e6e3d8470d83271e1108361068ec31d9238141938ecc853321ac25c886684470a64111412b89da139c095849889833cb470784c11e3d13be0e99256864b13bc3798b2d064a270a447ca5d14f62a3c4bf857f14dd16d60d885b4863f0c7c84e4219843212dc2598f34901f203c52a85c3140522368188f190d2e3c72445c5f90519113e2d1844e8b7f2dfc54585bf16f919762b7865c804f3c546d08f131e2e009c70648878b02490a442c4df09b614fc24d487f9c3639dc16f8f0890fb3cec7a6842d1b6921c6350926d0db520767898da1085a3c3a187c46d061d000600b80008e4f005c393457f835a21c2154c3771039099e2f5826685030a0415444f98afe13e20b3c4c502cd1da62958768864f13041934119801e046230dc71b0c3521ee0078ee0838716040e14829801e30a22ccc0170b3102d605a882890f311d486c48778bda17ac00b85828b7307742dc48758e263ffa439c5d1194521c62ff92488eb70ad43ad42b3853a0aca437c49d24c9186e2e0919e884f186c2138f45085a36aa436c2f105e638c2435ce6f1e7209cc6d24867801e37e470e82731aed118e2588462813302647224463896e118a432d19b00e11d3e79d8e6f05ee384218fc74f063d218e325914b135d218619a8b6090bf0cbc19689e490bb011411c468b87de3dea21ec4350d1610f46dd44ef89de260a18fc9bf063e26c2379c337063e26ca0a6c14d05551a2e21a8f8286eb0dd457a413d827a2d12301c6f30c5a180c345426584ca33d42158cfa84cb11142168d6682a717b4132815290b748e477f474786761d1a42cc0d7019e0682360c1dd039e0714360426b84d61c3a2bec0ff0af9215e85b834a90a719cc8eb484f8ce6112c36f870e8107020c20d467b812619ea426d10d0aca3f4a424cfbb1b9a11147ce4847886e10fc6e3483d9a9a0fb46a345b9839e16e241dc6db241907d60fa8ebe89530ff468440278952009a417c67f142a0dfc510437186e22852413c36506fa28b240ec36506fa284a40ac35f029a10541ad4803872e04a400f81a101f20c52283c5070d451fbe2028d2e89df29fc1908a7087ef077c84d421d843a46121f3c00f07ed050e7e28e4907ce050a19ec3f307f2333219cc4ef23d6160a199c0a706720cac19989c88673051c19e8339133910d621a8f8f08723702032c3950341009601280648fdb40a407b84da8fcb096c1398d9c8fbb176c123478d801e2d0a15fc78d119109866c682611cc9092615f82488f27003c5f38c7704e630923c6c43320091d967bb8db9088a3dba394d2391d7d1c5e4bc897d065e262a34ecf290d3a34aa375cf291a56083c763425f9db63c6c12f8f0c8dbb1fbc007905721151b2e6948f1107e23c62360c1f10d1d1afe007900a8d6b430c5e546b19c1e0bdc796469d87fa3c7a34dcc05105919fe1bb8383070a28ea12bc00f0cfe095c137825d1cb5095e00782568c4b1d8c312467f801e19fa347c5eb0bda162403b468d801e1f7c7368da304e63caa099c68502651a2e38b81d28d03003c3178607105918960078c5522da2f9a30dc4270872108c6d44611808a17622f0c61d208117660078ffc8b1b0ffc79b4547808a3ff2191c3ed1e7d05ce8dd8173064626fa25fcf0f07f23c620b9c1732361094e09b813919fd088612982208907017c48f424b8102092a231c0991c95113e93685f280f300ec03c444b8ce61a8a205c0910d010fd62d184bf0cf10fae2d191c4873b190c81042ad855a10521c6cddf24ca278a15fc57120310ab61868305046d0aa65de819505510aae06a80cd03410aa6329857923e101de03b870e83ef01440fb42a380f60afa14bc05f12390a0e0f0904284db16e40fb426ba28a1a342c142698b02092a133c60904ee00c41cc85ed0b19095647d850112ad094e6f5813719c9094632180f7204108866f58cec82e720bc1948b2a813312e425d84b51fbd02162d983d880ef1a3c345858280e71764387406b807e460a02cc6a10e1d008620283ed19e5003e01080591b3e003c03b802100b23f64042825504ce302c2b8905c801f005c010805900e6003c035407380420164927806b80d6008402c8fd913d501ae0108059002e02640b9800f806e406c03986dd051a003c0354173813244641358077004201647ec82531ac241742b780730fda0a3204cc02100b2493c042c077004201647ec907b04a501de01081d700b3016404c82211d4a0214010804504da00dc116901702e615c42d58073049209441348077052e0a0c4064297804209b401b8059013208b41108ea5202e15c4124825102e616ac03982ab04d309ac134839d1bee18b41748941052e2aea136c22101320084022826704a709ac13482a884a308fc81e422180b2026401080450b4e405c002803722d2088412983fb0545088604c80590042169c80b800522d200dc022825104d233a41fd8d9880b3016404c8021008a088422782ad006e08a480b91190ade42842a383e3089609b47de42ad8442026402c8021008a099e1f582ac8443088401042638ad224d2110c5a7202e00dc02c804513d50166134826b013201646fa8263004201141108237223200dc80b856f2142254a110c09900b209ac1348021008a3784114911480b300842d39017006e098c13482510132))))) (q (q (q (ReplayFast.packedGroup 6 0x203e23b8622900f1c0c384826a8d67022c0614639a19e188a24ac4950d6618e21afc35f05921acc8f4435f86be20540cd86b30af901ce35080728fe71c0c384870b04d50cf619e8bee80cb01941654437886e10947cd47d5904e2cfc51942d78faa0bbc16b8e208fab38fc16a8f6a8cbf17a432f45898b121ba2345c7d518c5153e2a7868b12d5153e1be854e8ec327944e1832f1345078e1ea83d70af2078a1eec3dd0d511d5e7878da108863c5a39bc4fd09f6275a287c6830a1d1c5e22d81a08d170dfc4ba45658aca27ec04489168cdf3e747d8842b1f7509766d08edb04ba3c32117c22f06650ca611b8332831f063c511896b065228e2336c63d0dbe16cc43b465b8cb619b422184451f2919b66e284411b81127e089816b0f3a007a1b7ca6714ee0dbc5444373893e272c1b989b88ccf273422a89928cc3199c33785828cb73e1c7c184471b750a7614e88f08c73190c24a43b5876a1a2c69f429d92fa0a744bb458f950e0a74531443d8f822232110c08b04410cce199858f0bb23f6435586a90d06301400b843d1075170e2d284188b1f0ccc35585d923463f64007858e8b7f16a420c911684a7094c57945b78b6e023c046890c8b6f28fc04489488667003c82383330b6b3c642028d288b1f3aa42028490885310a47a5457f8112368a2b3d1ed0acd15f656382ca8ad710146a845679dfe0f5464b85b706251596047808d1205143e34283da893f0dfc1b289bc892334d4231cd0904e633aa21ec5d304ad106e20d89d4887319842b3865a886b003c8f1441d835a222220dc5e513b1106626683c4876b0fec1da43eb801e179431143878162194a1a6c0f906bd085610a8e88864b2b1c16643159ed2435a16cc43d086a3dfa14cc35b06ba0904418421f88723e9204cc4630131005600a880283fb1c648b28ac082172d245c0837b161d0426085810912d9029e0fe8aff142e0e0458b4015802a029c0d0420d9d0e0b620fec1fd16a60e1c51941fd86f2127a0ecce8503b23ad203bc6df00ed004600891d100e105b6106888d028d054644d8df8822340a408e40f79efa087c44a84291b7900460078e9f0021029e18a81510ec101ce93688a280df01cc20c401180e2004411f80a7006a403408e806f009e004407b86ab09a6402a07bc011014e4034408849100e2035c01a806f10ca0ccc6318da11e321d240b68f1708be110c2238f0f221a3c6a008c49100e2035c1d580a7201a20442488071019e035c01a806f009645c408e8011069e0d1c3438d110b6a2f8c5f089af02da15cc8e084d4814f03dc05381110f0e1aaa088c49100e2035c19280f7238216a445080a681ef04440fe91ab069a03dc03883eb047e0a621f5c111092201c406b83248223124403880f7014e1a1c08884810e6e402a088c39701ae033c64e81312076013c83e811110b10d360fe80f700e2124406b88650e2e1b942af41118222450a0fec0a70d460814805412d828204b207bc1fd01ee46ac346432587560d1a0fed00d014e124403880d709be136c35591b703fa43742c78573009e012c3a48ec50a1d07f634680f7814e01c407b866d0cd61d5c2ef849108d221944518c211956173c8e18897113e08fc0fe91f9111e15fc40e863905d6299207bd00d014e21948c78324814f029c5928071014e03dc8d5868d2352432a07bcd9f10ca124407b83eb0eb2029c03885bf041a106c1a640f78eb2029c248886500e212043ab85bf0aca21342bf863910fa0bdc10840a7814e1e1c432849100e2029c8d580f701ae0fac24090af138e1074193845f10fe15ac861900a87d70844913886b1e6d03de1f5817f08c241a41a78333101e3c6207aca310c82019607c80f500ca0b22053c0a7221a3f6443280f7041a0b8e839834e81ef084475440a781ee029a106c83f1cd6383417b8f1c814f0d3426d888d208a051c2be82e3006e029c5f2820d131508460a385c30421117e6a28a8f0b7a2a4207bc397092201c406b80cf09be136c07b845f08361fcc01b90dd00de15cc0278749193a143e287849a88370c9c379841a88bf1d5c439845f0fe7489c3a7c80707f21d3a053c0a7063629d2171ce0d1e3a0b8c781445f8c7221f42bf889d1fa50c9626f854b110e221218fc31f1b4a1fcc79a431f863e11042218db2863f3d6c2228dae85330c7c7f4829906490c7e18f8836864f0c9c22f48a5896212e470c42df9cd6383416f8f02914719ac56746798cf21756359863c80e7175403945bf961e16fc40345b5872e16d2283c507069d228634386a2907f20fc6fc82ed1c3d226e17a8e7a900f226c73b45b597da16d418a47178d7a2b3a199c3330e2e1d1c4038a8684db47e41364491914212447ec868c91434434248c4910b1916d601a85b517f91636450858d1e6522861f983f91ea11ac63588e6c8bb70e241be8b0c81e703cc40844918922050a198c5db0bae0162195c32b0662270a44fd1b700b1227617b897a9137386c17b8f6087d71b941f547d9872e1a1c936457d8afa1f62314c44f0d450ce63148338913313a426190ca912f15e48e19100912b3df46dd489391263e141f08f8a91270fb41fc8f7a91231be4893486b9b6211147af441b993a037c4ef841b0a7e137a379c457236a428203bc39700ed15fe6bf8e6f085a39ca276d21109b90c9e19391471b650c9e21583268933) (q (ReplayFast.packedGroup 6 0x1fd404d409f9afe33ac10d8db080f3069c0458160808704d470d401b869a037400d804300f20d341a1919b18860a0c0d8816b013e197443e407980f207bc1f3407983de037400d804300f207bc3fb81b10686193c329856f206d01e60f7801b05060372021c0790036466c021865d0e9a02ec0db833f092502ee00d80430e9a466c2fa8079069603540d88561233643cc4c8823302fa312418486e30175035600d8bff00861d341a5856122d201e412b40438086006c8d685d8808741cc0578079002e006c02187f706ea0fa2021c34b00f2010c00d40af8a961bba021c0db002e0dd411991ed03e2010c2d7824507d1010e4098bff1322010c44c80f105c21a2203cc0d500360a0c04881b100f2005c01d8945015e3124089911d0252405c2b7881718a504a6242823281ab005c00d803b019a035430a819d0342024409482f9a0e60d2a140c3ef080a3f92122c0170b1108365bf8501139d07860dc80b30902038204ec46513bd006e1a680dd069a006c87d809c81c7319c80c409d803606c41a686110466193c0718653191615bc04e40e3869a006c0d880e10c9e1864308919b0bea024c122409da06e314a00dc34d0c321844119809d0686462c0f081b920ca038400d8c8b05020d6204ec09d069a1844119861920d2400c1a59097041a0dc4071409d8c220d341f3919b0bea00fc04e807b0f19038e17c81fb001e3c146958e0f1e5a038c73647ef9a2a04d470047e1a44a343a249c7e109250d362ec81ef0c22466c2d28809101615a42e787ef22c20d323f7c61103de466c40485f52386301444a467b86020192249c87304650206181808088373afc098808181020682183ccb3172617945c742aba33645e48cd841a83df41a445a8611046607bc1a182ab2092024c1e385d885570aac8bf81d30dd249741a888b6855745dc8bf849283df22d406a8611046607141a5830703de0aac40c867b013a00fc2ec451f8a3e0fb43f748b7807e27aa45ac6110d191a5600787588cff3c841f68f28871f0e3c70846538c3221f230ec7050dd1176e37b869e8693194c745869485370e4c14d83488a2716cc1ed43e986a227aa132c26511690b0e68291c6848b005c3c6861d048a0b0c4cd435985120d62126c24d20710d561a8820d20ea0dc2134c5a70be50206040835504d20c921acc359041a0dc41f4438f9c360ff467f43518cfe176a041c51301050afe15f8c16822b04541b8426184c20e3c1f883508fcb0dfc1be8a588a3f34cc1f78f4085c31f9428f83ef05c1147e28f8d7285c33aac7f682e11ed91f961f68405116e34e41708d6284c341b43f28260916f101465b47e58fca41b241ec83d080a0fbc7d64015872e0052423c00f064d077e49b81df12510d961b2837f14f1087e423821e83bf077c48f421f843e374a45acd5b1aa610cc67848a79dbe39da44ac85504ad19de2d18676905f07a488c45db8bb620ba20ac37f224d04762e4811c8513229c20a41f7a18207dc1444677901619da107cceb041e3642445cc4712d502ee93680ba831f056c0c7411d807604720ccc199212d206e2dc81f8818306ac060468f93b6278c23a88fa85530e5c347425d8bd60aa2057c0af100906760ce825c8fff314444a4793a33617ca312c017111510d638a84348baf18943c9428183360a02142c5d7050903c60e480f084f3071413c41f3812207ca1b5c1a721290aa60e287fe84bb064440d4215842a404c7b3415f801e09720aec86d02be05746bc411587060aa41b58a2a82270454089801e869b0b2c1a682c890db38a47b9815b1b7121562e98acb225115f62e991290ca615f456540f985960b2407c909286e30aa41b88af4837f15040df42f594362c7c5878b03163a1c6c08c42ed811a2412142c2850ca50b7616e8e6885d307a477f4215842a0bb417488551bfd0ba617482e71c05085610a886d1d1e0bd46fe42ef85de22d2176c2eb05ca0bb471f43cd879a051c16bc2d712c10bbe1778e1f05ce3cb2177c2e905de383a45acf0d1e3a0bd470642c7958e0b1a459c3c9078a15340bf48158b9e0e54815881511630e5c182926c915f13cc4ce48ad826a33aa071c02301c522ae80e8db086930e5c1a448a99d7e277a442c9c513911fb6409915689ab001c53e44658fda2212079c0f309a902de05b8464914f0e5416348a3809e41f244fc3f91b4922761fc8c9e91372fbc1fc8c72912f48840bb4895802e2ee436b488f84560042443c04f15cd05361ca814c8b331664645487f90fe0fec7f942a1935223d4150898e90ff34b41f78f2e8b3324d42cc40b9a27a02e405e83d68b3316648f6856f2265127e8318d2c882705c424f421384263af42098d1890fb47c41194873a1e647c2435cda31e3e10b47914865926a13748114375a1e60dd468f484d963e491c5814615a08603be4cb80ed01de0aaa2f0cb0316820db451a4599926a47b42cc91c9050d15860f4823288d708cc1a74375822604542f0435786060c141ab8561034104f61ba8aeb08d604f21bac46b06ea2baa1e9c3d3193902ee30a870e816f02dc05d474ba196121a090c1210e9520fe5f783fb07f22f6a38bcc1f0e2d1fce3f984ea8c2b16e430a435783420d5c192483b94a228d44868019149520c650d8b0f0a5a2c72413d17b1565207640e85350a662a4a40eca070a6227ea31cc6391111) (ReplayFast.packedGroup 6 0x133c0cb817501de047a071c57b01c6011470040e380b610cc2be8c450b1215bc2b985ad1d7a30ec3f784bb07de3aac88e84c31d6a03a40868c7f0ebe1cd4071879b09c20762086cc451d7a44742618eb50c6a03a425d8c3b0046016c07184e12076122c3d18739021a055c16582c9215a05345dc40e3807e038c1ea805700a605bc0f08c5087632da41d84589886640dc2bec0451b1912be251888282e3034c0b89156891b0bdc2cb8635095e12343cd87d30cbd043e3a887bf0ea600b417b8635021e0b4a2bdc00f1e9107ce0d881f28757005c1d54171832e05c2170c1ad05c115de1a18010858b466c16242ad8e120ab22a8c5cd1029104e01d8412881706c420541f3838a07ca2a7d03711650a6600b82988a9306e466d44538d722d6a1f3c0a50282102403c873f0f221e9422986f90f6d06960d281a7035223da162c3e7221a0b14278c00f0b190f9e16285690b4a0f9a162c0990ad107c603d8eca82bb0b142c181f1059505660ae886d1b82056471744ef81621892273c1ad06f21cf441044d788020ffc69944998ff208da214c0d300950e6606980ba85f3413420b426781a604a601c913481e3466c40240e580664242025cae717860124025816e80a307740e78c5100a201540b7407781ca01142f691c10466152c2ae862b0d8208e480c800500ee15840f6826705f103962a5800f01ca466c86f8ffd09aa204444d84df0cda402a072c62b0c0e003c416407780ee03c48cd809b0aa2310c60280e480ef01dc3158607001e1a6a03bd19b013615442f685eb002e214c602839909be04a403b88568733466c08e4129a336026c2a888050b9217b42f5801709be498c26b86610252005c35c85490b721b5c1944283888210a208ec09b209204720efd0371ff9065e0cb855f02ea0a0a078c0f10e1a0e4c31681df0432073c0ee874d0461077e386862d01e2429465f857b2336073c1cb870b07320e4c3518c8703be163c345433d872e1c2c1c98c2c81e31f0441f87c117de0cf444e80d301e1106e573824b809a0272070c0b101c105de60c824b02ed100e0b98f0c80cb192403243e9802e20cc7a943ab9066424a10fc21f10910b4e31a82d2844b018c0d6871b0b820894170434d83ba3bfa089c14302262f0423f90ff001e0ce680590a11ff9044e0a1847f0bda1b8c2a583c50346044c2d986be8227005c08983d50d7d068e007889a8287005c0d181430bda1b942f5844a8287068c2b181950f522f0460780170b8631e490581428347068c607800f0671050e1a681428673005c36285a50b19068e0d18563032e064c00b85ed0bd61b8c8ee833924be09ac87f926f1ff9068e2b181a321f2418429285df13be477429f800f0756153c28084f70fca2d921d5c3e90a0213dc1d58b8687d30fa444287071fd627da1f4c9e909ea27c21d5c50109ee2ebc5b2917317650e7640384e686ab173c20143258b5a4702147c0d3110d067600d907a82e3204c0248003033a05c43a4428d845a006a0a8c6b1106a0542115c2b521c6148a10ac761042a217c4304215828e0cec581416b8c3a18b2079c05f122d035e2ab85551705033e3bf83c2813b08c40084099801e033c04e809906ea0fa4008822b22bd033e0679169013a186404d85a704ad033e1ba809d20e6249c81e83e8813302741ba85a70b46035c8238099124e0dc4118816b02d9026604e8375090e411c2d186ab0c32027404d83750b4a169c2b985f501e60c7404c855b0a82152c10a87fd0236129417a4099a08e168c2d285a7019e1aac18e811b013216dc0f7cdc307f236ea079c3750bea02f4309839901ae027430c85a50b4e15dc2b781e905d20a3c11a903d09aa312c5fb8811204621949338541073a465206bc09d02f9033e1b880f30b6102761ba85a70bea0a3424c80d301ae033c00883ab0456027412b85a3043215cc20d835509de0d2a04ec6190932035c06785a3051a07bc1ba85f5075608640088069205e08ac37185a50b4e15cc2b78c4b064a0d5492b81d301390d562c4857c864b035c067801100d240bc278832506aa145a24cc28d0b4641a424c45898102215224cc2190036141a146c6190b4e168c1b880d7019e004411881dd039e16220f7d1170b46190c0f78219872e46cc1a541ef83de190c1ba85a300360d3c1a386870c5107be321861906ea16942d185770ae611a42ef80d301ae033c00881ef104608ac26f800f04320a341a588a9064a0c0c30f8858851b074c1a1828d08c21262321c6190b4e168c1b880d301ae033c0f78589904616220f7c5a70b460e5c8d98763063a0d2c0f74619a1be0dd42fa4615802230441184589801e05b6355816c8ac345a412b437586ea1694007900b08fe430a249c80515cd121678f83f91e51119626a82ca86af227c6d8406586ae01921f4c5a51ff90dd62d285d886e308e41994133a3f204ca1acd213231d0d3685083e6867f1024395879110f10b86158833707510a9e2409208853f297c3bb87310f2e3964062425980220cca122c5d1247d038600880e0843700442ec420984121c3a009c29f1b1e004a0f7cbeb184e096462b41b786420cb4576417d80e20cca0b5c0351821058629f848f0e86157c38182a68253190c135849a822718ac0a940f1809e455a06ec3f907f6357a021c0431a65036e5b085011385035612c8d228177))) (q (q (ReplayFast.packedGroup 6 0x4641be8a9d061e172c2408a94828b10d46118aa321be27f2098d19b05be02d40078131132a2b840d68337002222240f0877515b61f2c30d4131a336003c098833713c605140d887750f9646740bb41b1886a308c4f390df12dd05168cd833713c60e7c0d4896f21be279c15589cf08ee41fc3e387c30ed235ac4f04131828a04c40d881ad035205dc4b787d121be1de41d189e68363003c44487750f96186c2e084e116dd05de30d89da8263466c4f1813109ee2e8a098d19b001e278c0a281b902622cec2af8359002221fa098c0b1073647b40dc801106660d1c0988ebf2076218c0d04145890206e407040b585be144c05a800f028a48347fe4145828a02c444780671d420f2c8054145879612fc0bb81b1028a346a0d8c31701b207a457b824c82ef0c5c06c8149979e34ea0a2c3170f56036205ac51305be00c405a90c881b315cc4d98319134502e61968b0e816b15ec05a84810172003c8cd86ab111a08345d48df3061e2e6a05cc0b100362c9412786be816b02d40d880b101b202e492b82870c1a05da05cc1b10162036405a857b03d207ac1638149028a410400d840b223a0b5c05c89a30ae60ed20a2c1b1028a034c246414983da193c8778b2521420f7a05ac1b10af602c48cd8149048207b40f580b503e603643c290b9003e17d4227833d04860a641f487030b060f1c1e6864f045216ba1e6c0d300361a9c1e6433d9fee28a2120c1b101620e6c92b82870e1209042be806700d2148c19e8df10d4a277a2bec01b046d15ee2be857b0b0915f61cd90090afa02d40f9858586ee0dfc59041f3836202c40f991672082113c2c2457d86fa0ddc50d457b8162495c14382c50c3915ce196832115dd15b60848a3e849b02c492b824d050d148e03380691005144e2898ad305be26540d6919b15c20c3c8ce8ada8a270b7c276c377157901be16886b900dd138e5718501132913862f3880e899f13dc56e40d9822200d401d80d885bf41a416f4429963e19545d442df96060b7c51a811b186a0e0c0e742df801e466c5af8b0321be2d245b18477070a46745aa85fd20e235ac5ae402785be009a125c24b22ad0d4e8258353027e293a016c02d085104460168110809700b4025428d805a0a321cec02d0739006e016801a895f00b42894081805a0202032c02d00c90d260168348892b00b424a42c7805a0b1a246c02d112d104e016841286bf00b41af448b805a1c5a039c02d00e5113e0168ac6881700b42054331805a0cc2037c02d00dd109601685d484db00b41364153805a054a206c02d10e10fd601683f484d700b413543db805a213a156c02d05590216016808480b300b402c425d805a09721eac02d104909e60168278876700b43ce43a5805a16ca1cbc02d24d90e560168d88872700b431e4373805a27020a7c02d029d0cf6016858a85a700b481742d1805a1c3a0d0c02d034109460168250859f06ac88f40f981f241d2164c02d089d078e8ce81e2853f06bc15a85fd014a0a7c291429b801e39dc1388f5e850b11a4597425b86760e92126d19b0c2615b41184219835226fa107c99f063226c20dbc1b72459082604c85f6840f11f423889468213055c10389cf0212267a103c103020a2c3a101c4fd16910806016867883c70d0c42d41d9822617d20eac45703c5011e0238e1a807b07ec008800f040e07ec01e81d520f636c20eac03d03f6081c0ec81d71ebd00f601e81fb040e3f641fe9080807b075401e8d3483ab081c0fd81d6807b34cc10381d5007a083c0ecc2750dd507560fd81d5040d073e0078e0e837b0b9416882e71bf501d603a90f0834b0224501405380a61b520cecaf7005a032c0ce41a3805a0a1410441978ea21efc1694075876601d438f4175834a2e94445416f83ba08ca016c00f005a06f40b78c62805b06f4631802d02ea2f140d18395072e1c2c1c98c65032e134c6038c4d026a475c1b94197805a2fec0d1402d984a00b463d81a30b5231cc2028bc5221a40dc63b827317cd00b66398c25032e301c17b859f005a073c10185950ea2043c3df8c6f18ba0b3c6304197832e175a0dec317067905d6116829a82df0e4c10c414d87da3d0a08fcd6f080a3fe2086c06100c623e2077d19b131103a6276908e812f03a41264057826a34aa029c6f10bb5011e02383f91c21011e02385a51c3a16b46fc83ed080a384c67f827304ce35da023c3ff1c2d010e1f78cf8804b177c07181cb1d5215ec215810d0af6109401280e304e23ee2012c11f004a31140078f60804b047c071814d004a2c948e084c30ade010c0ba804709c2312a021c0d319a6012a012c14d004a011c25d80e3023e03bc00785e704b609c402187bd1dd9010e8cd80431eae130c4f1404781c605d4271800f1e8100960a684bb01c60bdc016803f023e166c0de857b076640dc88e856f0986076431983db008e00340298057004a1234074840d0e421efc2f48882804b334c6b68ed702de04d41008097017e00920ecc11f223a130c0a680e309c205d40078f5682eb12ec17b859b01d218d4245879b0bd21f4c257414d823e03bc0078e1a81df00fc077411f8af610bc0078f5881c7038c2bd842f08563f6c0228eb681c7038c2bd842b021b003c79b40e38af6109407180451d61038e2bd84330afa038c0228d15187610a2071c57b086615f401f80e301df) (ReplayFast.packedGroup 6 0x2f440ea833c80fb0a6400e839101ca01f48cd801d0b520f143359019000613342ac855721061aa434284af0b7e12ac86389dd16ae2dc45cf895116321fec52640e585320e440728299003a0e4403ec6a1003a16a41e2866b099a4704263855d0b7e157c86381b90322064c275807d0a3a46540f2813d1079039600e85a9078a199480c8009099a03942bc855d24b2157c86381b90e96064420b807c81cb00742d49019001219cc35440cf88ae013c1214097880a32c203ec5550aae294c06b808b12b501065bd84fd13a500be5268b7101162542016c04109a2156c08840238ba248fc00ec01d072200bc01f9203005e00fc1e3802f0046130c0168405044600bc01184c3005a0fb434b807d019e025c60a40cf805e008c261824f05ae088c0f280e517b22f4c0678bde81cb00bc133824e812f093c01782d7044615545e88cbd19860c9406986cd019e30bc65c82f70ffe10e40ab82b10fad00b6127802f05ae088c66e8cd7019e331c0f28cc107de08a45ee402380fa00bc1118555005a101460e8cd5004604d404b82f70b8a30f2016c07d09b2093c072802d17ad0396127822309121e6c3e9802d044618d403e802f17ba2eec2c882f70b8a2efa03ec24f005e05c408e84c901ca01f45eb411da23a00ba072c40506b101f61118635005e0b5c5ee8bdf09461a5c244879b0fa647f432c8bd8805f088c126807d005e481a03ec07d005f0fec017407d803a2fc413d811d0446093c16b8cb5049a32b40678ca50d9a00bc2ac855500fa328422b84df172e114c5ce407d87e232c2017c27b049a007416b8223005e2fc465a8cad179a01f406780e51949033e21787ae80fb00bc1268290805f088c25b823d04f609340678bd9005e047460d402f85ae093466c824f005e0904662807d0de60b1a067c2d704460a1c01780cf07bd0a1e13d823d07f2047460e427b852609ec11e8287049d0a4e1fd82988523481c11140cf8b3a033a143c0d3001e2f1a067c441019e481213dc24f003a2fc40698bcc849b093414c426f87f62f72126c24d049e00b400e83cb17e10906120877d235d08f61e5801d803a088c16b827b047a0a4c13782910d9a0b7c022836084df09bc2ba423d803a088c16b827b047a0c3c1b0423d850e08f426182c0850f0a1c1b08273008a0a42160cbfb04e60a42143c02b0815007611183e9058200ac22287b90812088c1f483fd058200ac2cb844507861e043d983d70892088c1f483fd058210ac367802b0b2e11141e187810f660f5c16782870dfe15540c3818d0dea142c1e68b7b0ab6153423f848114862e244a5801d151a0fe400784ad0dfe1bec2aa86f51412189c10187c723121f0c5c5908d162110ae0158597088a0f0c3c087b307ae155421584490a162dec2a58b8c88930fe466b442b8b2e0b3c1d142c185320b041f4842b008a09cc618442b85320fa40f2804504e630bc1f68c3c881f15642ab8b7916de115c90a820c85830ff411183e90532156416087890e4612242078273008a30dc2618b25187a10145df440f8866156416087890f664814139804518710ff6111849d07fa103c25b8ce1235a32b2207c3e9044612dc20791fd04ea323a207c49d096e12ec6098bfb04e63002205c4450f7110260078c7087fb12cc11143e985ae0fa465a83fd17be10242d68c3f05ae14e2204c2d707d2470465a43fd85ae101466e43e985ae0f7e1fc8cdc87af111c90243cd8ab215542ab8b7116e6123c5b743cb87f22fe21dec3ed19610ed6315860e87470fe4663439f8aaa10c49004391801e2fa21acc00f18e90cf62aa8bd317b210c429d430f87f20bf216fc5550a4e110c25e87b085af003c63a83f9080a31a48868bc6859f10b4208877d176d0b1e1f08cbc85631ed429e4299801e31a2143c00f18d50936007824c849f003c1c8424d978e0ff463a4243a3420212120c42b081d08a606980e48447003c63e42038aae2d2c2aa8b4d137e058410141f39df22c4c2f48b2681c7038c7fa41ed973235745d341eb835e473206ec0dd03d60fbc1f68d5883d715ac7e341e987660f5a0d8c223077a09dc05a40a987ea112a03cc00f132a01e40548ac9065a2af2054c0eb00f306c45648995016a24940dd807921ee02a457290df157a283c5698103222e444429283e715bd02a60d88ac900f243dc05a8925014a2654167872d0e821e2c87b8995016a249488b852515a611242048adf0a86283c0548abc80f32b6c56980b5124a06c45648479132a017c0dd91a715c201e457281e9099d01e688b85250376265405a892521be444455e8a0f15be040c35981410e5a1d0403c41e983622b2488b8525016a249423c899500be138c38985e303d2283c35987310f9e43940f541e98bc606c456491170a4a138c2a18adf0d5e07a40f5c7130fd61b4c326918e83d302d44928479132a017c398808d018506c605a8925132a06ac27683a10eee1dc439887c300be07a480a80c315b62b4c0458a0f036a437c6b591a703622b920f4c0b5124a11e456941b195be1da457041778bda17ac1ed4145880e43aa098c2b1044904661968a68816b0b7c05a8131130606b48cd8a9f0e3606e40a287710eea1f0c3e5811915460dfc0bb81b108ee2a2a0d8c5e510521be48ef86d882ef466c54f8469090220a42fe8a948233260c0d6919b153e1c6c86f8a8b13fa)) (q (ReplayFast.packedGroup 6 0x186c8ce8a3c814f291c4b68a4513f6029c09382b704060d0c50b8a25057228b40e481b90d0a43248ce90cb08d228f429285fd231e19340c7878f075e44448b781670e021f8c168418f942e063c5244203844613dc4b64127948a0634519896d024e0cb450b4127948a080c4b68127144a078c0e4412792da0634519800f083a1dcc3b38127044749645204203837225b40c68a33001e0c5c1a1841d142e28943b981250ece049c17f8a410cfa1bdc8ce90cb0a4a463c32687a114921e3c1d7911122de1c040e382d0814f27ec5228a471212029c0d1c96d09fa13dc51f81551481029e4b6805f08fa0634519800f1492068c18b841d03820d040538771014628f43e18a0d0c2613dc520868505a21ab449182ba834729244b6818d1466003c0d18a0d04062894190841d068213dc3b88a3d14821f0c309868523ea0b4432686ad014e0aea101ca5b039313dc52041a392da017c23e818d14661c6c00780a3018e067e1909231144906360dd818d149242bc51f84fd12d9048e8628122833b179420a40538e2606743ed80530d3e1fa437e8f96833b1c4c3e487e72435063e414838520de38520c6c2a513f6003c2f2818f031a1fa43e5906108d241fa0c7c385142d06362f28713031a445c292915b148614fc51f8657142d06367278e1483033ce43cf8f3081ab0b148704065801e34240328ceb058a0352078c99f0bce26a2028d19b0926008c07890bb07ca466c0c081d300a22bdc1194051921e01448638c5081e3466c04d9049100a24ac078911d01b9061e45284b51c2103c6078907d0303008c316415b992618b209ec13d07f60fe46b8413d9fc210146ad4043908236c2010c02100863792095c8770dcd04866d8840519d50126024846680fb466c03e8498823b1cdc1064111a3360442032c00f092100b607e8166802b072483480650cd216ac2d1834b20060d3c03f83050606019c034802d03720052016c02d0d1902061bc81ce80ff400c23540658372466c320811d00fe1b7c162806506be22c43c9407f8c8204748348121010201fc1c3833106960c140d14081810203d2090c78d20ee1b7208ec4ef016219ea032c1c90c1602cc0324111a1be026a072c0170b4100c613b80310bf1032e0658f2481af37e470e8271039d033e1188239009a206a00ec01d0f75032e0078880812f0274117407d809e08da016c0cb0466067411b402b8bd62112011c02b0046212a015c02b005a010635083970b46005c33185a107b500b6016802a805f0e5c41c40238056008c31580590dbe00b62d186a1072e17da011c02d002200ac194825d005a429431585a3233620142fb85cf004500b6621919b100a00ac573862b046608e413c85cf00b100ae8cd8805180a463c8bf84af15ce0372011c23904da0ca200ec35907f200b4011801d0056468c650402b804600ac1b0802f051e2f32017c02b012d00b61f083bd005700742d490370047008c1f0807c804700ac072802300fa0fe413780cf1981008e011807d005a0fe460e402d80fa1124863802d00fa0e442aa85570886056c51f8a4302c22902016c023005e01f2015c02300fa00ac016802f897212c460d402d872200ac020802f08221e243d9807d07220b3c2c9802319ae0e7c60e402b805a150429f8525004601f4017800f07f200ac25c8c0880570e4403e842d001e0394015801d0c9a1bfc37d855904822dbc5c0887508fe2df2017c3a300f900b61c8807d005e039403e84ad0dfe15642aa8187031a1bd40078b7308fe12045c4894b07f20fec82840238046039403e801d0aaa00b426884cb222e0104088847f0406003c08e89d301ae2e2481d813d06422cd208ec55721d605840908b848223008c00e802d09a201042ac8557022205845b841118046007401684d1008215642aa8b72808301f41c8842d08863312016c02300fa0e44016802f885a0e8a016c02d249a00ba016c5550081008e011802d005f431c08d4023805a008c08e80e5003a132c0178111025504f625686ff030e0fe41dc41118ab2155409e8457022104f666f84e8825701f42ab8b8501ae4654090d1170aae2d2c00784ad0dfe431c90787d507f22822017c02d005e00b4011811d01ca15642aa847f022305845b94023805a00742d185d10222132c0118017005e337c3f9402fa33603941c885590aae11fc863802e822300742e885a3022218fc84c8d550a2a005c13585a10c1d0446072801d005a048422c8110824317442d1812107ea17ba088c5d101ca00742d1847f159e005c042c6df03020b42016c0e5003a1344922802d08ae11fc042818f0dca17445674085872201f422280e5081e128465d811119a900b600e84d1248a0214072813d205a04ac90a84e90c7646e40cf802d141502160728083810646842ad83b30109063e1ef807c827b01f42ac8557172a0f045b8411d80fa0e44222844319b104461f1807c81cb0c3c03ec01d053216a48e0811d053200742df87c10b524704088839100fa0f14266849d098e04f4072903b044610145ec8bbb031e2f22111ccd7183a063c644413d853200742d483c5099a431a088c391053201f400e85a9078a1334863801d0b524704088811d8622101417e4111803a16fc2d483c5099a12748e084c70f8228dc072c55701ca2f7466b8c1d07de2ae466081d5198d039620283ed1776) (ReplayFast.packedGroup 6 0x3c80a81c10e5e27643ba90df07420de40534069828618c2017c02f0d0e063a017d1d9062e49644e889bf0d4a06dc0918609217601a40174123939a0f448cd88f908e6003c4c9866702461e6402d875d00160ca20dbc317004e1a02091d19b11f211a423f877b024627320d0c5ff035a10741dc877707da14ba0bbc8f9132609f44e6410982ee432401380450212088c0cdd047101905de0bb8045049604220bbc045001e04248e085a902d90426013800f021210f411c821d152104260078239043a06da039c1090391009e35585a92032000c8e09083001e496491885bf095e063c3654009801e169481b83c50792406402280070012068403986ab1d721aa49189213098e19942df82890d06063c63c802680e706842d283c52032002400380030792066c886800f076a05dc03985f5101619748c7854b04821d2a0bbc47f02ee2f041ec851e83430114886800f0342411c11c82170b6906862d2804507920f140cd9037221a0b8c0ed854b0341076e119800f0bea11fc8f6851e83a7152c88b834e836f094c4bf41a1801e11840bf80a68337003c065910d09ad020e22b8082832f1d1c4fb832f1359063e91681b7041d05c608481ce8287050c2ae414f840e2dd4239894c82930dec0a341178e2a14842f840e384ca101407140d3a0f62bdc14640d19a26184205bc13f22a502ce11991a323da0372024d02d0bba122a00fc01f0072003c7949019218602da00fd1c10ae202cc00f811702e2034c5738bc3207a012490c841e8167470400f845d016502de1f68f20816716a40e980950cfd007e3c3801f03a6025406583ff1e51007e08b85c70072005c8e08571016e013c0fb801f0b0e04a405982fb01a2053c82740b7802e482426a80b6822f0114886868c821f003c065410d832e1d5207ac1cf16d60bac16a8e7e8093013c02440cb81ea032c7aa87870b19032e07a81171ea21a5c00880cb1c2e043473a82f7028e167c25d81fb06861d543a8810f0f7e3d3c8de8f06822f0434065864d02d90436022858c8197032c3fb858c819716348ff80ca81eb3d442028d3080d31b7c168406782fe352c053402b80d200ac8238067063900ae06a90df0056169c91d809b1a7640f42b0402b8056411c03490df01aa03d42e987d901362c8c493880d11fe095c0468045162a428a07ac5f30057411c03490df01aa005c372802b00ee026c007880d11fe046c04682ef031d035637286ab233601a486f823f0dca03d42e683970a9606fc8ce90ff063a046c10a80d50d2212543f840f58f26026486440ed85da029a06fc11b186a0722034c6e30dca152c86f90ff00d2026444983b502260e941ca85d91126312c1cc90a109ca07bc24081e70b6d01a62a590ff1f220fcc1ff8f8480cf1b943554029a192034c0148d13049e1a32014c10d01da037c81680110052093c034806701ea211a033c011005201a403380f5a0920f1a033c00f01da037c8238011049e019c07a880d07ba402a07ac00f1b423c6c1398e6b0d6a4042076c0f50053043400880692306411c0148351002201a40dc810d01da073c12780df029240b40d040ed97fa0b4c08b80ed033602c41a441a1814e1a3402282be829303fc08680df205a411c0148351049e0044034919b0292040c0d089d9024e27520d0c2bf0556011480c85a91c7905268cd81f3001e3caa086c24f23a21b7207ac0d321f100a60088069208e06e4127913104d6097c26e81f10f1e00a412780f50d1a19a45e540f5a1be004431b806700d22c6c1c3810d0d7620cc0d0835d03b6089c07a410d849e004460c8247022a05240864029a1be093c00882950dd2187435386b70d761f7460c8029022a043212fc01100d2093c13590df04ce411c03383ab04da2f2c2d580af052a1a9c00781150982085412f426d849e1e32135c3c7203216a4057426783722afc169424fa21a0b1458a84f101a6095a126c9430a020aba121c843186a0ad41c6410d857e003c20140f3821a03cc4bf42418abe13640c884170935089e185809c804b00947fc41f7a38215bc62541f5a1be046a0ecc6e50ab9068e23d846d121502a61b2836e8047003c69440018c12005c85d81770046000405485790ba61f644db81f7044e07d2000c6090c5e42ec00b81d9000248cc1208375068a068a120c00103b242ec30486ab075a0e4c0ca8726800307640008609002e05dc85d82410d561aa41c987270d0a065482f83510a2e170c2af424183b2182431790bb0046005c1ba840d1142112c0d185d3136e089e113825683b342ec00b860902ee2f02000d0492176182405485790ae21604000819503b2157a0fac6bd0d55076685d8609002e05dc82481d88153005c0bb862f06ea02a207ecc9d20760f5407e81f50ffa1ca211ec4c31649088e8868223008a20da114c045044b00e430a4223864a034c20d420383f6449401e41c9801e38320d1c62d03ee174c36d844a82ef05dc301419f85e60b720c6c18d0471063e34c8146831b011406e41678dc20b42093c6c70c2e17d42f280a7001e0e2479540a792da140452380a7233624248ec8a3d08e625b402f80a50346292409390731465049e4b6800f0e2a031c18b819e814f291c4b68a45031a029c0938909148a28cc38d8337035a003c2a98225103e28340ee91191479049e0c68a330e3625b417087750f96)))) (q (q (ReplayFast.packedGroup 6 0x280a0aac1552092280a0aac0ef151e24740ab808b19ee265c90e8d0282932a7c27e8988825b055c559838901de24740d2814881df04b454f84fd01dd04b68348a8514d603bc824878f0a92432c5018ab315561494096414b81fa0d1a060c0c1151d04ae0e8817a82330cec5c740ed95aa13d456c40a181da47bc0504117a076327427282a91ad20f4c4d787288107037404180e2821319bc21b8fb708463e92060c2bd023203040848a070a56045c50041098232030429b852d02122aba08cc0c1103a27f429b8aa28213042408bc9650a0613dc0ae4109818214dc4c6850309ee052a060d0cd0a4a445c29281630a6614b406081091232022c23c8a7f153e260c02f81190455042629281630a6614b40608109025647740b08985002e121c08b84f500a504ae0b185250a6614b4060810923ba005c2438155022f045c85791d703221a0c04c82f8818304240608a7f02c225f427b8a80818304240958919011611e4888855d130606440ca847f00be434c54a8407205a0294060872b0f2245048608078825706a40848161025623c44c28479011644442ae8191032a11fc8698981080e40b405283d108a21e6439980c521820a72095c1090d7244440c88e0702aa19ac09591d682ab14040294109953a246c23c808b23ba246c084847f1556055477a8a8282ab261c02f85010456014c18b8321232629ca084c91b130e017c54b80a509ee0304552872f1dea1dd4541837d02120554029416382c6259427e89fc82c7058c029850112c9058e335896509ee463c4ff415d93fe0584500414b955e0584554412b8d0604aa0a4c00f225d04ce83983468263067c80340b786da02da016c4c50059049e236829e81c311bc0704123866e04c208bc66b0a8904260d6825a820b07140ae40eb82660b42070c52d07cd030e00788a6817f0cb427340b18ba61542050c089125d023e046808f1221014e839800f150e02fc558871b00a6437c50281a901420e9c3bb8745152203840588aa10a4a150455680eb02c502c6050805321be28140708aa10a660f047d090ff241a1bba050c05321be281491e8a8680a72a1c55a8149150e02fc4c581ad156a030c5588053016203ca029ca87017e02844c581ad15621c6c1d387750f961dc43e18ab50186214454885e30a621da4690862315422ab42fd85fd00a61b0c90c8a9b123e024420982a681e7224469040e1950e02fc55890df140a43a43bb87311316030c3c7891f09061aca061c0bf01c22ac205fc0bf140a437c55a898b15222a1c8cd891f035e003c2f4808d06fe10d48b98777155a1cc464d84690906030a075c105131502fe8cd8157001e026c48f8089131601c42418cea81432ad45438a051562262c050800f017e038623b8a90817f1f143ba87cb0c4602c62f18a90814328145438ab50142247c558845f08ee0e042f18d7514c602c429b871500224604043816904210286558872508bd014e2de80bf00e2014c02f90df104e13f427b83f905862a9c2a68161155a117c2f1852b1ade355c2d2854e80a726242de898a805f0a5c4c4401d9ffa200428f4019803a047401789d500a625fc2e080f313b2179400e89cf001e006405383890a6a02844df82191c8e1be40ce40a181e6276400e89cf0032029c29a838900a600bc4ea85e5037602843e387c30a0a195c4cf40a1805e27544bf85c101e627642f28713001e0fac310846908fa17fc47c80e11325006600c9073137d014e05081bb2312014c07989d9070a267a029c02f13aa275c2de80f313b200744e786510142179400780eb00a5028607989d9005e275400e89bf024e047400cc1b5229e006447c919d139a03cc4ec837f005e27542f2800f0bfa20a43ca91050f9e061418b8797190249644e84019836a03cc4ec837f005e27542f285f5003a273c389800f035e146c00c875b0ee2273437c85fb0bfe1f0c0ce86d513261494294864d097a129c05e89d3231e052c12881791fad017602e80a1018d0076084801d11f200bc4ea80f313b2003c0ab85e501124562087c09b1b65007600e9069137d007600e8109a092029a00ec12307160e6c01789d5021e12044e685fd021203cc4ec8713001e08643e28a090ede16f44eb85492196274c29286af022e0074326867d0d45043e084810e824703cc4ec837b133d0426234802f13aa11f486488f881e741cc4df802f13aa437c0538c230eea1f2c079854b02121c6c00791dd219611a447c81ff080a188c2ef86ee8213193401789d520e626fc38d800f133e0ddc86f80a721d21dcc3ba87db0f9603cc33589d7101a16f434f86fd050a4772079d073137e267c1bb90df00b7016c0534073814e046c039405b823605c2017c99f005e42dc0538383005e42dc8cd80a711f2003c04d857e805f00bc8ec89cc805f26fc01789d70e32466c47c81af001e113405280f30012042418b83690eee1dbc3cb905508e6011428481eb00b6021c85d81770cce08ec1e7826081e7466c47c8473014a26fc01789d70e32003c2ec805b101a031a017d19b11f201a423f89cd014a11a401789bf01e606dc4cf8009008a048c0c790bb00b627644c9837b0c0205bc62c40f391f203cc091899e836f466c47c806908fe2734234802f137e267c091805b0bb1063e8cd88f9035e003c86f80a706f20eec3bb873101120312091c0a5035e) (q (ReplayFast.packedGroup 6 0x24c08c8b4e812741a403f817300320054054848108d2024c19d80ab01720df41bf80a721be2e4a055c07f090241a400a885b02e5024e0078ac5168e2d4405580b5069a09fa03fc019002a02a40489069090211a48cd815f047601fc007850115b22ddc0d08b5080ff003c5a78ad716ea2e3c0d681fc8037466c00d85f480ef496406080dc80c7014c2808fb48037035486540158052024c00d80910372120400a90cb242602cc06e4025804a10c422382811acd009608f8025086610146b2401580c600a4049801b20d212041a58729002a20ac03f40638052024c00d80a9012206e4240919b0d42157c03182d100ee13143f1921480ef245421281c700ee0802031c01b233606e42af86a122de018c262850d025e0802049c0930372157c05f9069231e1f34262814a817f06e42af9069017e484c28340bf817e00a406e40bf812206e42408029016743cc0f440a9812206e40148d1a812741a41a74091801e00a428f848123da00f405f8001016603340dc90692336030c86f809301220c5427c917101523caa061c481005245dc1ec856f03bd03068418372817f02cc0148332816702cc014885d0bb102ce24080290036034c05940b98032003c8cd80b501da2e1c5a88b8f16ee06b438d87ad074d02d619d84f5169502c623789aa815b03dc32d85d1015a4604865865b05b203dc9118457112502960008238813f027c50a89670642284204fc09f12d60c644b4409f865a0c6c511406782fe006403380a70272056204cc11b02550216084905b043d02068cd85e7019101de888870080eb13f400c407380e617d43f081bb001e462403880611a6901ce82380010026437c017800f0b6e179c087405da34a004a017c02f14a201cc4aa8089001e046c1c680c0805f278c58f8073005e2d7c4aa805f21be2eac02e91750eee1dc439887c309ee1dec5d18079167606d40178b5f21be2eac1bd80730d0a158c2af8d6b090e14945d386130be20b44326917e80bb01cc02e8954805f01cc4aa8013011a003c86f87e10bea36cc03a802f001e2c7c83d81cc80eb437c0d99189085219d47b14073810201dc4f1906916be06b403a8073175602d458f91750ee61ddc39d879709ee2e8c864919d03c602142348b991672294422a812507de060a042c013016a43248ce8d6b08d207b2040cb3b13c501de0398bab00ea41a45af81b1037200bc4f181ad0e2a0ea427b8ba30ede415405a90c9233a2e6486583f701fa2ce203ac9e3163e0cb4195833516be00bc8c58ba880e741a45af90df14a22c7c08d838d0101017623c80128083022c009400180ba00040da90490226157a000c05d002e00042f685eb008201dc87f86810c560214839844b0696045c4ef4001a0e6003c039806500ba010402286c9221a409c2e782330006206c000834a80e7010403980450d9244341cb8309046501ce007806586a2121202ec5f500e6477402e85a30bea06fc86f80650b4a41cc2d3811b0d2a39840a882f480e7026402e406580ba168c032405d8bea0174594805d00cb0104014801a80bb17cc2fa90df0ad2026c839805d090e02c408a8935124e01040a4822d04ad01762fa81d90be617442fa90df0136005c32e83550c1e32a487f800f0196109c8cc814e8083003c03290df0082017403a809f21fe01cc08d86770eb1027e03a81d300c901d603280750cd63bd4283407580ba003c03890ff1ff901ce04d807100c20b0c2db8cf880cb17d4020d0730286017404c8073013601940204073a092437c1fa85068083003c2b280411b610196008805d03ae003c01e813306120c041cb820904ba044486f8213013e04c405040639322494a02ec05d0022075c1628065080a030a02ecc050435010620283f919d647046d2401d8236210c0e44013841a01045be8013129211f40318b490e36003c00c805f003a029c02e8317018e2c3c0c580be80bb017400c401d803a017627b80b8803b437c5c081b50026252402f8063169206bc0208b7d08fa1c6c45e800f062e07041d4834104560174587810b0312062c3b987770e761db42af8d6b027614945bd8107020201d407940138026437c039401380c62d2400c81ad00822df438d800f00260c5c1d487730e7602d42ff801d0ada04741a18b33024a04ec2008405077101ce8a880a48027018c5a4801321ea0dfc86f8b808027018c5a48019035a01045be800f21ce1dd43e58013016a17fc587832d00e6437c3f083ff1cc5004e05a800f019612045b781230156004a091c0630216018c5a490df2179004e00780cb09022dbc0318b49003206b405a804116fa439c00987770b7a1e5c5bf8c81017349645bc40a580c62d2400c81ad00822df405a85ff001e2e043f0837f1a4101068cd8949008211cc8ec8b6e8083018c5a480190172466c4a4806316920064007850116fe017c45f91d916de029427b81c116f22e0492c918f0082180a031c01d054a047200eca8b001e004400c9073169200744a4919b03c202d45be8b6f0bfe170423883b6803b003c8398b4900c62df48ec801c80c70cdc2a98123068201e40ee911916dd01860ab806300c223ea0abc91900be260a0aacd49080a3ee20a4cd2b080a3ca2096c8a5030e3cd2077c16505060602060c09b1aed00be0a480c101de04b40178154825b15342a5812c82ab00440aa412d825a) (ReplayFast.packedGroup 6 0x19ac00280550082004402c91f900ba437c009837701b20074031862f1ee211ec01740638026042400e87651b72088c045809912dd018602a804100b247e4335800521be024406f4041800e015402085250dd9010603180610cd60014331866900620394007802f00f202fc033806d16aa069c0518475008203141b5872b027e05043c88b4116ba21e42a08144808319ac002806700da0104031406780c219ac86f80670236033c0e7406780c6018433586630cd20394017800f21d21ddc38d80bf00ba0104829816901e9018e030866b000a198c33480e5001e00bc05f90df00ea28d452580e3035e1c6c1d391090eee1e5c43c84330025018633586630cd2039401780bf00ba001486f806100ea28d45258013024e0cb44b7406187060176335800521be286c581837d00b9013619f804c80bb003c33590df1436001402e8013160600bc87487770e62268c05a847b00be1aca02ec66b1346437c08d80b51436015433186690222039402c80130106088202ac66b000a437c35d86b900c2286c05a8af9160601bc01780d50e3601543bb874510620d9c09f805c80c301843b5876f0d7619ac00290df00de046c075807d005e019c38d81cf01e60e9a030c6b90d761ab4335800521be046c03e8067039e01dc031835305aa01bc039811b039e03cc78683430aee018404940739dfa26ca037c6690cd601ba002c00500e501f608d810a80ef26ec0818a2e80df044436f87050e06476400983c500dd019e1b18379145d018e05b9155149d015650d807d15f1005e0108016809b069c03f403d8042039a015c00f01ad009e437847d019d005601c80ca800f005400086ab0056009c0008007006e411c0228ffd0042031a003c001002a001c7b34027802a001c0008027006e3d9c00a80010d5600ae0a3800f1119009e02a80270b4e0084131402780020ccc01080810072022200ac063002300040088c4f179e310c003808100ee1b9486f85a3004209a42b4824500ce40ac08a800f10d5004604090df0022204c04b80548023001c0008081004e01dc36f90df0b4600842b480bb01420d6c08a8868800f02040008011002a48c486f8783000e192c81d80450386277a003c001002200dc00a85a706662c2c0158003000e157c1668193055a00041cb8921020a0c4a00ac0110b4e108400885a7004216042f940118022023c16586451462008400090470d4e0054087803d00a603b444640158022023c16580010c8a28c4353904506e20004823831d0042013407e8097094a136c0b6802f002a0ad406d408f8002096407480a4811300ac2ae40638002411a008c00104b2000411c8063009a0c2c1868001246200840088097208e248404482c902d90226010810680c7000477f9231013a08d4105806280cb023c053808900c9043e1188037046d043601090ba821730d42f081ce8213437c04d4015802a095200bc0170da1041e00a88f2820300543f640fd802a3fea07dc0151b2502ee00a80ba803b005400e4073802a01ca047c015011d028600a80a081ef00540d140f5802a1a3a079c015048503b600a824c80c3005403040eb802a05d2074c01509a9038e00a883a81bb005415040d5802a2132069c0150e39033e00a8842819b00543de40c9802a441a063c015124d030e00b86728183005c33840bf802e182a05ec0152079026e00a809a8173005447e40b5802a24c2059c015125902c600a88f4815b00544804075802a2432038c01512b101b600a893c80cb00544a7404b802a2412024c01512c500e600a8486804b0bdc01240358bce004a014c029009500ce0078033209219ac0368039005201c41528064806701b401c803311461afa019c0ab001e00dc0148071207a13540368003015a00d42af8049007200cc058850f0d5200041938075002502c603680392015012622d851101d647e402c80490516033a01ac06d007200cc01a855b001e04b40098693048a0c7a056c029090d01b6014806d0f0e013c35f4037801e00a4642803700da013c114900a81570084316401f803e145a054c0290251025e0149156812b0efc4f54093801e34aa037c16700de03ea002c021012642ec088862d0d1a16ac80b80050e221b72049c02102d5024606c89c3165a0c6c581408380d2020c022919b0449020e01091970c5a1aa445180952015020601085f480ff022c058407d83520d9c1d34077808a01da010c021221a01f435f402180fa00040c6802080fb466c000817d000202042b3860700fa3bfc34880830d8201fa03ec63300f9020e00080811fba159a040d19b002e01f42dd863323da322c2cc8607017a174c0a982092416174c0008c0f0bee03a4232923a80fb000403e407f872e082203bd10d00ab00041b8402781ea06f40e482f105b639f2012c59f0219005600a90c880430004199401b8032040c05340158052120404880a9002a009c03f808100ee006c0228333004208bc64e87a700aa07e42b78579078a0e740b084c3216a009202ac00300aa22641e34081802a006c00a807f24b2009c0489069090200a419980dd23da159c11a81cb010602b4040813c80ff009c00a8091090200a403f8093066603748f681d5046a072c0714093802a006a03fc045002a00a41b84077808a005424091ed012d009e00a8481005201fc013807680ff0064834919b00fe))) (q (q (ReplayFast.packedGroup 5 0x437c83989cb002e065c00790df006202b423e8019004241cc4e581af002e27dc2de83b90c7217fc27d84f50bbe26644f389ef126a15340b084dd01dd005e82490df003a005c4f3805f00e1005e007801721be012a00ec04d003a00cc01184fd209241cc86f8b63065a2c82019c00f003a4124000800d1ffa003c5fd911d08c50076824800f036a437c59280e9243e00742b180330eb100760018071164211f400e80330195013600790df006202b423e80cb009a03a4019800f21be41244f3921f164a1d62026d0df2092279c007801900420f04696404b89fa00be01885e70031000e001802e808f000c1c6404380060c1a020c00301e100fe00180b88073000c01c403d80062e3a018c00313e900b60018bb48053026c3464027804e046c01384d302021762013d049001e1f048df80971ff9009600c8021802e00b40108027006200a401280451afd009601388ab1b6a10146758203047a00f40128dac806309cc018403da38247f40234031887e032c2198027005201141f68e7303ca39c2016c5a908320082014c0451b6209cc73b4021804e00846d7843b019610bc6d481e5008500862ef8020804f00fc1e39049013500860068447087e191c7ac80cb03ca0c8a00fc54b000e1bba00ec74f006e3ff200bc0070019005602b81ce801b003469a84051ebd00367af800d01520532006cf3907f23d7a001c00d002a000c0348029051e02f480590c71f4d0056034800300a200f2006c5d90006008402280cd0f19000e08680ab0c0a476400783390042011450591d9001e02ac0108711000602f40ad851e8007000c0068248802700dc0114011815e001600e8011000a19a433583c5001e04b2008c6630cd2005c00a80130dc2484c01c80c105a21a140088517009e27aa00ac0130dc2001433590df002a0b4408d81cf004e0554102801e802b004c37286630cd219ac86f80bf0a82016c1e280848027010433186690026039401880bf21be150400a8967016203744d489a1003201344d34015a0e6010433186690026039405f90df001e00b40258a1d143211d400a402d800a13cc1be8541008219a43318013017e19ac86f8c35160e00b45808a1501c202ca016c0130e12198c86f87d5169600b427583b1033101061c190df000a19a4331801301ca010427e89708083437c05386630cd2004c072800f017e03dc00a40138dc20164823866b0dc20b4434280410cd2030c8fc866301f2177424b912d003a004c02c86e5000a437c02a809f0a320df44574055813612945fd88368083437c08a401d8cd607d2009c3770dc201648fc866b21be0e0c04f80de802312bc28b400580c2) (ReplayFast.packedGroup 4 0x24001801b00223b4a001c017001e001c00680090dde00140a3801b09fe000a00dc009001e001c020800c802f002486f80a1002e001c86f809b0d1a313c5e7800f001a00246bb88ad0081005e86f809b001e001c00680090a96028408d80031b6a12ec6bb4003806a000a004c007002e437c004801f008e003c00685e7003500260038009179e011457b800f001a003c85182750d39002686f800f003a0084004878d00d61a3200ec00f002e007486f80231cd639b47378001053621ec3ef82a30951008e0078017003a437c1788f0d000200a200ec2e705d639b200bd0df001e00740118bff02363a8c00f84d1000e00142698c4f063e20dc00c8335002e00f2011c01d001e07240118df905ca073a011c0070046003c57b8d77008a3844002801d0392437c006844500320cd40324023803a003c177401d801e000400e810910ce344c022838e803b437c013801f0235005e18b800f000e00342f3819a8017437c0079073002e00740188049005a2db402f847d001608ac27e8087175a2e4c2a68022801700b4024847d00be0c5c19b832100a62cf40058ba1105e2ba42ff82b303ba043a005c02d009211f402f81ab09ee40545d9872b05d23bfc82a800b15d100c6280801c8047008418f80010ead007600790df006202b423e80cb0072)) (q (ReplayFast.packedGroup 3 0x1e34064803b0056003c00680070bd2006400a813504e23422003c00500021e3403d80fb0012002c0034009801e00340018005005600246848135005d0026007800d000609c400a802e800f001434680d30f19001600780370a8d00060028003000203440078081001a1aac4468042800300140008003001e313c6bb8081001a09d40e7400580060012000c00300020016040868c8003000c0408001000e000c00780048003001c07f800f026e04d402280130002344c006849f04ea0252002c00d000a023400c4007801e001c34680090022368409b80248023003c1ab4009801e344c0904005815a179401f4003800e) (ReplayFast.packedGroup 0 0x6020400080050f1a01ec07d80050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24601 : (runProg 6 (evenMask 217) (s24601,get4 s24601 0) p24601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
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
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h86 h88 h90 h94 h100 h102 h108 h112 h116 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s24601 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4008,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z973,Z5068,Z973,Z973⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6103,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u63 Z2826 63),(R Z7050 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4414 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1167,Z5262,Z1167,Z1167⟩,⟨(R u112 Z2065 112),Z6410,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u127 Z3045 127),Z7218,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z462,(R Z4750 u76 76),Z462,Z462⟩,⟨Z1369,(R Z5534 u90 90),Z1369,Z1369⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z6737 u94 94),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u63 Z3247 63),(R Z7486 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4929 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1516,(R Z5801 u102 102),Z1516,Z1516⟩,⟨(R u113 Z2534 113),Z6905,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3637,Z7646,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4092 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,(R Z5114 u90 90),Z989,Z989⟩,⟨Z1923,Z6170,Z1923,Z1923⟩,⟨Z2881,(R Z7096 u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u15 Z305 15),(R Z4518 u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1192,Z5296,Z1192,Z1192⟩,⟨(R u44 Z2138 44),Z6535,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3101,Z7249,Z3101,Z3101⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4783,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1400,(R Z5571 u90 90),Z1400,Z1400⟩,⟨(R Z2345 u111 111),(R Z6776 u116 116),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3323,(R (R Z7513 u88 88) u94 94),Z3323,Z3323⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4971 u76 76) u90 90),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1627,Z5837,Z1627,Z1627⟩,⟨(R u49 Z2551 49),(R Z6947 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3704,(R Z7693 u94 94),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4164,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1063,(R Z5159 u102 102),Z1063,Z1063⟩,⟨Z1941,Z6230,Z1941,Z1941⟩,⟨(R u113 Z2947 113),Z7131,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z375,(R Z4596 u102 102),Z375,Z375⟩,⟨Z1259,(R Z5429 u90 90),Z1259,Z1259⟩,⟨Z2156,(R Z6591 u116 116),Z2156,Z2156⟩,⟨(R u127 Z3164 127),(R Z7296 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4856,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1427,Z5656,Z1427,Z1427⟩,⟨(R u112 Z2377 112),Z6820,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3452,(R (R Z7536 u88 88) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5004 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1723 36),Z5966,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u36 Z2666 36),Z6978,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3794,(R Z7732 u94 94),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4336 u102 102),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u22 Z1086 22),Z5219,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2025 u111 111),(R Z6350 u88 88),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2991,Z7193,Z2991,Z2991⟩⟩,⟨⟨(R Z404 u88 88),Z4692,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1297,Z5491,Z1297,Z1297⟩,⟨Z2189,(R Z6707 u116 116),Z2189,Z2189⟩,⟨Z3209,(R Z7409 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z693,Z4902,Z693,Z693⟩,⟨Z1499,Z5736,Z1499,Z1499⟩,⟨(R (R u112 (R Z2504 u111 111) 112) u128 128),Z6854,(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R u112 (R Z2504 u111 111) 112) u128 128)⟩,⟨Z3555,(R (R Z7565 u88 88) u116 116),Z3555,Z3555⟩⟩,⟨⟨Z925,(R Z5037 u76 76),Z925,Z925⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6030,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u22 Z2762 22),Z6999,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3868,(R Z7766 u116 116),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4040,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z977,(R Z5088 u90 90),Z977,Z977⟩,⟨Z1873,(R Z6115 u88 88),Z1873,Z1873⟩,⟨(R u127 Z2841 127),(R Z7057 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u22 Z261 22),Z4428,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1177 u88 88),Z5267,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2104,(R Z6483 u116 116),Z2104,Z2104⟩,⟨(R u127 Z3056 127),(R Z7227 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z475,(R Z4759 u102 102),Z475,Z475⟩,⟨Z1376,(R Z5539 u90 90),Z1376,Z1376⟩,⟨Z2319,(R Z6750 u88 88),Z2319,Z2319⟩,⟨(R u127 Z3257 127),(R (R Z7498 u88 88) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4934 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u22 Z1520 22),(R Z5808 u102 102),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2538 113),Z6909,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3666,Z7651,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4104 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z999,Z5125,Z999,Z999⟩,⟨Z1929,(R Z6190 u94 94),Z1929,Z1929⟩,⟨Z2885,(R Z7107 u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u15 Z318 15),Z4526,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u22 Z1196 22),Z5302,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2143,Z6546,Z2143,Z2143⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),Z7258,(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z550 79),Z4811,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1404,(R Z5586 u90 90),Z1404,Z1404⟩,⟨Z2354,(R Z6794 u88 88),Z2354,Z2354⟩,⟨Z3352,(R (R (R Z7519 u88 88) u94 94) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4976 u76 76) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1631,Z5850,Z1631,Z1631⟩,⟨(R u113 Z2575 113),(R Z6951 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3738,(R Z7697 u94 94),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4186,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1072 u86 86),(R Z5164 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1948,Z6246,Z1948,Z1948⟩,⟨(R u113 Z2956 113),Z7162,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z379,(R Z4611 u102 102),Z379,Z379⟩,⟨(R Z1283 u90 90),Z5457,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2171,Z6631,Z2171,Z2171⟩,⟨Z3184,(R Z7310 u88 88),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z647 79),(R Z4869 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1442 u90 90),(R Z5718 u102 102),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2384,(R Z6832 u94 94),Z2384,Z2384⟩,⟨Z3465,(R (R Z7543 u88 88) u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5010 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5983,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2707 49),(R Z6983 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3828,Z7739,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z179,Z4350,Z179,Z179⟩,⟨(R u22 Z1090 22),(R Z5228 u90 90),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2030,(R Z6363 u88 88),Z2030,Z2030⟩,⟨Z3002,(R Z7202 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z415 1),Z4724,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1301,Z5508,Z1301,Z1301⟩,⟨(R (R Z2237 u108 108) u111 111),Z6716,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R (R Z3225 u94 94) u128 128),(R Z7435 u94 94),(R (R Z3225 u94 94) u128 128),(R (R Z3225 u94 94) u128 128)⟩⟩,⟨⟨Z697,(R Z4908 u76 76),Z697,Z697⟩,⟨Z1504,Z5750,Z1504,Z1504⟩,⟨(R u49 Z2515 49),(R Z6866 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3578,(R Z7586 u94 94),Z3578,Z3578⟩⟩,⟨⟨Z948,(R Z5042 u76 76),Z948,Z948⟩,⟨(R u36 Z1824 36),(R Z6047 u88 88),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u22 Z2773 22),Z7009,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3877,(R Z7779 u116 116),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4064 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z981,(R Z5102 u90 90),Z981,Z981⟩,⟨Z1893,Z6130,Z1893,Z1893⟩,⟨(R u127 Z2850 127),(R Z7085 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z275,Z4470,Z275,Z275⟩,⟨(R u22 Z1183 22),(R Z5283 u102 102),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2112,(R Z6502 u94 94),Z2112,Z2112⟩,⟨(R u127 Z3063 127),(R Z7238 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z484,Z4766,Z484,Z484⟩,⟨Z1389,(R (R Z5554 u90 90) u102 102),Z1389,Z1389⟩,⟨Z2329,Z6755,Z2329,Z2329⟩,⟨(R u63 Z3265 63),(R Z7503 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4955 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5815 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6918 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3680,(R Z7670 u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4118 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5137,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1933,Z6203,Z1933,Z1933⟩,⟨(R (R (R Z2911 u88 88) u116 116) u128 128),Z7117,(R (R (R Z2911 u88 88) u116 116) u128 128),(R (R (R Z2911 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z334 79),Z4542,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1200,Z5310,Z1200,Z1200⟩,⟨(R u44 Z2147 44),(R Z6559 u116 116),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3128 63),(R Z7275 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4819 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1408,Z5606,Z1408,Z1408⟩,⟨Z2365,(R Z6799 u88 88),Z2365,Z2365⟩,⟨Z3397,(R Z7523 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4982 u76 76) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5860,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),(R (R Z6956 u88 88) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3745,(R Z7705 u94 94),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4246,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1078 22),Z5175,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z1999,Z6286,Z1999,Z1999⟩,⟨Z2977,(R Z7174 u88 88),Z2977,Z2977⟩⟩,⟨⟨Z390,Z4644,Z390,Z390⟩,⟨Z1289,Z5463,Z1289,Z1289⟩,⟨Z2181,Z6647,Z2181,Z2181⟩,⟨Z3196,(R Z7340 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z658 79),Z4877,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1452,(R Z5723 u102 102),Z1452,Z1452⟩,⟨Z2393,Z6839,Z2393,Z2393⟩,⟨Z3493,(R (R Z7549 u88 88) u116 116),Z3493,Z3493⟩⟩,⟨⟨Z888,(R (R Z5023 u76 76) u102 102),Z888,Z888⟩,⟨(R u36 Z1770 36),Z5995,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2732 113),(R (R Z6989 u94 94) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3832,Z7746,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4364,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u22 Z1094 22),Z5240,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u36 Z2036 36),(R Z6379 u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3012,(R Z7206 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z440 65),(R Z4734 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1305,(R Z5515 u90 90),Z1305,Z1305⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6721,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u63 Z3232 63),(R Z7443 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z708,(R Z4918 u76 76),Z708,Z708⟩,⟨(R u22 Z1508 22),(R Z5790 u102 102),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2526 113),(R Z6881 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3615,(R Z7636 u94 94),Z3615,Z3615⟩⟩,⟨⟨Z952,(R Z5049 u76 76),Z952,Z952⟩,⟨(R u36 Z1828 36),Z6063,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2801 u86 86),Z7020,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3881,Z7806,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4078 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z985,(R Z5107 u90 90),Z985,Z985⟩,⟨(R Z1918 u102 102),Z6146,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2872,(R Z7091 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4492,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1187,Z5289,Z1187,Z1187⟩,⟨Z2134,(R Z6518 u94 94),Z2134,Z2134⟩,⟨Z3086,(R (R Z7245 u94 94) u116 116),Z3086,Z3086⟩⟩,⟨⟨(R Z507 u76 76),Z4777,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1395,(R Z5560 u90 90),Z1395,Z1395⟩,⟨Z2340,Z6763,Z2340,Z2340⟩,⟨(R u63 Z3271 63),(R (R Z7509 u88 88) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4965 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5820,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),Z6936,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3688,(R Z7688 u94 94),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4142,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1022 u88 88) u116 116),Z5146,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z1937,Z6219,Z1937,Z1937⟩,⟨(R u49 Z2932 49),(R Z7122 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4552,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1236,(R Z5419 u90 90),Z1236,Z1236⟩,⟨(R u44 Z2151 44),Z6571,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3153 127),Z7288,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4850 u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1412,Z5635,Z1412,Z1412⟩,⟨(R Z2369 u48 48),Z6809,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3420,(R Z7529 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z4991 u76 76),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5958,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6971 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3763,(R (R Z7715 u94 94) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4322,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1082 22),Z5192,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2006,(R Z6306 u94 94),Z2006,Z2006⟩,⟨Z2986,Z7186,Z2986,Z2986⟩⟩,⟨⟨(R Z400 u88 88),Z4668,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1293,(R Z5479 u102 102),Z1293,Z1293⟩,⟨(R Z2185 u108 108),Z6695,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3201,(R Z7395 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z688,Z4888,Z688,Z688⟩,⟨(R Z1494 u94 94),Z5729,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6845 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3510,(R (R Z7561 u88 88) u116 116),Z3510,Z3510⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z5028 u76 76) u102 102),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1814 u100 100),Z6015,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2743 113),Z6993,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3854,Z7758,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4378 u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1130,Z5257,Z1130,Z1130⟩,⟨(R u36 Z2043 36),(R Z6395 u88 88),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R Z3016 u90 90),(R Z7213 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4742 u76 76) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,(R Z5525 u90 90),Z1341,Z1341⟩,⟨(R u44 Z2252 44),(R Z6728 u116 116),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3238 63),Z7454,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z719,(R (R Z4923 u76 76) u90 90),Z719,Z719⟩,⟨Z1512,(R Z5796 u102 102),Z1512,Z1512⟩,⟨(R u113 Z2530 113),Z6889,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3619,(R Z7642 u94 94),Z3619,Z3619⟩⟩,⟨⟨Z969,Z5062,Z969,Z969⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z6091 u116 116),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7039 u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨(R Z3976 u76 76),(R Z7849 u116 116),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4024,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z974,Z5070,Z974,Z974⟩,⟨(R u36 Z1837 36),Z6106,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u127 Z2834 127),Z7052,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4416 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1168,Z5263,Z1168,Z1168⟩,⟨Z2066,(R Z6438 u116 116),Z2066,Z2066⟩,⟨(R u127 Z3049 127),Z7221,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z471,Z4751,Z471,Z471⟩,⟨Z1370,(R Z5535 u90 90),Z1370,Z1370⟩,⟨Z2295,Z6744,Z2295,Z2295⟩,⟨(R u127 Z3253 127),(R Z7489 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4930 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u22 Z1517 22),(R Z5802 u102 102),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2535 113),(R Z6906 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3639,Z7648,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4096 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z990,Z5116,Z990,Z990⟩,⟨Z1925,Z6174,Z1925,Z1925⟩,⟨Z2882,Z7098,Z2882,Z2882⟩⟩,⟨⟨(R u15 Z308 15),(R Z4520 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u22 Z1193 22),Z5297,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u44 Z2139 44),Z6538,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z7250,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z512,Z4802,Z512,Z512⟩,⟨Z1401,(R Z5579 u90 90),Z1401,Z1401⟩,⟨(R Z2347 u111 111),(R Z6779 u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3324,(R (R Z7514 u88 88) u94 94),Z3324,Z3324⟩⟩,⟨⟨Z758,(R (R Z4972 u76 76) u90 90),Z758,Z758⟩,⟨Z1628,Z5840,Z1628,Z1628⟩,⟨(R u113 Z2572 113),(R (R Z6948 u88 88) u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3706,(R (R Z7694 u94 94) u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4168,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1064,(R Z5160 u102 102),Z1064,Z1064⟩,⟨Z1942,Z6234,Z1942,Z1942⟩,⟨(R u113 Z2952 113),Z7133,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z376,(R Z4600 u102 102),Z376,Z376⟩,⟨Z1273,(R Z5430 u90 90),Z1273,Z1273⟩,⟨Z2167,Z6595,Z2167,Z2167⟩,⟨(R u127 Z3165 127),(R Z7307 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4857,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1429,Z5661,Z1429,Z1429⟩,⟨(R u112 Z2378 112),(R Z6826 u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3455,(R Z7537 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5005 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1737,Z5970,Z1737,Z1737⟩,⟨(R u36 Z2667 36),(R Z6979 u116 116),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3823,Z7733,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4340,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u22 Z1087 22),Z5220,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R Z2027 u111 111),(R Z6354 u88 88),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2992,Z7195,Z2992,Z2992⟩⟩,⟨⟨(R Z405 u88 88),Z4704,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1298,Z5492,Z1298,Z1298⟩,⟨(R u44 Z2191 44),Z6710,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3211,(R Z7412 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z694,Z4903,Z694,Z694⟩,⟨Z1501,Z5737,Z1501,Z1501⟩,⟨(R (R u112 (R (R Z2505 u108 108) u111 111) 112) u128 128),Z6855,(R (R u112 (R (R Z2505 u108 108) u111 111) 112) u128 128),(R (R u112 (R (R Z2505 u108 108) u111 111) 112) u128 128)⟩,⟨Z3560,(R Z7566 u88 88),Z3560,Z3560⟩⟩,⟨⟨Z926,(R Z5039 u76 76),Z926,Z926⟩,⟨(R u36 Z1821 36),Z6038,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2767,Z7001,Z2767,Z2767⟩,⟨Z3874,Z7768,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4044,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z978,Z5091,Z978,Z978⟩,⟨Z1879,Z6118,Z1879,Z1879⟩,⟨(R u127 Z2846 127),(R Z7082 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z262,Z4448,Z262,Z262⟩,⟨(R Z1179 u88 88),(R Z5278 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2107,Z6490,Z2107,Z2107⟩,⟨(R u127 Z3057 127),(R Z7235 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z478,Z4760,Z478,Z478⟩,⟨Z1381,(R Z5540 u90 90),Z1381,Z1381⟩,⟨Z2326,Z6752,Z2326,Z2326⟩,⟨(R u127 Z3259 127),(R Z7500 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4935 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5809 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2539 113),Z6910,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3672,(R Z7657 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4110 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1004,Z5127,Z1004,Z1004⟩,⟨Z1930,Z6194,Z1930,Z1930⟩,⟨Z2888,Z7108,Z2888,Z2888⟩⟩,⟨⟨(R u15 Z320 15),Z4528,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u22 Z1197 22),Z5304,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2144,Z6554,Z2144,Z2144⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z7262 u116 116),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z551 79),Z4812,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1405,(R Z5599 u102 102),Z1405,Z1405⟩,⟨Z2356,(R (R Z6795 u88 88) u94 94),Z2356,Z2356⟩,⟨Z3392,(R (R Z7520 u88 88) u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4977 u76 76) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z5851,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R u113 Z2576 113),(R Z6952 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3739,(R Z7698 u94 94),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4188,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1074 u86 86),Z5165,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1950,(R Z6250 u94 94),Z1950,Z1950⟩,⟨(R u113 Z2958 113),Z7169,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z380,(R Z4616 u102 102),Z380,Z380⟩,⟨(R Z1285 u90 90),Z5459,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2172,Z6639,Z2172,Z2172⟩,⟨Z3190,(R (R Z7317 u88 88) u116 116),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z648 79),(R Z4871 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5719 u102 102),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u112 Z2386 112),(R Z6835 u94 94),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3467,(R Z7544 u88 88),Z3467,Z3467⟩⟩,⟨⟨Z864,(R Z5011 u76 76),Z864,Z864⟩,⟨(R Z1762 u100 100),(R Z5986 u94 94),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2719 49),(R Z6984 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3829,Z7741,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4352,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u22 Z1091 22),(R Z5232 u90 90),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R u36 Z2031 36),(R Z6371 u88 88),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z3003,(R Z7203 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u1 Z426 1),Z4730,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1302,(R Z5510 u90 90),Z1302,Z1302⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6717 u88 88),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R (R Z3226 u94 94) u128 128),(R Z7437 u94 94),(R (R Z3226 u94 94) u128 128),(R (R Z3226 u94 94) u128 128)⟩⟩,⟨⟨Z702,(R Z4910 u76 76),Z702,Z702⟩,⟨(R u22 Z1505 22),Z5751,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2518 49),Z6867,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3589,(R Z7587 u94 94),Z3589,Z3589⟩⟩,⟨⟨Z949,(R Z5044 u76 76),Z949,Z949⟩,⟨(R u36 Z1825 36),Z6054,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2781,Z7012,Z2781,Z2781⟩,⟨Z3878,(R Z7794 u116 116),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4068 u76 76) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,(R Z5103 u90 90),Z982,Z982⟩,⟨Z1894,Z6131,Z1894,Z1894⟩,⟨(R u127 Z2852 127),(R Z7086 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z284,Z4472,Z284,Z284⟩,⟨(R u22 Z1184 22),(R Z5284 u102 102),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2115,(R Z6506 u94 94),Z2115,Z2115⟩,⟨Z3071,(R Z7239 u94 94),Z3071,Z3071⟩⟩,⟨⟨Z492,Z4769,Z492,Z492⟩,⟨Z1392,(R (R Z5556 u90 90) u102 102),Z1392,Z1392⟩,⟨Z2330,Z6757,Z2330,Z2330⟩,⟨(R u63 Z3266 63),(R Z7504 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4957 u76 76) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5816 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2544 49),(R Z6921 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3682,Z7677,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4120 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z5139 u102 102),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1934,Z6207,Z1934,Z1934⟩,⟨Z2912,(R Z7118 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z335 79),Z4544,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1201,Z5311,Z1201,Z1201⟩,⟨(R u44 Z2148 44),Z6562,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3140 63),Z7276,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4823 u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1409,(R Z5618 u102 102),Z1409,Z1409⟩,⟨Z2366,(R (R Z6803 u88 88) u116 116),Z2366,Z2366⟩,⟨Z3399,(R Z7524 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z787 79),(R Z4984 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5862,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6957 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3746,(R Z7706 u94 94),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4250,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1079 22),Z5178,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2001,Z6290,Z2001,Z2001⟩,⟨Z2978,Z7176,Z2978,Z2978⟩⟩,⟨⟨Z392,Z4648,Z392,Z392⟩,⟨Z1290,(R Z5474 u102 102),Z1290,Z1290⟩,⟨Z2182,(R Z6662 u116 116),Z2182,Z2182⟩,⟨Z3198,(R Z7343 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z659 79),Z4880,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1470,(R Z5724 u102 102),Z1470,Z1470⟩,⟨(R Z2399 u102 102),Z6840,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3495,(R Z7550 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z906,(R (R Z5024 u76 76) u102 102),Z906,Z906⟩,⟨Z1808,Z5999,Z1808,Z1808⟩,⟨(R u113 Z2733 113),(R Z6990 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3842,(R Z7751 u116 116),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4366,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u22 Z1095 22),Z5242,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u36 Z2037 36),(R (R Z6390 u88 88) u116 116),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z3013 u90 90),(R Z7207 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4736 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1306,(R Z5519 u90 90),Z1306,Z1306⟩,⟨(R u44 Z2246 44),Z6722,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3234 63),Z7446,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z712,(R Z4919 u76 76),Z712,Z712⟩,⟨(R u22 Z1509 22),(R Z5791 u102 102),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2527 113),(R Z6882 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3616,(R Z7639 u94 94),Z3616,Z3616⟩⟩,⟨⟨Z960,(R Z5054 u76 76),Z960,Z960⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6066,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7032,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3882,Z7813,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4080 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z986,(R Z5108 u90 90),Z986,Z986⟩,⟨(R Z1919 u102 102),Z6155,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2875,(R (R Z7092 u88 88) u116 116),Z2875,Z2875⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4494,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1189,Z5290,Z1189,Z1189⟩,⟨Z2135,(R Z6526 u94 94),Z2135,Z2135⟩,⟨(R u44 Z3087 44),(R Z7246 u94 94),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4779,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1397,(R Z5564 u90 90),Z1397,Z1397⟩,⟨(R Z2342 u111 111),(R Z6765 u88 88),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3273 63),(R Z7510 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4966 u76 76) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1606,Z5821,Z1606,Z1606⟩,⟨(R u49 Z2548 49),Z6937,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3697,(R Z7689 u94 94),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4146,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,Z5147,Z1023,Z1023⟩,⟨Z1938,(R Z6222 u116 116),Z1938,Z1938⟩,⟨(R u113 Z2940 113),(R Z7124 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4592 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1238,(R Z5420 u90 90),Z1238,Z1238⟩,⟨(R u44 Z2152 44),Z6579,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3154 127),(R Z7290 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z586,Z4851,Z586,Z586⟩,⟨Z1413,Z5650,Z1413,Z1413⟩,⟨(R Z2370 u48 48),(R Z6815 u116 116),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3434,(R Z7530 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4995 u76 76),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5959,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),Z6972,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3765,(R Z7716 u94 94),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z141,Z4326,Z141,Z141⟩,⟨(R u22 Z1083 22),Z5211,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2007,Z6310,Z2007,Z2007⟩,⟨Z2988,(R Z7188 u88 88),Z2988,Z2988⟩⟩,⟨⟨Z401,Z4676,Z401,Z401⟩,⟨Z1294,Z5481,Z1294,Z1294⟩,⟨(R Z2186 u108 108),(R Z6701 u116 116),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3202,(R Z7399 u88 88),Z3202,Z3202⟩⟩,⟨⟨Z689,Z4889,Z689,Z689⟩,⟨(R Z1495 u94 94),Z5730,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u112 Z2495 112),Z6846,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3536,(R Z7562 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5029 u76 76),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1815 u100 100),(R Z6018 u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2744 113),Z6994,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3860,(R Z7763 u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4380 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1141,(R Z5259 u102 102),Z1141,Z1141⟩,⟨Z2046,(R Z6398 u88 88),Z2046,Z2046⟩,⟨(R Z3017 u90 90),(R Z7214 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4744 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1343,(R Z5530 u90 90),Z1343,Z1343⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6729,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u63 Z3239 63),Z7459,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4924 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1513,(R Z5797 u102 102),Z1513,Z1513⟩,⟨(R u113 Z2531 113),(R Z6890 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3620,Z7643,Z3620,Z3620⟩⟩,⟨⟨Z970,(R Z5064 u102 102),Z970,Z970⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6094,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2806,Z7040,Z2806,Z2806⟩,⟨Z3992,(R Z7852 u116 116),Z3992,Z3992⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4028,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z975,Z5071,Z975,Z975⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6110,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u127 Z2837 127),(R Z7054 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4418 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1171,Z5265,Z1171,Z1171⟩,⟨(R u112 Z2076 112),Z6454,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u127 Z3050 127),(R Z7224 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z472,(R Z4754 u90 90),Z472,Z472⟩,⟨Z1371,(R Z5536 u90 90),Z1371,Z1371⟩,⟨Z2300,Z6748,Z2300,Z2300⟩,⟨(R u127 Z3254 127),(R (R Z7490 u88 88) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4931 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u22 Z1518 22),(R Z5804 u102 102),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2536 113),Z6907,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3661,(R Z7649 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4098 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z995,(R Z5118 u102 102),Z995,Z995⟩,⟨Z1927,(R Z6178 u88 88),Z1927,Z1927⟩,⟨Z2883,Z7101,Z2883,Z2883⟩⟩,⟨⟨(R u15 Z309 15),Z4522,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u22 Z1194 22),Z5298,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R u44 Z2140 44),Z6539,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7254 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z518 15),Z4806,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1402,(R Z5584 u90 90),Z1402,Z1402⟩,⟨Z2348,(R Z6782 u94 94),Z2348,Z2348⟩,⟨Z3325,(R (R Z7515 u88 88) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4973 u76 76) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1629,Z5841,Z1629,Z1629⟩,⟨(R u113 Z2573 113),(R Z6949 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3733,(R Z7695 u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4172,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1070 u86 86),(R Z5162 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1943,(R Z6238 u88 88),Z1943,Z1943⟩,⟨(R u113 Z2953 113),Z7136,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z377,(R Z4604 u102 102),Z377,Z377⟩,⟨Z1274,(R Z5455 u102 102),Z1274,Z1274⟩,⟨Z2168,Z6615,Z2168,Z2168⟩,⟨(R u127 Z3166 127),(R Z7308 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4858,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1438,Z5662,Z1438,Z1438⟩,⟨Z2380,(R Z6829 u94 94),Z2380,Z2380⟩,⟨Z3456,(R Z7539 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5006 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5974 u88 88),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2669,Z6980,Z2669,Z2669⟩,⟨Z3826,Z7734,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z162,Z4346,Z162,Z162⟩,⟨(R u22 Z1088 22),(R Z5222 u90 90),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R Z2028 u111 111),(R (R Z6358 u88 88) u94 94),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2994,(R Z7199 u116 116),Z2994,Z2994⟩⟩,⟨⟨Z406,Z4706,Z406,Z406⟩,⟨Z1299,Z5493,Z1299,Z1299⟩,⟨Z2229,Z6713,Z2229,Z2229⟩,⟨Z3220,(R Z7423 u94 94),Z3220,Z3220⟩⟩,⟨⟨Z695,(R Z4904 u76 76),Z695,Z695⟩,⟨(R u22 Z1502 22),Z5741,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2509 49),Z6859,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3572,(R Z7567 u94 94),Z3572,Z3572⟩⟩,⟨⟨Z935,(R Z5040 u76 76),Z935,Z935⟩,⟨(R u36 Z1822 36),Z6042,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u22 Z2768 22),(R Z7006 u116 116),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3875,(R Z7773 u116 116),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4052 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z979,(R Z5093 u102 102),Z979,Z979⟩,⟨Z1880,Z6122,Z1880,Z1880⟩,⟨(R u127 Z2847 127),(R Z7083 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u22 Z263 22),Z4464,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1180 u88 88),(R Z5280 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2108,(R Z6494 u94 94),Z2108,Z2108⟩,⟨(R u127 Z3061 127),Z7236,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z481,Z4761,Z481,Z481⟩,⟨Z1382,(R Z5541 u90 90),Z1382,Z1382⟩,⟨Z2327,(R Z6753 u94 94),Z2327,Z2327⟩,⟨(R u127 Z3261 127),(R (R Z7501 u88 88) u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4936 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5810 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6914 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3675,Z7663,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4112 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1010,(R Z5129 u102 102),Z1010,Z1010⟩,⟨Z1931,Z6198,Z1931,Z1931⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),Z7112,(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z328 79),Z4534,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u22 Z1198 22),Z5305,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2145,Z6555,Z2145,Z2145⟩,⟨Z3124,Z7263,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z555 79),(R Z4815 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1406,Z5601,Z1406,Z1406⟩,⟨Z2357,(R Z6796 u88 88),Z2357,Z2357⟩,⟨Z3393,(R (R Z7521 u88 88) u94 94),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4978 u76 76) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1657 u88 88) u128 128),Z5852,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u113 Z2577 113),(R Z6953 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3741,(R (R Z7702 u94 94) u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4194,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1075,Z5166,Z1075,Z1075⟩,⟨Z1977,Z6254,Z1977,Z1977⟩,⟨Z2965,(R Z7171 u116 116),Z2965,Z2965⟩⟩,⟨⟨Z383,Z4624,Z383,Z383⟩,⟨(R Z1286 u90 90),Z5461,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2179,(R Z6642 u116 116),Z2179,Z2179⟩,⟨Z3194,(R Z7319 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z656 79),(R Z4873 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5720 u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u112 Z2387 112),(R (R Z6836 u94 94) u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3488,(R Z7545 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u22 Z875 22),(R (R Z5021 u76 76) u102 102),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R Z1763 u102 102),Z5991,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2727 113),(R Z6985 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3830,Z7742,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4360,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u22 Z1092 22),Z5236,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2033,(R Z6375 u88 88),Z2033,Z2033⟩,⟨Z3005,(R (R Z7204 u88 88) u94 94),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z434 65),Z4732,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1303,(R (R Z5512 u90 90) u102 102),Z1303,Z1303⟩,⟨(R (R Z2240 u108 108) u111 111),Z6719,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R (R Z3227 u94 94) u128 128),(R (R Z7441 u94 94) u116 116),(R (R Z3227 u94 94) u128 128),(R (R Z3227 u94 94) u128 128)⟩⟩,⟨⟨Z704,(R (R Z4912 u76 76) u102 102),Z704,Z704⟩,⟨Z1506,Z5752,Z1506,Z1506⟩,⟨(R u49 Z2524 49),(R Z6871 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3613,(R Z7602 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z950,(R Z5045 u76 76),Z950,Z950⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z6058 u94 94),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2790,(R Z7013 u116 116),Z2790,Z2790⟩,⟨Z3879,(R Z7795 u116 116),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4072 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z983,(R Z5104 u90 90),Z983,Z983⟩,⟨Z1896,Z6135,Z1896,Z1896⟩,⟨Z2855,(R Z7087 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R Z294 u86 86),(R Z4478 u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u22 Z1185 22),Z5285,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2130,(R Z6507 u94 94),Z2130,Z2130⟩,⟨Z3075,(R Z7240 u94 94),Z3075,Z3075⟩⟩,⟨⟨Z503,Z4773,Z503,Z503⟩,⟨Z1393,(R (R Z5557 u90 90) u102 102),Z1393,Z1393⟩,⟨Z2338,(R Z6761 u116 116),Z2338,Z2338⟩,⟨(R u63 Z3268 63),(R Z7506 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4959 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5817,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2545 49),(R Z6932 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3684,Z7683,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4130,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1020 u116 116),Z5141,(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z1935,Z6210,Z1935,Z1935⟩,⟨(R u49 Z2920 49),(R Z7119 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4548,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1202,Z5312,Z1202,Z1202⟩,⟨(R u44 Z2149 44),Z6563,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3151 127),(R Z7280 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4824 u90 90),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1410,(R Z5620 u102 102),Z1410,Z1410⟩,⟨Z2367,(R Z6804 u88 88),Z2367,Z2367⟩,⟨Z3412,(R Z7527 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4988 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5872,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6958 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3747,(R Z7708 u94 94),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4314 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1080 22),Z5190,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2002,(R Z6294 u88 88),Z2002,Z2002⟩,⟨Z2981,(R Z7177 u94 94),Z2981,Z2981⟩⟩,⟨⟨Z394,Z4652,Z394,Z394⟩,⟨Z1291,(R Z5475 u102 102),Z1291,Z1291⟩,⟨(R Z2183 u108 108),(R Z6663 u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3199,(R Z7346 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z660 79),Z4886,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1490,Z5725,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6841,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3498,(R Z7551 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R Z5026 u76 76) u102 102),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R Z1812 u100 100),Z6003,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2738 113),(R Z6991 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3847,Z7752,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4368,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1096 22),Z5245,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2040,(R (R Z6391 u88 88) u116 116),Z2040,Z2040⟩,⟨(R Z3014 u90 90),(R Z7208 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4737 u76 76) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1307,(R Z5521 u90 90),Z1307,Z1307⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6723,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u63 Z3235 63),(R Z7450 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z715,(R Z4920 u76 76),Z715,Z715⟩,⟨Z1510,(R Z5793 u102 102),Z1510,Z1510⟩,⟨(R u113 Z2528 113),Z6884,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3617,(R (R Z7640 u94 94) u116 116),Z3617,Z3617⟩⟩,⟨⟨Z966,(R Z5055 u76 76),Z966,Z966⟩,⟨(R u36 Z1830 36),Z6078,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7034 u116 116),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3884,(R Z7815 u116 116),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4086 u76 76) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z987,(R Z5112 u90 90),Z987,Z987⟩,⟨(R Z1920 u102 102),(R Z6159 u116 116),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2878,(R Z7093 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4502,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1190,Z5293,Z1190,Z1190⟩,⟨Z2136,(R Z6530 u94 94),Z2136,Z2136⟩,⟨(R u44 Z3091 44),(R Z7247 u94 94),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4781,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1398,(R Z5567 u90 90),Z1398,Z1398⟩,⟨(R Z2343 u111 111),Z6767,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3320,(R Z7511 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4968 u76 76) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1617,Z5822,Z1617,Z1617⟩,⟨(R u49 Z2549 49),(R Z6943 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3701,(R Z7690 u94 94),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4148,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1025 22),(R Z5157 u102 102),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1939,(R Z6223 u116 116),Z1939,Z1939⟩,⟨(R u113 Z2943 113),(R Z7126 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4593 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1239,(R Z5424 u90 90),Z1239,Z1239⟩,⟨Z2153,Z6587,Z2153,Z2153⟩,⟨(R u127 Z3162 127),(R Z7291 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z618,Z4852,Z618,Z618⟩,⟨Z1414,Z5652,Z1414,Z1414⟩,⟨(R Z2371 u48 48),(R Z6818 u94 94),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3437,(R Z7532 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5001 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5962,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u36 Z2664 36),Z6974,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3767,(R (R Z7730 u94 94) u116 116),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4328,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R u22 Z1084 22),(R Z5213 u102 102),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2009,Z6314,Z2009,Z2009⟩,⟨Z2989,(R Z7191 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R Z402 u88 88),Z4684,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1295,Z5488,Z1295,Z1295⟩,⟨Z2187,(R Z6703 u116 116),Z2187,Z2187⟩,⟨Z3203,(R (R Z7400 u88 88) u94 94),Z3203,Z3203⟩⟩,⟨⟨Z690,Z4895,Z690,Z690⟩,⟨(R Z1496 u94 94),Z5733,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R u112 (R (R Z2501 u108 108) u111 111) 112) u128 128),Z6849,(R (R u112 (R (R Z2501 u108 108) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u108 108) u111 111) 112) u128 128)⟩,⟨Z3543,(R Z7563 u88 88),Z3543,Z3543⟩⟩,⟨⟨Z917,(R Z5030 u76 76),Z917,Z917⟩,⟨Z1817,(R Z6019 u116 116),Z1817,Z1817⟩,⟨(R u113 Z2745 113),Z6997,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3861,Z7764,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4388 u90 90) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1153,Z5260,Z1153,Z1153⟩,⟨(R u36 Z2049 36),(R Z6399 u88 88),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3018,Z7215,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),(R Z4748 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1355,(R Z5531 u90 90),Z1355,Z1355⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6731,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u63 Z3241 63),(R Z7471 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4926 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u22 Z1514 22),(R Z5799 u102 102),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2532 113),Z6902,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3632,Z7644,Z3632,Z3632⟩⟩,⟨⟨Z971,Z5066,Z971,Z971⟩,⟨(R u36 Z1834 36),Z6098,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u63 Z2814 63),Z7041,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4038,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z976,Z5072,Z976,Z976⟩,⟨Z1871,(R Z6114 u88 88),Z1871,Z1871⟩,⟨(R u127 Z2840 127),Z7055,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z247,(R Z4420 u90 90),Z247,Z247⟩,⟨(R Z1176 u88 88),Z5266,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6482 u116 116),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z3051 127),Z7226,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z473,Z4757,Z473,Z473⟩,⟨Z1375,(R Z5537 u90 90),Z1375,Z1375⟩,⟨Z2317,Z6749,Z2317,Z2317⟩,⟨(R u127 Z3256 127),(R Z7494 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4932 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1519,(R Z5805 u102 102),Z1519,Z1519⟩,⟨(R u113 Z2537 113),Z6908,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3665,Z7650,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4100 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z998,Z5120,Z998,Z998⟩,⟨Z1928,Z6186,Z1928,Z1928⟩,⟨Z2884,Z7106,Z2884,Z2884⟩⟩,⟨⟨(R u15 Z315 15),Z4524,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u22 Z1195 22),Z5301,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2142,Z6543,Z2142,Z2142⟩,⟨(R (R Z3120 u108 108) u128 128),Z7255,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z531 15),Z4810,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1403,(R Z5585 u90 90),Z1403,Z1403⟩,⟨Z2353,Z6791,Z2353,Z2353⟩,⟨Z3327,(R (R Z7518 u88 88) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4974 u76 76) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1630,Z5844,Z1630,Z1630⟩,⟨(R u113 Z2574 113),(R Z6950 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3735,(R Z7696 u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z88,Z4184,Z88,Z88⟩,⟨(R Z1071 u86 86),(R Z5163 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1944,Z6242,Z1944,Z1944⟩,⟨(R u113 Z2955 113),Z7159,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z378,(R Z4609 u102 102),Z378,Z378⟩,⟨(R Z1282 u90 90),Z5456,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2170,(R Z6619 u116 116),Z2170,Z2170⟩,⟨Z3177,(R (R Z7309 u88 88) u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z646 79),(R Z4868 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5717 u102 102),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2381,(R Z6830 u94 94),Z2381,Z2381⟩,⟨Z3458,(R Z7542 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5009 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5975 u88 88),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2706 49),(R Z6982 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3827,(R Z7738 u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z173,Z4348,Z173,Z173⟩,⟨(R u22 Z1089 22),(R Z5224 u90 90),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R Z2029 u111 111),(R Z6362 u88 88),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2997,Z7200,Z2997,Z2997⟩⟩,⟨⟨(R u1 Z414 1),Z4708,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1300,Z5506,Z1300,Z1300⟩,⟨(R (R Z2236 u108 108) u111 111),Z6714,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R Z3224 u128 128),(R Z7434 u94 94),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨Z696,(R (R Z4907 u76 76) u90 90),Z696,Z696⟩,⟨Z1503,Z5745,Z1503,Z1503⟩,⟨(R u49 Z2511 49),Z6861,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3575,Z7577,Z3575,Z3575⟩⟩,⟨⟨Z939,(R Z5041 u76 76),Z939,Z939⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z6046 u88 88),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u22 Z2769 22),Z7007,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3876,Z7774,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4062 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,Z5095,Z980,Z980⟩,⟨Z1892,(R Z6126 u94 94),Z1892,Z1892⟩,⟨(R u127 Z2849 127),(R (R Z7084 u88 88) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u22 Z267 22),Z4466,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1181,(R Z5282 u102 102),Z1181,Z1181⟩,⟨Z2110,(R Z6495 u94 94),Z2110,Z2110⟩,⟨(R u127 Z3062 127),Z7237,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z483,Z4765,Z483,Z483⟩,⟨Z1388,(R (R Z5552 u90 90) u102 102),Z1388,Z1388⟩,⟨Z2328,Z6754,Z2328,Z2328⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),(R Z7502 u88 88),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4952 u76 76) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5814 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,Z6915,Z2541,Z2541⟩,⟨Z3677,Z7669,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4116 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1017 u88 88),Z5131,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1932,Z6199,Z1932,Z1932⟩,⟨(R (R (R Z2910 u88 88) u116 116) u128 128),Z7114,(R (R (R Z2910 u88 88) u116 116) u128 128),(R (R (R Z2910 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z331 79),Z4536,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1199,Z5306,Z1199,Z1199⟩,⟨Z2146,(R Z6558 u116 116),Z2146,Z2146⟩,⟨(R u63 Z3127 63),Z7270,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4817 u90 90) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1407,Z5605,Z1407,Z1407⟩,⟨Z2358,(R Z6797 u88 88),Z2358,Z2358⟩,⟨Z3395,(R Z7522 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z766 15),(R Z4980 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1659,Z5855,Z1659,Z1659⟩,⟨(R Z2593 u116 116),(R Z6955 u88 88),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3742,(R Z7703 u94 94),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4232,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1077 22),Z5173,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z1978,(R Z6282 u116 116),Z1978,Z1978⟩,⟨Z2972,Z7172,Z2972,Z2972⟩⟩,⟨⟨Z386,Z4628,Z386,Z386⟩,⟨Z1287,Z5462,Z1287,Z1287⟩,⟨Z2180,(R Z6643 u116 116),Z2180,Z2180⟩,⟨Z3195,(R Z7332 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z657 79),(R Z4874 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5722 u102 102),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u112 Z2390 112),(R Z6837 u94 94),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3489,(R Z7546 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z879,(R (R Z5022 u76 76) u102 102),Z879,Z879⟩,⟨Z1765,Z5994,Z1765,Z1765⟩,⟨(R u113 Z2731 113),(R Z6986 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3831,Z7744,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4362,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1093 22),(R Z5238 u102 102),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2034,(R Z6378 u88 88),Z2034,Z2034⟩,⟨Z3008,(R Z7205 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z437 65),(R Z4733 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1304,(R Z5514 u90 90),Z1304,Z1304⟩,⟨(R Z2241 u111 111),(R Z6720 u94 94),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z3229 u94 94) u128 128),(R Z7442 u94 94),(R (R Z3229 u94 94) u128 128),(R (R Z3229 u94 94) u128 128)⟩⟩,⟨⟨Z706,(R Z4914 u76 76),Z706,Z706⟩,⟨Z1507,(R Z5789 u102 102),Z1507,Z1507⟩,⟨(R u113 Z2525 113),Z6879,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3614,(R Z7633 u94 94),Z3614,Z3614⟩⟩,⟨⟨Z951,(R Z5046 u76 76),Z951,Z951⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6062,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R Z2800 u102 102),Z7014,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3880,Z7801,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4076 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z984,(R (R Z5106 u90 90) u102 102),Z984,Z984⟩,⟨Z1911,Z6142,Z1911,Z1911⟩,⟨Z2859,(R Z7088 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z295 u102 102),Z4482,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u22 Z1186 22),Z5287,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2133,(R Z6510 u94 94),Z2133,Z2133⟩,⟨(R u44 Z3085 44),(R Z7241 u94 94),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4775 u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1394,(R (R Z5558 u90 90) u102 102),Z1394,Z1394⟩,⟨Z2339,Z6762,Z2339,Z2339⟩,⟨(R u63 Z3269 63),(R Z7508 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4963 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5818,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),(R Z6935 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3686,(R Z7685 u116 116),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4134 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5145,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z1936,Z6211,Z1936,Z1936⟩,⟨(R u49 Z2921 49),(R Z7120 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4550,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1235,(R Z5418 u90 90),Z1235,Z1235⟩,⟨(R u44 Z2150 44),Z6566,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3152 127),(R Z7287 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4836,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1411,(R Z5623 u102 102),Z1411,Z1411⟩,⟨Z2368,(R Z6805 u88 88),Z2368,Z2368⟩,⟨Z3418,(R (R Z7528 u88 88) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z792 79),(R Z4989 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5954,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6960 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3756,(R Z7710 u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4318,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1081 22),Z5191,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2004,Z6302,Z2004,Z2004⟩,⟨Z2984,(R Z7185 u116 116),Z2984,Z2984⟩⟩,⟨⟨Z397,Z4656,Z397,Z397⟩,⟨Z1292,(R Z5478 u102 102),Z1292,Z1292⟩,⟨(R Z2184 u108 108),(R Z6691 u116 116),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3200,(R Z7385 u116 116),Z3200,Z3200⟩⟩,⟨⟨Z671,Z4887,Z671,Z671⟩,⟨Z1492,Z5726,Z1492,Z1492⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6844,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3500,(R (R Z7554 u88 88) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R (R Z5027 u76 76) u102 102),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R Z1813 u100 100),Z6007,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2739 113),Z6992,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3848,Z7757,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4374 u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1129,Z5247,Z1129,Z1129⟩,⟨(R u36 Z2042 36),(R Z6394 u88 88),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z3015 u90 90),(R (R Z7212 u88 88) u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4740 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1308,(R (R Z5523 u90 90) u102 102),Z1308,Z1308⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6727,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u63 Z3237 63),Z7451,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4922 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u22 Z1511 22),(R Z5794 u102 102),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2529 113),(R Z6887 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3618,(R Z7641 u94 94),Z3618,Z3618⟩⟩,⟨⟨Z967,(R Z5056 u76 76),Z967,Z967⟩,⟨(R u36 Z1831 36),(R Z6090 u116 116),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7036,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3915,Z7842,Z3915,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4088 u76 76) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z988,(R Z5113 u90 90),Z988,Z988⟩,⟨(R Z1922 u102 102),Z6166,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2880,(R Z7094 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4510,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1191,Z5295,Z1191,Z1191⟩,⟨(R u44 Z2137 44),Z6534,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3093,Z7248,Z3093,Z3093⟩⟩,⟨⟨(R Z510 u90 90),Z4782,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1399,(R Z5569 u90 90),Z1399,Z1399⟩,⟨(R Z2344 u111 111),(R Z6768 u94 94),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3321,(R (R Z7512 u88 88) u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4970 u76 76) u90 90) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1618,Z5827,Z1618,Z1618⟩,⟨(R u49 Z2550 49),Z6944,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3703,(R Z7691 u94 94),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4160,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1038,(R Z5158 u102 102),Z1038,Z1038⟩,⟨Z1940,Z6227,Z1940,Z1940⟩,⟨(R u113 Z2946 113),(R Z7127 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z353,(R Z4594 u102 102),Z353,Z353⟩,⟨Z1248,(R Z5428 u90 90),Z1248,Z1248⟩,⟨Z2154,(R Z6590 u116 116),Z2154,Z2154⟩,⟨(R u127 Z3163 127),Z7292,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4853,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1425,(R Z5654 u102 102),Z1425,Z1425⟩,⟨(R u112 Z2375 112),Z6819,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3451,(R Z7535 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5003 u76 76) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1712,Z5963,Z1712,Z1712⟩,⟨Z2665,Z6975,Z2665,Z2665⟩,⟨Z3773,(R (R Z7731 u94 94) u116 116),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4334 u102 102),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u22 Z1085 22),Z5215,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z2024 u111 111),Z6346,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2990,Z7192,Z2990,Z2990⟩⟩,⟨⟨(R Z403 u88 88),Z4688,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1296,Z5489,Z1296,Z1296⟩,⟨(R Z2188 u108 108),(R Z6706 u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3208,(R (R Z7408 u88 88) u116 116),Z3208,Z3208⟩⟩,⟨⟨Z691,Z4901,Z691,Z691⟩,⟨(R Z1497 u94 94),Z5735,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R u112 (R (R Z2503 u108 108) u111 111) 112) u128 128),(R Z6853 u116 116),(R (R u112 (R (R Z2503 u108 108) u111 111) 112) u128 128),(R (R u112 (R (R Z2503 u108 108) u111 111) 112) u128 128)⟩,⟨Z3553,(R (R Z7564 u88 88) u116 116),Z3553,Z3553⟩⟩,⟨⟨Z922,(R Z5036 u76 76),Z922,Z922⟩,⟨(R u36 Z1819 36),Z6023,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2753,(R Z6998 u116 116),Z2753,Z2753⟩,⟨Z3866,Z7765,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4400 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1154,Z5261,Z1154,Z1154⟩,⟨(R u112 Z2064 112),(R Z6406 u94 94),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u63 Z3037 63),(R Z7216 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,(R Z4749 u76 76),Z459,Z459⟩,⟨Z1364,(R (R Z5533 u90 90) u102 102),Z1364,Z1364⟩,⟨(R u44 Z2258 44),(R Z6734 u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3244 63),Z7472,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4928 u76 76) u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u22 Z1515 22),(R Z5800 u102 102),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2533 113),(R Z6903 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3635,Z7645,Z3635,Z3635⟩⟩,⟨⟨Z972,Z5067,Z972,Z972⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6102,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u63 Z2815 63),(R Z7042 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4006⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24601 ok24601)
