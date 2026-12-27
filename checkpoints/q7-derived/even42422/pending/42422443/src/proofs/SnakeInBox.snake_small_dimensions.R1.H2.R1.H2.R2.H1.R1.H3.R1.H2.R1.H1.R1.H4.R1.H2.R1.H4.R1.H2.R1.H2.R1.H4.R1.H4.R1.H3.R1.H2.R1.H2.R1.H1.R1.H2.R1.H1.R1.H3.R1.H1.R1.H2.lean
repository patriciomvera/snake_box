import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s32448 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277077) (lf 1062958370958917668) (lf 155653)) (node (lf 100617059377319) (lf 9297915697060171284496) (lf 100617059377319) (lf 100617059377319)) (node (lf 138551150198940) (lf 954865381221548084) (lf 138551150198940) (lf 138551150198940)) (node (lf 106994141370981130044981282) (lf 7305541231908302716936) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476885643) (lf 3293509) (lf 828760191729549360) (lf 11476885643)) (node (lf 7315365931) (lf 927833887449874456) (lf 7315365931) (lf 7315365931)) (node (lf 860241) (lf 8855401042256591503444) (lf 860241) (lf 860241)) (node (lf 139104396091621) (lf 990866691792273416) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 29139004497941) (lf 837759150552727568) (lf 9003074055346641010738) (lf 29139004497941)) (node (lf 837769598262853778) (lf 1117012562409111576) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 133605361361107) (lf 122605479460884) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028053) (lf 1062926485121794060) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 103914386137229) (lf 1135007172595253302) (lf 103914386137229) (lf 103914386137229)) (node (lf 66524279119913) (lf 1134999473396023336) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120967255) (lf 122608700391472) (lf 8120967255) (lf 8120967255)) (node (lf 139105067245757) (lf 1098959680724336660) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1409359877) (lf 3260709) (lf 846767993437683750) (lf 1409359877)) (node (lf 22542605918217) (lf 7084369458605781860368) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115557171361) (lf 117654187327540) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876069) (lf 882780298319003656) (lf 1876069) (lf 1876069))) (node (node (lf 3154255887) (lf 3277149) (lf 891816085010481200) (lf 3154255887)) (node (lf 11068532865974057336844) (lf 95663954444312) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 15906463941) (lf 1117024657037197408) (lf 15906463941) (lf 15906463941)) (node (lf 16040911023) (lf 990868890009763852) (lf 16040911023) (lf 16040911023))) (node (node (lf 3691192343) (lf 116559171977240) (lf 7305793462074738245692) (lf 3691192343)) (node (lf 33538930286613) (lf 783712100559470620) (lf 33538930286613) (lf 33538930286613)) (node (lf 51132995625029) (lf 122608834625572) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130775) (lf 747678905225494548) (lf 16712130775) (lf 16712130775))) (node (node (lf 188431) (lf 1080977171206242382) (lf 188431) (lf 188431)) (node (lf 1531963) (lf 927833888658145320) (lf 1531963) (lf 1531963)) (node (lf 51133398278219) (lf 1098983324385181746) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872510601273245884) (lf 990885382684229668) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4765048839) (lf 3178801) (lf 828755793683021866) (lf 4765048839)) (node (lf 57727649128457) (lf 954842292282884112) (lf 57727649128457) (lf 57727649128457)) (node (lf 11953940565910645915652) (lf 864793389479493690) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274567) (lf 765686710423339016) (lf 7047274567) (lf 7047274567))) (node (node (lf 26939175854093) (lf 3457393) (lf 111056043720752) (lf 26939175854093)) (node (lf 1071961176664260750) (lf 954863182198259736) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523139655) (lf 860268902083624972) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753663541484) (lf 801717702841729036) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3959644179) (lf 837759151358033948) (lf 1062952873401057340) (lf 3959644179)) (node (lf 93694038668630720082395158) (lf 864776896805077020) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330785989) (lf 860288695038050342) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775554745) (lf 6789203541226405904404) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1826959) (lf 79168327057424) (lf 1826959) (lf 1826959)) (node (lf 7010609527555859234970) (lf 9150666016837537234984) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718605853) (lf 945863686705791044) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 828760191729549348) (lf 2023663) (lf 2023663)))) (node (node (node (lf 92918464454789) (lf 3359035) (lf 846770193803214890) (lf 92918464454789)) (node (lf 102816082649227) (lf 756690501989793816) (lf 102816082649227) (lf 102816082649227)) (node (lf 5436399685) (lf 9298239982621621616704) (lf 5436399685) (lf 5436399685)) (node (lf 7181262891) (lf 7231970428395444469768) (lf 7181262891) (lf 7181262891))) (node (node (lf 87970662154376) (lf 3416479) (lf 1099008059235991600) (lf 87970662154376)) (node (lf 4362477585) (lf 113256140750872) (lf 4362477585) (lf 4362477585)) (node (lf 53331750412305) (lf 122605478903828) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315699) (lf 8707691942095406694412) (lf 16846315699) (lf 16846315699))) (node (node (lf 85835946946058649289785356) (lf 1134999476013858856) (lf 1062958370958999622) (lf 85835946946058649289785356)) (node (lf 9076653868811560468630) (lf 9298239962830412316700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839151175) (lf 105014769352746) (lf 5839151175) (lf 5839151175)) (node (lf 16846315739) (lf 9002857866071852417044) (lf 16846315739) (lf 16846315739))) (node (node (lf 105563922071696) (lf 7822122127965194256400) (lf 105563922071696) (lf 105563922071696)) (node (lf 68723839311925) (lf 8855301942174068244526) (lf 68723839311925) (lf 68723839311925)) (node (lf 16980353181) (lf 122609103339594) (lf 16980353181) (lf 16980353181)) (node (lf 17249050873) (lf 891816085010481188) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 129749620490276) (lf 1138821)) (node (lf 127005875314855) (lf 7084333429808762830864) (lf 127005875314855) (lf 127005875314855)) (node (lf 516151) (lf 105559559241780) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 9002641686692668473352) (lf 1876163) (lf 1876163))) (node (node (lf 1140957189) (lf 3342667) (lf 97863514603568) (lf 1140957189)) (node (lf 7315267621) (lf 92365419511832) (lf 7315267621) (lf 7315267621)) (node (lf 1663051) (lf 1117009263874277460) (lf 1663051) (lf 1663051)) (node (lf 1135039063399416036) (lf 666609716033650700) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 83418980732527781374738436) (lf 1080953530431176720) (lf 9002857885863061717048) (lf 83418980732527781374738436)) (node (lf 8929061901273685835922) (lf 138546787385368) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410953375891) (lf 105014500835364) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135043461982863572) (lf 81367081975828) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 6936696433977169445004) (lf 981886984287633466) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 66524816023577) (lf 8855256902879259574312) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120885273) (lf 12818645040) (lf 8120885273) (lf 8120885273)) (node (lf 141304224719037) (lf 828753594659684388) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 1098969576328527910) (lf 4630618117)) (node (lf 57727649128487) (lf 9150422809263519252496) (lf 57727649128487) (lf 57727649128487)) (node (lf 9445602264933595545760) (lf 136347495694388) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047258149) (lf 74773770305544) (lf 7047258149) (lf 7047258149))) (node (node (lf 5301985295) (lf 3473761) (lf 1062952873400696880) (lf 5301985295)) (node (lf 61026049810471) (lf 100059182432280) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906463885) (lf 1004384089891045384) (lf 15906463885) (lf 15906463885)) (node (lf 62129856946281) (lf 747674510937079820) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282159239) (lf 117660831105048) (lf 891816085681651772) (lf 12282159239)) (node (lf 64325255864341) (lf 837755296490618908) (lf 64325255864341) (lf 64325255864341)) (node (lf 46734814781461) (lf 115461539381284) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 9002776801278559600660) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319063) (lf 1080983768276009050) (lf 1319063) (lf 1319063)) (node (lf 67623924883483) (lf 8855392010868080934952) (lf 67623924883483) (lf 67623924883483)) (node (lf 120410684874907) (lf 105015709335608) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007727) (lf 97859890708516) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13355786375) (lf 3309875) (lf 93463857463338) (lf 13355786375)) (node (lf 89464347826477860678565896) (lf 963849491537641488) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5839118407) (lf 9298239979323086733370) (lf 5839118407) (lf 5839118407)) (node (lf 16040911015) (lf 882780298319101960) (lf 16040911015) (lf 16040911015))) (node (node (lf 44533509398541) (lf 3178869) (lf 120952453726256) (lf 44533509398541)) (node (lf 4362477615) (lf 954865381221548056) (lf 4362477615) (lf 4362477615)) (node (lf 131405532717255) (lf 860280996711710732) (lf 131405532717255) (lf 131405532717255)) (node (lf 17181843692) (lf 891789696731316236) (lf 17181843692) (lf 17181843692))) (node (node (lf 12550643867) (lf 89620667432988) (lf 891820485338775620) (lf 12550643867)) (node (lf 101717107957927) (lf 927827291588378652) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112149942421) (lf 1004410480183771174) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410315284664) (lf 801722102901522452) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214830097) (lf 927820693310210064) (lf 2214830097) (lf 2214830097)) (node (lf 9224227823600260169882) (lf 864786790262145070) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556701) (lf 1062957277017636932) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958079) (lf 97861903990820) (lf 1958079) (lf 1958079)))) (node (node (node (lf 92368171745412) (lf 3506491) (lf 9002857878166480322602) (lf 92368171745412)) (node (lf 1053944579064422562) (lf 927827290380009496) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 663623) (lf 9150539936938691559502) (lf 663623) (lf 663623)) (node (lf 15906726059) (lf 846751503716155400) (lf 15906726059) (lf 15906726059))) (node (node (lf 5570453523) (lf 3539325) (lf 846774591849726002) (lf 5570453523)) (node (lf 62126769446953) (lf 963886874261880856) (lf 62126769446953) (lf 62126769446953)) (node (lf 7583965201) (lf 122605479002132) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867093) (lf 846753701128798220) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85837127663780156267462668) (lf 102265520603188) (lf 1098987168515031110) (lf 85837127663780156267462668)) (node (lf 31339772813337) (lf 7822203205952626606120) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116164807) (lf 1004410480452206634) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846119099) (lf 8707745989688981749780) (lf 16846119099) (lf 16846119099))) (node (node (lf 1368227) (lf 9150287701274697891856) (lf 1368227) (lf 1368227)) (node (lf 4094074909) (lf 8043735274921919152174) (lf 4094074909) (lf 4094074909)) (node (lf 778331) (lf 122609640210514) (lf 778331) (lf 778331)) (node (lf 17249018049) (lf 103361072824356) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 1062970465587003428) (lf 1204359)) (node (lf 6715398561535624495238) (lf 9297942718657935556624) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1564855) (lf 113256140750900) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 8707529810309797806088) (lf 1892547) (lf 1892547))) (node (node (lf 9731940491) (lf 3539279) (lf 882806686598234160) (lf 9731940491)) (node (lf 4093943821) (lf 95661001654296) (lf 4093943821) (lf 4093943821)) (node (lf 14698537163) (lf 9150566962934502342742) (lf 14698537163) (lf 14698537163)) (node (lf 7449731119) (lf 747674506507878412) (lf 7449731119) (lf 7449731119))) (node (node (lf 117108525670547) (lf 89620666875928) (lf 891813886658396216) (lf 117108525670547)) (node (lf 64325255864371) (lf 6420223628153316507676) (lf 64325255864371) (lf 64325255864371)) (node (lf 8929188018558074372242) (lf 12818186276) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 882786895388770324) (lf 2023543) (lf 2023543))) (node (node (lf 8117414155484147122316) (lf 1135009371618508858) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 136901614297257) (lf 7600923341861002149928) (lf 136901614297257) (lf 136901614297257)) (node (lf 991317) (lf 134153237332016) (lf 991317) (lf 991317)) (node (lf 139104664527037) (lf 91266444738596) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 8117414160427787976742) (lf 9463472261)) (node (lf 31339370061861) (lf 8855301925681393827856) (lf 31339370061861) (lf 31339370061861)) (node (lf 581699) (lf 7600923349557583544374) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 747672310303211528) (lf 7852564549) (lf 7852564549))) (node (node (lf 13892722831) (lf 3162467) (lf 945863679390810160) (lf 13892722831)) (node (lf 91277957943850287122137102) (lf 116553870114840) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15906611341) (lf 891817738707189768) (lf 15906611341) (lf 15906611341)) (node (lf 62129454063665) (lf 6936741460621285212172) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 31337759285257) (lf 136350381572120) (lf 8707773033276978577468) (lf 31337759285257)) (node (lf 64324987297813) (lf 85768349843484) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241820693) (lf 12818645028) (lf 6241820693) (lf 6241820693)) (node (lf 2039929) (lf 882786895388868628) (lf 2039929) (lf 2039929))) (node (node (lf 1269911) (lf 136352529055840) (lf 1269911) (lf 1269911)) (node (lf 94905178124558541550600218) (lf 8855401018067335692328) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029609626) (lf 122608163815484) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105591) (lf 108856349163556) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355901063) (lf 3424565) (lf 1098971775351783466) (lf 13355901063)) (node (lf 11342758024) (lf 9150566924451595370512) (lf 11342758024) (lf 11342758024)) (node (lf 118211393151111) (lf 7896161332227578953792) (lf 118211393151111) (lf 118211393151111)) (node (lf 1108016365720617126) (lf 74773770403848) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 82209907429036952849072136) (lf 3252619) (lf 990907372917112880) (lf 82209907429036952849072136)) (node (lf 26941189333009) (lf 954868679756480536) (lf 26941189333009) (lf 26941189333009)) (node (lf 999912930287337614) (lf 860290892316508172) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7718199347) (lf 76972793659404) (lf 7718199347) (lf 7718199347))) (node (node (lf 12550627467) (lf 92369915904040) (lf 1062957271447371844) (lf 12550627467)) (node (lf 135802102669479) (lf 8855392004271011168284) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206549) (lf 945860936248999974) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056315) (lf 6936804515414115024916) (lf 2056315) (lf 2056315))) (node (node (lf 4362346521) (lf 79171279847440) (lf 4362346521) (lf 4362346521)) (node (lf 68723839311931) (lf 1080959575597154350) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053766869) (lf 108864469598278) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067569) (lf 846777889042399268) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 5033271307) (lf 3408193) (lf 8707746001783609655338) (lf 5033271307)) (node (lf 3288686629) (lf 85768349646872) (lf 3288686629) (lf 3288686629)) (node (lf 581641) (lf 9150548944137946316878) (lf 581641) (lf 581641)) (node (lf 16846250155) (lf 882780300735184904) (lf 16846250155) (lf 16846250155))) (node (node (lf 14161191059) (lf 3473791) (lf 9002893911361545863218) (lf 14161191059)) (node (lf 1466419) (lf 1117009263874179096) (lf 1466419) (lf 1466419)) (node (lf 63228026216531) (lf 882810540257738772) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727329169461) (lf 7305793435686459179020) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 121506572230805) (lf 10939531316) (lf 120953259130960) (lf 121506572230805)) (node (lf 66524816023607) (lf 9297942731852075089960) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108007568553951382) (lf 1062954526829281322) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329366109) (lf 9002902902068126203924) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88255274414891845003001860) (lf 6862945479326081286160) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115557187741) (lf 1116988373153349678) (lf 106115557187741) (lf 106115557187741)) (node (lf 1827031) (lf 129757338239080) (lf 1827031) (lf 1827031)) (node (lf 3293443) (lf 107757508788260) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335435) (lf 3473695) (lf 1099008059235991588) (lf 1335435)) (node (lf 8486322024707295297670) (lf 954842291477315600) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 96716463925156082222497824) (lf 116554675683380) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925283) (lf 74770012209160) (lf 1925283) (lf 1925283))) (node (node (lf 10537279629) (lf 3359067) (lf 101162049536048) (lf 10537279629)) (node (lf 11068316686594471133196) (lf 927837185984806936) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 14698504331) (lf 1080983764853325914) (lf 14698504331) (lf 14698504331)) (node (lf 16175194287) (lf 846753699786424332) (lf 16175194287) (lf 16175194287))) (node (node (lf 116558232961156) (lf 10939170840) (lf 1062950674377605176) (lf 116558232961156)) (node (lf 29140480991253) (lf 8043537106642709839900) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241820755) (lf 122608163455012) (lf 6241820755) (lf 6241820755)) (node (lf 7986798647) (lf 990873288056274964) (lf 7986798647) (lf 7986798647))) (node (node (lf 270351) (lf 105564055797824) (lf 270351) (lf 270351)) (node (lf 136352328261814) (lf 8855301938875533361192) (lf 136352328261814) (lf 136352328261814)) (node (lf 794649) (lf 1004411580500721714) (lf 794649) (lf 794649)) (node (lf 9445872513900345131196) (lf 846770192460890148) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221601413) (lf 3408175) (lf 91266445082662) (lf 13221601413)) (node (lf 57728185999397) (lf 8855364976076177129488) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630403) (lf 8855364996966898057270) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 6936741458422261956616) (lf 15906676933) (lf 15906676933))) (node (node (lf 13892706439) (lf 3285391) (lf 1098986069003108400) (lf 13892706439)) (node (lf 131403384971407) (lf 131948911951896) (lf 131403384971407) (lf 131403384971407)) (node (lf 129757137682572) (lf 1004418174752014344) (lf 129757137682572) (lf 129757137682572)) (node (lf 111225898279995991998988336) (lf 8117333081340843999244) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 84626873552489231146975240) (lf 138546787147800) (lf 1062952873400860732) (lf 84626873552489231146975240)) (node (lf 1499191) (lf 837755299040804892) (lf 1499191) (lf 1499191)) (node (lf 64327672045637) (lf 134153237332004) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306077753) (lf 990873288056373268) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237135) (lf 1135043456478969976) (lf 1237135) (lf 1237135)) (node (lf 103916399583387) (lf 9298140890235679752232) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057755) (lf 909834889686761540) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056439) (lf 120952453464100) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1677860873) (lf 3424567) (lf 8707691958588081111082) (lf 1677860873)) (node (lf 1400875) (lf 1134986279256850448) (lf 1400875) (lf 1400875)) (node (lf 963883583311200390) (lf 963875879816708160) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108807751488355205487820840) (lf 6936804508817045258248) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 720655664502898824) (lf 3187075) (lf 1062970465587003440) (lf 720655664502898824)) (node (lf 62125695688721) (lf 1116998268757737496) (lf 62125695688721) (lf 62125695688721)) (node (lf 6510223439) (lf 122604942589964) (lf 6510223439) (lf 6510223439)) (node (lf 16443662515) (lf 6936804511016068513804) (lf 16443662515) (lf 16443662515))) (node (node (lf 33537050976269) (lf 92369916264488) (lf 9003002007648207601732) (lf 33537050976269)) (node (lf 7010591510958326464662) (lf 8855419025868775440412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364884) (lf 122606687420454) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980599027) (lf 7231970434992514236436) (lf 16980599027) (lf 16980599027))) (node (node (lf 6510092321) (lf 6198808649475800924176) (lf 6510092321) (lf 6510092321)) (node (lf 4094124061) (lf 7822257252446690033710) (lf 4094124061) (lf 4094124061)) (node (lf 139103053766813) (lf 122608834904134) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034785) (lf 101162049536036) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11476770955) (lf 3522881) (lf 93465468338218) (lf 11476770955)) (node (lf 4093992997) (lf 783718697226534936) (lf 4093992997) (lf 4093992997)) (node (lf 5436383241) (lf 1135020364117311566) (lf 5436383241) (lf 5436383241)) (node (lf 8389533805) (lf 8707754990291166740488) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161240211) (lf 107212047581200) (lf 1098976173398556722) (lf 14161240211)) (node (lf 102816619585683) (lf 1117010363385823256) (lf 102816619585683) (lf 102816619585683)) (node (lf 102158438020455122562727954) (lf 122605479264276) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028083) (lf 891789699013197836) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 103914654638229) (lf 864791194952532022) (lf 8707854110164899299410) (lf 103914654638229)) (node (lf 35737953542185) (lf 954855485616848936) (lf 35737953542185) (lf 35737953542185)) (node (lf 712789) (lf 105015708942384) (lf 712789) (lf 712789)) (node (lf 114852675792889672121417788) (lf 1098959680724140052) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 56628540153895) (lf 7895963147455695224848) (lf 56628540153895) (lf 56628540153895)) (node (lf 105565801365660) (lf 954863182198259764) (lf 105565801365660) (lf 105565801365660)) (node (lf 843877) (lf 6272523563778688778248) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 1062957271447273508) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 155659) (lf 3293461) (lf 1098987168514752548) (lf 155659)) (node (lf 96218610196615) (lf 783705503489703952) (lf 96218610196615) (lf 96218610196615)) (node (lf 138551351550108) (lf 1135009369000722484) (lf 138551351550108) (lf 138551351550108)) (node (lf 1892581) (lf 630578719991365640) (lf 1892581) (lf 1892581))) (node (node (lf 13624500363) (lf 3342661) (lf 846774590507466800) (lf 13624500363)) (node (lf 7315218445) (lf 954855485616750616) (lf 7315218445) (lf 7315218445)) (node (lf 663561) (lf 981901273442500692) (lf 663561) (lf 663561)) (node (lf 16175177957) (lf 666609713080860684) (lf 16175177957) (lf 16175177957))) (node (node (lf 46731190542357) (lf 864780748316999696) (lf 846777890384609336) (lf 46731190542357)) (node (lf 1089973376620322978) (lf 1135026961187029016) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 120410819158163) (lf 1062954525352886292) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905641205973) (lf 1062926485121990668) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 121506572181645) (lf 864793393975787578) (lf 121506572181645) (lf 121506572181645)) (node (lf 66524279119897) (lf 7084369471799921393704) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510272537) (lf 122608834625584) (lf 6510272537) (lf 6510272537)) (node (lf 139105067180253) (lf 9003074038853966594068) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 882796790993518630) (lf 2483101701)) (node (lf 57727112241189) (lf 8855256889685120040976) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197728441) (lf 119853210615860) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315726437) (lf 891787497707962376) (lf 7315726437) (lf 7315726437))) (node (node (lf 5301739535) (lf 3318163) (lf 103359462211632) (lf 5301739535)) (node (lf 1433647) (lf 1080959575597105176) (lf 1433647) (lf 1433647)) (node (lf 13624713357) (lf 1135039055815114848) (lf 13624713357) (lf 13624713357)) (node (lf 16040714415) (lf 76972793561100) (lf 16040714415) (lf 16040714415))) (node (node (lf 5838921751) (lf 116553870237720) (lf 882808888037507132) (lf 5838921751)) (node (lf 64325524332597) (lf 7084333436405832597532) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327672045651) (lf 111063492804644) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 6936723450620822208532) (lf 16712130743) (lf 16712130743))) (node (node (lf 778263) (lf 117660831187030) (lf 778263) (lf 778263)) (node (lf 33539064487979) (lf 8855364989270316662824) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608357357895706) (lf 882810542673657912) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056891) (lf 93465468026916) (lf 1056891) (lf 1056891)))) (node (node (node (lf 9597689991) (lf 3309873) (lf 846770192460939306) (lf 9597689991)) (node (lf 57728185999369) (lf 8855391997673941401616) (lf 57728185999369) (lf 57728185999369)) (node (lf 15369674949) (lf 8855301948771138011194) (lf 15369674949) (lf 15369674949)) (node (lf 7047274535) (lf 8707628889501600137224) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175854089) (lf 3482023) (lf 111057654333488) (lf 26939175854089)) (node (lf 1071961176664227982) (lf 100062001020952) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100949364644900102929465414) (lf 105012755988492) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175186156) (lf 828739301008605196) (lf 16175186156) (lf 16175186156))) (node (node (lf 6107389979) (lf 864780749122306076) (lf 1098981670956892220) (lf 6107389979)) (node (lf 93696104730989123407855654) (lf 8855301932278463594524) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206611) (lf 1004403883113906214) (lf 134705007206611) (lf 134705007206611)) (node (lf 141303956283577) (lf 6936777493816350752788) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8191210140627507527822) (lf 819734300642705424) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 9224227824150620029098) (lf 9298239969427482083368) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057749) (lf 1004418178778546244) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023647) (lf 846774590507466788) (lf 2023647) (lf 2023647)))) (node (node (node (lf 756683911430455428) (lf 3391803) (lf 8117414162626811232298) (lf 756683911430455428)) (node (lf 129205167055019) (lf 783712100156669976) (lf 129205167055019) (lf 129205167055019)) (node (lf 581701) (lf 7896161339924160348238) (lf 581701) (lf 581701)) (node (lf 16040960235) (lf 7305757404690416893960) (lf 16040960235) (lf 16040960235))) (node (node (lf 1204243) (lf 3441021) (lf 6936804531906789441586) (lf 1204243)) (node (lf 7583834161) (lf 1080977167783411736) (lf 7583834161) (lf 7583834161)) (node (lf 62127843434513) (lf 860278798225293332) (lf 62127843434513) (lf 62127843434513)) (node (lf 16309182643) (lf 9002839847275296391180) (lf 16309182643) (lf 16309182643))) (node (node (lf 85837127537679366701088780) (lf 95668451147822) (lf 1098987168514834502) (lf 85837127537679366701088780)) (node (lf 1515577) (lf 783718697629237288) (lf 1515577) (lf 1515577)) (node (lf 7986667603) (lf 860285396771553322) (lf 7986667603) (lf 7986667603)) (node (lf 16846315707) (lf 882786896194338836) (lf 16846315707) (lf 16846315707))) (node (node (lf 303139) (lf 8043483056850111528976) (lf 303139) (lf 303139)) (node (lf 4362575901) (lf 9150449847353957941294) (lf 4362575901) (lf 4362575901)) (node (lf 1135028616763703452) (lf 1062960575552520266) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050865) (lf 909830483788398628) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 134148203872292) (lf 1204357)) (node (lf 127004935774343) (lf 783705506442493968) (lf 127004935774343) (lf 127004935774343)) (node (lf 516143) (lf 1080969471201902644) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 666607514057605128) (lf 1876131) (lf 1876131))) (node (node (lf 1946296333) (lf 3359055) (lf 1062947375842476080) (lf 1946296333)) (node (lf 4094042125) (lf 1080956277062172696) (lf 4094042125) (lf 4094042125)) (node (lf 12175328519692063694914) (lf 1135023662652194900) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1957999) (lf 666609717644263436) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840614172431630340) (lf 1116982327450206224) (lf 7305793459875714990136) (lf 83418980840614172431630340)) (node (lf 33538930286643) (lf 1117024657037197336) (lf 33538930286643) (lf 33538930286643)) (node (lf 133605092909203) (lf 122606686879780) (lf 133605092909203) (lf 133605092909203)) (node (lf 1117027414004498644) (lf 801722100888141844) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 8117288054694580748428) (lf 102265520914490) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 66524279021593) (lf 9150404808059149271080) (lf 66524279021593) (lf 66524279021593)) (node (lf 794709) (lf 14966128688) (lf 794709) (lf 794709)) (node (lf 141304224653533) (lf 846767993437601828) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2483200005) (lf 3375401) (lf 6936804525309719674918) (lf 2483200005)) (node (lf 31338833174537) (lf 7600923328666862616592) (lf 31338833174537) (lf 31338833174537)) (node (lf 1153027620231151776) (lf 138546787385396) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852630117) (lf 1062924286098178056) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731956875) (lf 3490145) (lf 1098981670956531760) (lf 9731956875)) (node (lf 91276186993368266130636814) (lf 102258474123288) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15906611397) (lf 105012487553032) (lf 15906611397) (lf 15906611397)) (node (lf 62129722695761) (lf 8707610877302113878028) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14429642887) (lf 10939531288) (lf 891816087292264508) (lf 14429642887)) (node (lf 33538661720085) (lf 864776894657495068) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327135158293) (lf 122609640030244) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 801722100888240148) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319055) (lf 1135026963804553306) (lf 1319055) (lf 1319055)) (node (lf 94902964506261946789871642) (lf 9150539916047970631720) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956933029675210) (lf 122607895380024) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974959) (lf 101158828245028) (lf 974959) (lf 974959)))) (node (node (node (lf 11208351879) (lf 3326259) (lf 990885382684278826) (lf 11208351879)) (node (lf 101716168335497) (lf 8855401004873196158992) (lf 101716168335497) (lf 101716168335497)) (node (lf 6912860231) (lf 927847082797678656) (lf 6912860231) (lf 6912860231)) (node (lf 16577781959) (lf 891787497708060680) (lf 16577781959) (lf 16577781959))) (node (node (lf 44533509398537) (lf 3277173) (lf 6979977264) (lf 44533509398537)) (node (lf 3288719377) (lf 102261024309272) (lf 3288719377) (lf 3288719377)) (node (lf 113813078204559) (lf 105012756086796) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 909804095509233676) (lf 1990771) (lf 1990771))) (node (node (lf 14698127515) (lf 1080953531236483100) (lf 8707755023276515573828) (lf 14698127515)) (node (lf 101717107957911) (lf 8855364982673246896156) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470319253) (lf 1004411579695415334) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905708437688) (lf 801722104512135188) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 4362346525) (lf 954842291477086224) (lf 4362346525) (lf 4362346525)) (node (lf 1548349) (lf 927837185984856110) (lf 1548349) (lf 1548349)) (node (lf 12839492372788973043740) (lf 1098986074036666436) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1827007) (lf 990889780730806308) (lf 1827007) (lf 1827007)))) (node (node (node (lf 92368641532038) (lf 3522875) (lf 7305793452179133595690) (lf 92368641532038)) (node (lf 1053937981793255562) (lf 954848888546885656) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7047094343) (lf 8043744299713359953998) (lf 7047094343) (lf 7047094343)) (node (lf 16040943819) (lf 8707709954294892953608) (lf 16040943819) (lf 16040943819))) (node (node (lf 10134659219) (lf 3359103) (lf 8117414167024857743410) (lf 10134659219)) (node (lf 62125695639569) (lf 981901273039798296) (lf 62125695639569) (lf 62125695639569)) (node (lf 62128917192721) (lf 860285395295158292) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727597867061) (lf 8117414146134136815628) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85837127663781805736230924) (lf 105564055535668) (lf 9003074066341757288518) (lf 85837127663781805736230924)) (node (lf 66524279136309) (lf 783718700582027304) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116066455) (lf 1004411579963850794) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298289549712696230074) (lf 9002893894868871446548) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1400995) (lf 9297861653864642740240) (lf 1400995) (lf 1400995)) (node (lf 8389107765) (lf 954858784957300782) (lf 8389107765) (lf 8389107765)) (node (lf 778327) (lf 1098993770618060882) (lf 778327) (lf 778327)) (node (lf 17248952513) (lf 1062952873400696868) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1335431) (lf 3359007) (lf 1098999263142838308) (lf 1335431)) (node (lf 8486322024707362447522) (lf 819734300642934800) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1564847) (lf 1080977167783411764) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 9002677715489687502856) (lf 1892515) (lf 1892515))) (node (node (lf 10537246859) (lf 3162451) (lf 891813885987192880) (lf 10537246859)) (node (lf 7315365925) (lf 819750793317302296) (lf 7315365925) (lf 7315365925)) (node (lf 15772278987) (lf 1080981565830070358) (lf 15772278987) (lf 15772278987)) (node (lf 16175194347) (lf 765688905285795852) (lf 16175194347) (lf 16175194347))) (node (node (lf 117108525670533) (lf 92369915805720) (lf 891813888269008952) (lf 117108525670533)) (node (lf 33538661834789) (lf 756690502795198492) (lf 33538661834789) (lf 33538661834789)) (node (lf 8929206032956583854226) (lf 14965669924) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147479) (lf 891794094777729044) (lf 8121147479) (lf 8121147479))) (node (node (lf 8117414157133615890572) (lf 927847087293972544) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 136902151184553) (lf 7822284270745919422504) (lf 136902151184553) (lf 136902151184553)) (node (lf 696345) (lf 860290894866645042) (lf 696345) (lf 696345)) (node (lf 139104664395965) (lf 1062940778772611108) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 10000343173) (lf 3440941) (lf 8707709970787567370278) (lf 10000343173)) (node (lf 26940786647049) (lf 9150449830861283524624) (lf 26940786647049) (lf 26940786647049)) (node (lf 614467) (lf 8855301946572114755638) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 747672311913824264) (lf 7852564517) (lf 7852564517))) (node (node (lf 11745222795) (lf 3309923) (lf 990899676335603760) (lf 11745222795)) (node (lf 91277957943849737030778894) (lf 117653515960344) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 129757137682628) (lf 1004411577682149384) (lf 129757137682628) (lf 129757137682628)) (node (lf 111225898279995991999184976) (lf 7231889365801174908940) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1677893641) (lf 136352529055768) (lf 945859281344397372) (lf 1677893641)) (node (lf 93089501971846011145191444) (lf 1080949679992504348) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7852433477) (lf 14966128676) (lf 7852433477) (lf 7852433477)) (node (lf 66528440393785) (lf 909808493555744788) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1269903) (lf 138549404860512) (lf 1269903) (lf 1269903)) (node (lf 103916399648939) (lf 9150548923247225389096) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956382669815962) (lf 1062954528037240892) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105583) (lf 111055640854564) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13356032135) (lf 3506485) (lf 6936777505910978658346) (lf 13356032135)) (node (lf 101166412513416) (lf 9298140877041540218896) (lf 101166412513416) (lf 101166412513416)) (node (lf 127007486173319) (lf 954868680561950784) (lf 127007486173319) (lf 127007486173319)) (node (lf 8121098345) (lf 1062924286098276360) (lf 8121098345) (lf 8121098345))) (node (node (lf 79724190736521) (lf 3375481) (lf 115455700910128) (lf 79724190736521)) (node (lf 62125695688745) (lf 963875879145439256) (lf 62125695688745) (lf 62125695688745)) (node (lf 1071978770998050958) (lf 882810539720867852) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577896691) (lf 1062926485121531916) (lf 16577896691) (lf 16577896691))) (node (node (lf 14698111115) (lf 819747502097350696) (lf 1098986069003206724) (lf 14698111115)) (node (lf 135802102669463) (lf 9298113862040845713436) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470204565) (lf 1004418176765280294) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615707) (lf 828743700665794580) (lf 8389615707) (lf 8389615707))) (node (node (lf 6509830169) (lf 1080943082922508304) (lf 6509830169) (lf 6509830169)) (node (lf 4094124085) (lf 1135002771930906670) (lf 4094124085) (lf 4094124085)) (node (lf 121510733455517) (lf 122608834707526) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067553) (lf 882806686598234148) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 5033517067) (lf 3440961) (lf 891806190077001770) (lf 5033517067)) (node (lf 4094042155) (lf 1080949679992307736) (lf 4094042155) (lf 4094042155)) (node (lf 7047012361) (lf 981897974907617358) (lf 7047012361) (lf 7047012361)) (node (lf 15772246187) (lf 8707745983091911983112) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013723795) (lf 3506559) (lf 8707755013380910923826) (lf 12013723795)) (node (lf 32439284441139) (lf 1135023662652096536) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618214931) (lf 1004411578487455764) (lf 50033618214931) (lf 50033618214931)) (node (lf 112434528969722038816768052) (lf 882782498147827724) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 103914386186381) (lf 131952334995508) (lf 1098999263142838352) (lf 103914386186381)) (node (lf 31339772715033) (lf 819747494782468136) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108007568553853078) (lf 1062972119015325738) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68726792364093) (lf 990873288056635412) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1368103) (lf 7084306408210998558736) (lf 1368103) (lf 1368103)) (node (lf 139101174472891) (lf 9150666020136072118318) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827023) (lf 134153237332072) (lf 1827023) (lf 1827023)) (node (lf 3244301) (lf 945863679390810148) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335443) (lf 3490079) (lf 6936741474914936373286) (lf 1335443)) (node (lf 1384489) (lf 79171280076816) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268288241696) (lf 1080980466318344244) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990851) (lf 801715503818375176) (lf 1990851) (lf 1990851))) (node (node (lf 10537246853) (lf 3490139) (lf 1062950674377408560) (lf 10537246853)) (node (lf 11068532865974057386020) (lf 954858784151683096) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 129206509461643) (lf 1117012562409160794) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943823) (lf 882782497342259212) (lf 16040943823) (lf 16040943823))) (node (node (lf 954848892909928580) (lf 100066497314840) (lf 1098979471933440056) (lf 954848892909928580)) (node (lf 64324987412517) (lf 756690505747988508) (lf 64324987412517) (lf 64324987412517)) (node (lf 5704933445) (lf 107764957872164) (lf 5704933445) (lf 5704933445)) (node (lf 7986667575) (lf 81370840072212) (lf 7986667575) (lf 7986667575))) (node (node (lf 221207) (lf 1080969474624847936) (lf 221207) (lf 221207)) (node (lf 136351858475176) (lf 9150449844055423057960) (lf 136351858475176) (lf 136351858475176)) (node (lf 8120967193) (lf 105015306682418) (lf 8120967193) (lf 8120967193)) (node (lf 9445872513900345000124) (lf 882798990016725028) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13221666949) (lf 3440943) (lf 1062940778772955174) (lf 13221666949)) (node (lf 57727112224777) (lf 9150512881256066826256) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663171) (lf 1080963973644025910) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 7231889363602151653384) (lf 16443547845) (lf 16443547845))) (node (node (lf 13892968591) (lf 3375473) (lf 108857020432432) (lf 13892968591)) (node (lf 131403384938639) (lf 136347495333912) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970471896088716) (lf 1004423672310235144) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 111225898279995991730552880) (lf 765688909446594572) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1269787) (lf 756694358065217564) (lf 1098981670956695612) (lf 1269787)) (node (lf 31339772796967) (lf 8855274910680699322396) (lf 31339772796967) (lf 31339772796967)) (node (lf 51132995510293) (lf 105014500917286) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131065) (lf 81370840170516) (lf 8121131065) (lf 8121131065))) (node (node (lf 1564823) (lf 702640708586242064) (lf 1564823) (lf 1564823)) (node (lf 138001394393259) (lf 1080956277062631464) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555816989) (lf 1004413780731969604) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056431) (lf 6979715108) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2751602697) (lf 3473719) (lf 7231970447087142141994) (lf 2751602697)) (node (lf 3959808043) (lf 9150666003643397701648) (lf 3959808043) (lf 3959808043)) (node (lf 1035941177349128326) (lf 1080969471202164800) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925227) (lf 828737103596027912) (lf 1925227) (lf 1925227))) (node (node (lf 79724123619464) (lf 3219847) (lf 1098999263142838320) (lf 79724123619464)) (node (lf 4362477609) (lf 1135012667535654936) (lf 4362477609) (lf 4362477609)) (node (lf 7583965263) (lf 1062954524816015372) (lf 7583965263) (lf 7583965263)) (node (lf 16577880275) (lf 7231952416195958210572) (lf 16577880275) (lf 16577880275))) (node (node (lf 51129237020685) (lf 1080956280485314600) (lf 1062957271447568452) (lf 51129237020685)) (node (lf 9076653869361651925158) (lf 9298140883638609985564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098995421161226388) (lf 1062954526560845862) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980599019) (lf 846758099175309332) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805813393) (lf 6420169578360718196752) (lf 10805813393) (lf 10805813393)) (node (lf 8389107771) (lf 8855274920576303972398) (lf 8389107771) (lf 8389107771)) (node (lf 16980353237) (lf 1062972120894373958) (lf 16980353237) (lf 16980353237)) (node (lf 8657969249) (lf 1062950674377408548) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13624254603) (lf 3547567) (lf 1062942977796210730) (lf 13624254603)) (node (lf 2885984269) (lf 92362466721816) (lf 2885984269) (lf 2885984269)) (node (lf 860229) (lf 9150666037728258162766) (lf 860229) (lf 860229)) (node (lf 139104396091627) (lf 990866690986868744) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161436819) (lf 734172510832263184) (lf 9003001997752602951730) (lf 14161436819)) (node (lf 133603213631667) (lf 1135024762163740696) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410953392339) (lf 1004418175557320724) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641320661) (lf 8707754992490189996044) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 121506840682645) (lf 963870386754863158) (lf 9003002015344788996178) (lf 121506840682645)) (node (lf 35737953542169) (lf 981877083783725096) (lf 35737953542169) (lf 35737953542169)) (node (lf 8120885333) (lf 105015977410608) (lf 8120885333) (lf 8120885333)) (node (lf 114852565098911132447113276) (lf 8117513229723985657876) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 30239724199943) (lf 756683908678221840) (lf 30239724199943) (lf 30239724199943)) (node (lf 138551351550138) (lf 1080963973643681844) (lf 138551351550138) (lf 138551351550138)) (node (lf 942181) (lf 630578717843881992) (lf 942181) (lf 942181)) (node (lf 3522833) (lf 1098986069003108388) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424537) (lf 1062960569982205988) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 6715398548333900709904) (lf 127005338443943) (lf 127005338443943)) (node (lf 532543) (lf 927847081589604404) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 8117197971152999383048) (lf 1925349) (lf 1925349))) (node (node (lf 7453250302387237781643) (lf 3162443) (lf 882803388063301680) (lf 7453250302387237781643)) (node (lf 4094042149) (lf 963862685005709336) (lf 4094042149) (lf 4094042149)) (node (lf 7047094281) (lf 9298140914424935563348) (lf 7047094281) (lf 7047094281)) (node (lf 16980517101) (lf 6272559594774731063308) (lf 16980517101) (lf 16980517101))) (node (node (lf 46732801155093) (lf 927831143100301328) (lf 846777891995222072) (lf 46732801155093)) (node (lf 1089971177395601554) (lf 131948912312344) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 133604958691475) (lf 1062972117538930708) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104664461525) (lf 9003074034455920082956) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 121508719730837) (lf 927843788759089210) (lf 121508719730837) (lf 121508719730837)) (node (lf 35737953443865) (lf 7600878305864728363048) (lf 35737953443865) (lf 35737953443865)) (node (lf 991319) (lf 12818448432) (lf 991319) (lf 991319)) (node (lf 139105067180221) (lf 765703198936973348) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 91264834207782) (lf 1409392645)) (node (lf 31339370061863) (lf 9150404794865009737744) (lf 31339370061863) (lf 31339370061863)) (node (lf 869299194305118368) (lf 1080983764853276724) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852597349) (lf 74772159692808) (lf 7852597349) (lf 7852597349))) (node (node (lf 5301723147) (lf 3375457) (lf 990895278289027120) (lf 5301723147)) (node (lf 26941189349415) (lf 1116988373152940056) (lf 26941189349415) (lf 26941189349415)) (node (lf 15906611403) (lf 9298276037806919712880) (lf 15906611403) (lf 15906611403)) (node (lf 8855513644349823500462) (lf 1062926485121433612) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12282159251) (lf 116561319460888) (lf 8707746011679214305340) (lf 12282159251)) (node (lf 31339638464533) (lf 7822203199355556839452) (lf 31339638464533) (lf 31339638464533)) (node (lf 51132995624981) (lf 122609103093796) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 765693303735009300) (lf 16577880279) (lf 16577880279))) (node (node (lf 86441664369572614215221262) (lf 1117010366271782998) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 32439015923739) (lf 7896161319033439420456) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733439179) (lf 891817741928415288) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056879) (lf 1062942977795899428) (lf 1056879) (lf 1056879)))) (node (node (node (lf 10134560903) (lf 3162419) (lf 882798990016774186) (lf 10134560903)) (node (lf 89462576903014139050622984) (lf 9150539902853831098384) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14295801989) (lf 9298023806540972556346) (lf 14295801989) (lf 14295801989)) (node (lf 6912794663) (lf 828737101985349640) (lf 6912794663) (lf 6912794663))) (node (node (lf 26939175837705) (lf 3506545) (lf 1062960569982206000) (lf 26939175837705)) (node (lf 8781505959233624260750) (lf 1080963973643681816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465358) (lf 860278797688422412) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663541484) (lf 846753699786522636) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10537361555) (lf 927831143905607708) (lf 9003074060844199149628) (lf 10537361555)) (node (lf 93696104730989123407855638) (lf 9150449837458353291292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330785941) (lf 860290894061338662) (lf 121510330785941) (lf 121510330785941)) (node (lf 140754200477940) (lf 7231925398996240449556) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1318945) (lf 837748699420622864) (lf 1318945) (lf 1318945)) (node (lf 9224227824150620029082) (lf 819750793317351470) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555767837) (lf 990899682979577924) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023615) (lf 882803388063301668) (lf 2023615) (lf 2023615)))) (node (node (node (lf 79174032212100) (lf 3440955) (lf 846770195413827626) (lf 79174032212100)) (node (lf 129205167022219) (lf 85765396856856) (lf 129205167022219) (lf 129205167022219)) (node (lf 7047012421) (lf 954876377143345230) (lf 7047012421) (lf 7047012421)) (node (lf 16846266603) (lf 846751502105542664) (lf 16846266603) (lf 16846266603))) (node (node (lf 3422724115) (lf 3473789) (lf 828760193340211250) (lf 3422724115)) (node (lf 7583703057) (lf 1117005965339246616) (lf 7583703057) (lf 7583703057)) (node (lf 7584096337) (lf 860280997248581652) (lf 7584096337) (lf 7584096337)) (node (lf 9224480056519836713138) (lf 7231970430594467725324) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85837127663781805736280084) (lf 1116988376039227438) (lf 8707809067571555745862) (lf 85837127663781805736280084)) (node (lf 35737953558581) (lf 7084333443002902364200) (lf 35737953558581) (lf 35737953558581)) (node (lf 5839151127) (lf 860290894329774122) (lf 5839151127) (lf 5839151127)) (node (lf 16846250203) (lf 7748515297854340235284) (lf 16846250203) (lf 16846250203))) (node (node (lf 319523) (lf 702640713149677584) (lf 319523) (lf 319523)) (node (lf 8389140541) (lf 9298023799943902789678) (lf 8389140541) (lf 8389140541)) (node (lf 1826911) (lf 12818645072) (lf 1826911) (lf 1826911)) (node (lf 17249050817) (lf 103359462211620) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 990907372917112868) (lf 1335429)) (node (lf 100617059360903) (lf 8855220860888101011472) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581247) (lf 1116998268757737524) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 666607514862911496) (lf 1925351) (lf 1925351))) (node (node (lf 9887580933094851559428) (lf 3457359) (lf 1098976173398310960) (lf 9887580933094851559428)) (node (lf 7315365937) (lf 1116985074618007576) (lf 7315365937) (lf 7315365937)) (node (lf 12175328513094792527882) (lf 981902372954128470) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211023) (lf 8707529812508821061644) (lf 7584211023) (lf 7584211023))) (node (node (lf 83418980840616371454885892) (lf 1116999919636250640) (lf 882806687403638840) (lf 83418980840616371454885892)) (node (lf 31339638579237) (lf 1135039055815114776) (lf 31339638579237) (lf 31339638579237)) (node (lf 8929206034056162730178) (lf 105014769303588) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135041812513980628) (lf 828743699055018004) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 8117414157133615939732) (lf 1080966176089964602) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288719529) (lf 837761896110571560) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120967253) (lf 129755190755376) (lf 8120967253) (lf 8120967253)) (node (lf 141304224653501) (lf 882796790993436708) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630683653) (lf 3424553) (lf 828753596270444582) (lf 4630683653)) (node (lf 57728185999399) (lf 7822284257551779889168) (lf 57728185999399) (lf 57728185999399)) (node (lf 1153027620231119008) (lf 1135039055815114804) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315693637) (lf 1098953083654012936) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731956871) (lf 3514795) (lf 891820483057057840) (lf 9731956871)) (node (lf 91277957943850287122169894) (lf 105557411659800) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14832672909) (lf 1004393985495842824) (lf 14832672909) (lf 14832672909)) (node (lf 62129722695729) (lf 765688905688498188) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14429905047) (lf 13087014936) (lf 8707755018878469062716) (lf 14429905047)) (node (lf 64325524299813) (lf 927827290380206108) (lf 64325524299813) (lf 64325524299813)) (node (lf 6241820741) (lf 120959097602084) (lf 6241820741) (lf 6241820741)) (node (lf 16577650871) (lf 828743699055116308) (lf 16577650871) (lf 16577650871))) (node (node (lf 1564833) (lf 131952334995552) (lf 1564833) (lf 1564833)) (node (lf 94905178124558541550665770) (lf 9298113868637915480104) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8191345281055680184474) (lf 882810542942093372) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138689183988937637950) (lf 103358119936036) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13355835527) (lf 3375413) (lf 93465468076074) (lf 13355835527)) (node (lf 101166412513416) (lf 9150548910053085855760) (lf 101166412513416) (lf 101166412513416)) (node (lf 5302181895) (lf 8855365002464456196160) (lf 5302181895) (lf 5302181895)) (node (lf 16577781927) (lf 74772159791112) (lf 16577781927) (lf 16577781927))) (node (node (lf 82208726765350394861289480) (lf 3309941) (lf 129749620490288) (lf 82208726765350394861289480)) (node (lf 7583703087) (lf 1116994970222805016) (lf 7583703087) (lf 7583703087)) (node (lf 131405532717199) (lf 860285394758287372) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679251) (lf 76971183046668) (lf 7852679251) (lf 7852679251))) (node (node (lf 12550627475) (lf 1116982328255512604) (lf 9002902928456405270596) (lf 12550627475)) (node (lf 135802102669491) (lf 8043735265026314502172) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007206597) (lf 1004413778718703654) (lf 134705007206597) (lf 134705007206597)) (node (lf 140754200477880) (lf 8707664924895688933396) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 6509830173) (lf 963849490866044944) (lf 6509830173) (lf 6509830173)) (node (lf 4362575931) (lf 954858784151732270) (lf 4362575931) (lf 4362575931)) (node (lf 12839492374438441811996) (lf 1099000917779185732) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445859000902036996286) (lf 97863514603556) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 92368641532036) (lf 3350935) (lf 882798990822244394) (lf 92368641532036)) (node (lf 1053944578863022218) (lf 963856087935844376) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5436399625) (lf 963883576398102606) (lf 5436399625) (lf 5436399625)) (node (lf 16040943787) (lf 7305793433487435923464) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403094675) (lf 3383707) (lf 846774593460338738) (lf 10403094675)) (node (lf 62126769446929) (lf 116554675683352) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728595) (lf 860290892853379092) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 846753702739410956) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 86322065875085) (lf 116559171977268) (lf 990907372917112912) (lf 86322065875085)) (node (lf 35737953558569) (lf 8855220874082240544808) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553951430) (lf 105014769811498) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072701) (lf 891794095449096212) (lf 2072701) (lf 2072701))) (node (node (lf 1466531) (lf 6420223621556246741008) (lf 1466531) (lf 1466531)) (node (lf 68723570810909) (lf 9150539919346505515054) (lf 68723570810909) (lf 68723570810909)) (node (lf 778319) (lf 1099000918718709842) (lf 778319) (lf 778319)) (node (lf 1157563659344281792) (lf 1098981670956531748) (lf 1157563659344281792) (lf 1157563659344281792))))) (node (node (node (node (lf 1597575) (lf 3408159) (lf 129749620686884) (lf 1597575)) (node (lf 8486285992611741450374) (lf 864770297587728400) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1581121) (lf 963886874261880884) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 747672307484622856) (lf 1990891) (lf 1990891))) (node (node (lf 86321394720901) (lf 3227987) (lf 101160438923312) (lf 86321394720901)) (node (lf 7315169293) (lf 837765192095219736) (lf 7315169293) (lf 7315169293)) (node (lf 13893197963) (lf 1117010363385905238) (lf 13893197963) (lf 13893197963)) (node (lf 16175194343) (lf 76969035464716) (lf 16175194343) (lf 16175194343))) (node (node (lf 85771907383428) (lf 95668450738200) (lf 990893079265935416) (lf 85771907383428)) (node (lf 33538661834773) (lf 7084306414808068325404) (lf 33538661834773) (lf 33538661834773)) (node (lf 8929206034056095482002) (lf 122607492284452) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 81369229459476) (lf 8121147447) (lf 8121147447))) (node (node (lf 270363) (lf 963875884313002048) (lf 270363) (lf 270363)) (node (lf 105565532897448) (lf 7896071247040891846696) (lf 105565532897448) (lf 105565532897448)) (node (lf 8120868889) (lf 882810542271004722) (lf 8120868889) (lf 8120868889)) (node (lf 139104127525053) (lf 93461709930532) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13221568645) (lf 3457325) (lf 882796793409601574) (lf 13221568645)) (node (lf 57727649128485) (lf 7822347307946563190800) (lf 57727649128485) (lf 57727649128485)) (node (lf 680003) (lf 9150449851752004452406) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 8707610875103090622472) (lf 6778560549) (lf 6778560549))) (node (node (lf 13892706443) (lf 3342691) (lf 107759119401008) (lf 13892706443)) (node (lf 96218744414351) (lf 119852807651352) (lf 96218744414351) (lf 96218744414351)) (node (lf 120959836651660) (lf 1004413776705437704) (lf 120959836651660) (lf 120959836651660)) (node (lf 111225898279995991999184944) (lf 7305676342096147333132) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 3825410069) (lf 138546786885656) (lf 990895278289190972) (lf 3825410069)) (node (lf 93091568025198314593337380) (lf 1134992876326256668) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5704818709) (lf 129755190755364) (lf 5704818709) (lf 5704818709)) (node (lf 66528440295481) (lf 81369229557780) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1564827) (lf 1117024659922944112) (lf 1564827) (lf 1564827)) (node (lf 103916399648923) (lf 981877084186689576) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810525) (lf 891820491177246788) (lf 1810525) (lf 1810525)) (node (lf 2105567) (lf 5369102372) (lf 2105567) (lf 2105567)))) (node (node (node (lf 7305658333200028598407) (lf 3359031) (lf 801734197529428010) (lf 7305658333200028598407)) (node (lf 101166412513416) (lf 1080943082923098128) (lf 101166412513416) (lf 101166412513416)) (node (lf 127008023044231) (lf 8855392024062220468288) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584161833) (lf 1098953083654111240) (lf 7584161833) (lf 7584161833))) (node (node (lf 88520417976457) (lf 3424633) (lf 1098993765584617520) (lf 88520417976457)) (node (lf 35737416622097) (lf 105559559241752) (lf 35737416622097) (lf 35737416622097)) (node (lf 1071978770998018190) (lf 1004411577950584844) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846332147) (lf 1098955282677366796) (lf 16846332147) (lf 16846332147))) (node (node (lf 14698373275) (lf 837761900606865448) (lf 8117513256112264724548) (lf 14698373275)) (node (lf 100617327796375) (lf 963856088607408156) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364932) (lf 1004423674323501094) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389615675) (lf 828743702276407316) (lf 8389615675) (lf 8389615675))) (node (node (lf 4362346513) (lf 1116971880478343184) (lf 4362346513) (lf 4362346513)) (node (lf 33539064504349) (lf 7822239238048180518958) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980353243) (lf 1004418178912763974) (lf 16980353243) (lf 16980353243)) (node (lf 8658067521) (lf 101160438923300) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9597722763) (lf 3473729) (lf 891806191687614506) (lf 9597722763)) (node (lf 3288686605) (lf 1116978477548142616) (lf 3288686605) (lf 3288686605)) (node (lf 663621) (lf 1080977167783559246) (lf 663621) (lf 663621)) (node (lf 9224444023324234301610) (lf 891787498379329544) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161207443) (lf 3539327) (lf 9002902918560800620594) (lf 14161207443)) (node (lf 92487031301390908245950482) (lf 117654187327512) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102157552558725185994768402) (lf 1004413777510744084) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434676543674628493180980) (lf 882782499758440460) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 121508719730843) (lf 138549404860468) (lf 129749620686928) (lf 121508719730843)) (node (lf 66524279136297) (lf 864783491727261736) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798001593970114710) (lf 1098983323848310826) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419772) (lf 81370840432660) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 30239724216359) (lf 7600815242275805528080) (lf 30239724216359) (lf 30239724216359)) (node (lf 139100906021021) (lf 9298239972726016966702) (lf 139100906021021) (lf 139100906021021)) (node (lf 6510321745) (lf 134155384815720) (lf 6510321745) (lf 6510321745)) (node (lf 3375377) (lf 990899676335603748) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597587) (lf 3178789) (lf 8707628905994274553894) (lf 1597587)) (node (lf 26940786663461) (lf 1080943082922737680) (lf 26940786663461) (lf 26940786663461)) (node (lf 96718788228421268288176160) (lf 1135023662652096564) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990819) (lf 828737101985251336) (lf 1990819) (lf 1990819))) (node (node (lf 702640716170477700) (lf 3539291) (lf 1098979471933243440) (lf 702640716170477700)) (node (lf 11068532865974057385996) (lf 963865983540641816) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 8634058124478159274122) (lf 1135026961187078234) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 891789696731217932) (lf 16040943791) (lf 16040943791))) (node (node (lf 116558702747780) (lf 102265520603160) (lf 990893080071340088) (lf 116558702747780)) (node (lf 64324987412501) (lf 8855193845887406506012) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852433491) (lf 122608700391460) (lf 7852433491) (lf 7852433491)) (node (lf 16712130803) (lf 1062930883167944724) (lf 16712130803) (lf 16712130803))) (node (node (lf 221199) (lf 1135012670153392192) (lf 221199) (lf 221199)) (node (lf 1116998273120780456) (lf 9298023796645367906344) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 991257) (lf 122607492726834) (lf 991257) (lf 991257)) (node (lf 9445872513899808129212) (lf 891806189405683748) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1105927) (lf 3457327) (lf 1062940778773151782) (lf 1105927)) (node (lf 31339370061833) (lf 9298086833846011674640) (lf 31339370061833) (lf 31339370061833)) (node (lf 1728707) (lf 1116992771199860790) (lf 1728707) (lf 1728707)) (node (lf 134156258156740) (lf 7305676339897124077576) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 7600842263877932630150) (lf 3408241) (lf 108858631045168) (lf 7600842263877932630150)) (node (lf 855780147877691534) (lf 138546787024920) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 129757137633420) (lf 105012488110088) (lf 129757137633420) (lf 129757137633420)) (node (lf 111225898279994892218925104) (lf 8707628891700623392780) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 3959660571) (lf 89620667072540) (lf 990895279094595644) (lf 3959660571)) (node (lf 30239992635415) (lf 9297996768450533867548) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327672045589) (lf 860285396503117862) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121032761) (lf 1062930883168043028) (lf 8121032761) (lf 8121032761))) (node (node (lf 1826967) (lf 756683904919994384) (lf 1826967) (lf 1826967)) (node (lf 102816351084699) (lf 1116985074618466344) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605909) (lf 107764957970500) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056415) (lf 129749620228132) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2751668233) (lf 3506487) (lf 7305757423382114566186) (lf 2751668233)) (node (lf 3959775243) (lf 9298239956233342550032) (lf 3959775243) (lf 3959775243)) (node (lf 1035945575395639430) (lf 1116998268757999680) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742795) (lf 8117396129536604045320) (lf 7315742795) (lf 7315742795))) (node (node (lf 87970662170764) (lf 3375485) (lf 129749620686896) (lf 87970662170764)) (node (lf 3288670225) (lf 954876376337989656) (lf 3288670225) (lf 3288670225)) (node (lf 5436465169) (lf 1098983321835044876) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 828739302619283468) (lf 16577880243) (lf 16577880243))) (node (node (lf 51131384569877) (lf 1116985077504344104) (lf 1098986069003403332) (lf 51131384569877)) (node (lf 9076653869361651925142) (lf 1080949679992864796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 1098983323579875366) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980599003) (lf 846758100785922068) (lf 16980599003) (lf 16980599003))) (node (node (lf 12953329821) (lf 702640710196887568) (lf 12953329821) (lf 12953329821)) (node (lf 68723570860061) (lf 7600923345159537033262) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832803997) (lf 1098987173548294214) (lf 14832803997) (lf 14832803997)) (node (lf 8657969217) (lf 1098979471933243428) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11476787339) (lf 3178821) (lf 1062942977796407338) (lf 11476787339)) (node (lf 7315218469) (lf 819747494782369816) (lf 7315218469) (lf 7315218469)) (node (lf 565257) (lf 9298239990318203011150) (lf 565257) (lf 565257)) (node (lf 16175177963) (lf 74773770665992) (lf 16175177963) (lf 16175177963))) (node (node (lf 7748434236364146507923) (lf 756694357259911184) (lf 1062947375842918450) (lf 7748434236364146507923)) (node (lf 133602945163411) (lf 119853210615832) (lf 133602945163411) (lf 133602945163411)) (node (lf 133605092925651) (lf 990896931314827284) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664576213) (lf 990868890010124300) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 103914654638221) (lf 100066497658934) (lf 103914654638221) (lf 103914654638221)) (node (lf 66524816023605) (lf 92365419610152) (lf 66524816023605) (lf 66524816023605)) (node (lf 5839167513) (lf 103360468844592) (lf 5839167513) (lf 5839167513)) (node (lf 114852675792886373586534460) (lf 9003001981259928535060) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 88859811120685952419553314) (lf 8855193839290336739344) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1135012671898730652) (lf 1116992771199516724) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942183) (lf 6567671468958578475016) (lf 942183) (lf 942183)) (node (lf 3178773) (lf 108857020432420) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 1106053) (lf 3490073) (lf 6979977252) (lf 1106053)) (node (lf 100616656707719) (lf 6862972500923845558288) (lf 100616656707719) (lf 100616656707719)) (node (lf 516155) (lf 954868679756480564) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 8707493781512778776584) (lf 1990885) (lf 1990885))) (node (node (lf 1155085) (lf 3244363) (lf 97861903990832) (lf 1155085)) (node (lf 3288637453) (lf 981877083783626776) (lf 3288637453) (lf 3288637453)) (node (lf 860169) (lf 1080980466318442580) (lf 860169) (lf 860169)) (node (lf 16980484325) (lf 666609713886167052) (lf 16980484325) (lf 16980484325))) (node (node (lf 46732801187861) (lf 89619862126608) (lf 8707709980683172020280) (lf 46732801187861)) (node (lf 1089973376418857106) (lf 136347495694360) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 133605361377491) (lf 1098983322371915796) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863588) (lf 765693303332306964) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 121508719730829) (lf 954865386523361338) (lf 121508719730829) (lf 121508719730829)) (node (lf 66524816023593) (lf 819747497601056808) (lf 66524816023593) (lf 66524816023593)) (node (lf 712729) (lf 122609640030256) (lf 712729) (lf 712729)) (node (lf 141304224719085) (lf 91262686642212) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 91266444820518) (lf 2483134469)) (node (lf 26940786663433) (lf 8855274904083629555728) (lf 26940786663433) (lf 26940786663433)) (node (lf 1153027620231151800) (lf 131948912312372) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 990866690986508296) (lf 7047258181) (lf 7047258181))) (node (node (lf 5301723143) (lf 3408225) (lf 103361072824368) (lf 5301723143)) (node (lf 25841409253391) (lf 1135002771930857496) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832722061) (lf 14966128703) (lf 14832722061) (lf 14832722061)) (node (lf 1974385) (lf 1098955282677268492) (lf 1974385) (lf 1974385))) (node (node (lf 14429642899) (lf 117658683621400) (lf 9002893916859104002108) (lf 14429642899)) (node (lf 64325255864357) (lf 8855220867485170778140) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135158341) (lf 12818448420) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 8707628896098669903892) (lf 16577880247) (lf 16577880247))) (node (node (lf 1319067) (lf 119857706958938) (lf 1319067) (lf 1319067)) (node (lf 67623924949035) (lf 954855486422417448) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407855819) (lf 1004411580903374904) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007735) (lf 1098971775351734308) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11208302727) (lf 3195187) (lf 891806189405732906) (lf 11208302727)) (node (lf 89464347826477860678582308) (lf 9298113855443775946768) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1026937276495052932) (lf 8043735281518988918842) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 846751500763267080) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361882121) (lf 3539313) (lf 115454224498736) (lf 44531361882121)) (node (lf 3288719401) (lf 1116992771199516696) (lf 3288719401) (lf 3288719401)) (node (lf 100949364644900102929432590) (lf 1004393985764278284) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17181843694) (lf 882782497342357516) (lf 17181843694) (lf 17181843694))) (node (node (lf 10537361547) (lf 981874339434151964) (lf 891820483728162884) (lf 10537361547)) (node (lf 93696104730989123407757334) (lf 9298023790048298139676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470319301) (lf 882810541465698342) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153058410315284664) (lf 7305712375291212873748) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214830105) (lf 864770297587499024) (lf 2214830105) (lf 2214830105)) (node (lf 9224227824150619963546) (lf 837765192095268910) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057693) (lf 122608700686404) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958111) (lf 891810587452260388) (lf 1958111) (lf 1958111)))) (node (node (node (lf 756683911430455428) (lf 3473723) (lf 8707709972986590625834) (lf 756683911430455428)) (node (lf 837765199679471754) (lf 864776894657298456) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 4765294601) (lf 8855392031758801862734) (lf 4765294601) (lf 4765294601)) (node (lf 15906726091) (lf 8117414143935113560072) (lf 15906726091) (lf 15906726091))) (node (node (lf 5570207763) (lf 3506557) (lf 9002839868166017318962) (lf 5570207763)) (node (lf 35737416572945) (lf 1135020364117164056) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510223377) (lf 105013292957716) (lf 6510223377) (lf 6510223377)) (node (lf 2007157) (lf 7305757406889440149516) (lf 2007157) (lf 2007157))) (node (node (lf 85837127663781805736280076) (lf 1116999921649516590) (lf 1062958370959196230) (lf 85837127663781805736280076)) (node (lf 31339772813353) (lf 7600842277067709333544) (lf 31339772813353) (lf 31339772813353)) (node (lf 7986667591) (lf 882810541734133802) (lf 7986667591) (lf 7986667591)) (node (lf 16846250171) (lf 8117450179329202356244) (lf 16846250171) (lf 16846250171))) (node (node (lf 417827) (lf 8855139796094808195088) (lf 417827) (lf 417827)) (node (lf 68723839311901) (lf 8855364992568851546158) (lf 68723839311901) (lf 68723839311901)) (node (lf 794719) (lf 14966128720) (lf 794719) (lf 794719)) (node (lf 17249018097) (lf 990895278289027108) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 120953259130916) (lf 1138823)) (node (lf 127005875364007) (lf 9150368766067990708240) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564859) (lf 1135012667535654964) (lf 1564859) (lf 1564859)) (node (lf 1990887) (lf 6567707497755597504520) (lf 1990887) (lf 1990887))) (node (node (lf 86321394720907) (lf 3490127) (lf 846777889042399280) (lf 86321394720907)) (node (lf 7315267597) (lf 1134999473395925016) (lf 7315267597) (lf 7315267597)) (node (lf 12175328519691862294538) (lf 8855419057754612645974) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584210991) (lf 9002677717688710758412) (lf 7584210991) (lf 7584210991))) (node (node (lf 83418980840616371656237060) (lf 1134996725959720976) (lf 882806689014251576) (lf 83418980840616371656237060)) (node (lf 31339638579221) (lf 1135043453861691416) (lf 31339638579221) (lf 31339638579221)) (node (lf 8043744303020015894674) (lf 122606955348004) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135043461982748884) (lf 846758097832935444) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 8117414157133615939724) (lf 1116994973108994106) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 136902151184567) (lf 8855274917277769089064) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510256153) (lf 129757338239024) (lf 6510256153) (lf 6510256153)) (node (lf 139104664527069) (lf 91264834125860) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630814725) (lf 3375405) (lf 828753597881057318) (lf 4630814725)) (node (lf 57727112241161) (lf 864770299735310352) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 7822257256844736544822) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 747672308155727880) (lf 7315693605) (lf 7315693605))) (node (node (lf 11745239183) (lf 3539297) (lf 107757508788272) (lf 11745239183)) (node (lf 91277957943850287122169870) (lf 113254932578328) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15906414733) (lf 105012487651336) (lf 15906414733) (lf 15906414733)) (node (lf 62129722499121) (lf 6789167508031340363788) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 963870385950048390) (lf 131952334995480) (lf 909830484191166524) (lf 963870385950048390)) (node (lf 64325524299797) (lf 981870486713958428) (lf 64325524299797) (lf 64325524299797)) (node (lf 7852499029) (lf 122610311200804) (lf 7852499029) (lf 7852499029)) (node (lf 9150697582724241866934) (lf 846758097833033748) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1826977) (lf 136350381572192) (lf 1826977) (lf 1826977)) (node (lf 94905178124558541550665754) (lf 963862685677174824) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 1004411581171810364) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105595) (lf 107756703318052) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208417415) (lf 3391797) (lf 1062942977795948586) (lf 11208417415)) (node (lf 12349415590) (lf 981863890047156240) (lf 12349415590) (lf 12349415590)) (node (lf 127008023109831) (lf 9150512907644345892928) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 990866690986606600) (lf 15503777959) (lf 15503777959))) (node (node (lf 82209907429036952849072140) (lf 3342709) (lf 134148203872304) (lf 82209907429036952849072140)) (node (lf 35737416622121) (lf 927847081589604376) (lf 35737416622121) (lf 35737416622121)) (node (lf 1071978770998051014) (lf 860288693293219852) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679219) (lf 990868890009862156) (lf 7852679219) (lf 7852679219))) (node (node (lf 14698111123) (lf 1134996726765027356) (lf 107759119499332) (lf 14698111123)) (node (lf 101717107859607) (lf 954848889352650780) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 105014501179430) (lf 121510330671253) (lf 121510330671253)) (node (lf 140754200461496) (lf 9002812830075578630164) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 2214797329) (lf 981863889643962384) (lf 2214797329) (lf 2214797329)) (node (lf 35738222026781) (lf 95663954493486) (lf 35738222026781) (lf 35738222026781)) (node (lf 14832853205) (lf 1004413780866187334) (lf 14832853205) (lf 14832853205)) (node (lf 8658067577) (lf 1098976173398310948) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1138699) (lf 3375425) (lf 882798992432857130) (lf 1138699)) (node (lf 8633913991695749628042) (lf 981870486713761816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 860231) (lf 8855401038958056620110) (lf 860231) (lf 860231)) (node (lf 16846250187) (lf 882780299124572168) (lf 16846250187) (lf 16846250187))) (node (node (lf 12013707411) (lf 3408255) (lf 9002857882564526833714) (lf 12013707411)) (node (lf 91882494649641645491159056) (lf 1080980466318344216) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 50033618231379) (lf 1004406080929234964) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329300533) (lf 8707709956493916209164) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 103914386186389) (lf 119857706909748) (lf 1098993765584617552) (lf 103914386186389)) (node (lf 35737953558553) (lf 9150368779262130241576) (lf 35737953558553) (lf 35737953558553)) (node (lf 999917328870719638) (lf 122606955855914) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727732019293) (lf 8707754996888236507156) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3557105701) (lf 756683905725431824) (lf 3557105701) (lf 3557105701)) (node (lf 8389107741) (lf 1080959575597514798) (lf 8389107741) (lf 8389107741)) (node (lf 1827035) (lf 122610311299164) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 891820483057057828) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204363) (lf 3440927) (lf 134148204068900) (lf 1204363)) (node (lf 8486322021408760414342) (lf 927820693310439440) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738222010417) (lf 981901273039798324) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925315) (lf 765686706262540296) (lf 1925315) (lf 1925315))) (node (node (lf 9731940485) (lf 3293523) (lf 990893079265738800) (lf 9731940485)) (node (lf 7315365901) (lf 864786790262095896) (lf 7315365901) (lf 7315365901)) (node (lf 15772377291) (lf 1135024762163822678) (lf 15772377291) (lf 15772377291)) (node (lf 16175194319) (lf 828739301008506892) (lf 16175194319) (lf 16175194319))) (node (node (lf 116558702747794) (lf 107214061027352) (lf 101162049732664) (lf 116558702747794)) (node (lf 64325524299827) (lf 7822176177757792567324) (lf 64325524299827) (lf 64325524299827)) (node (lf 1744981) (lf 105015977410596) (lf 1744981) (lf 1744981)) (node (lf 7986896951) (lf 945837291111481364) (lf 7986896951) (lf 7986896951))) (node (node (lf 270359) (lf 981890282822516800) (lf 270359) (lf 270359)) (node (lf 1116998273120780456) (lf 864783493874843688) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 991329) (lf 891817741525762098) (lf 991329) (lf 991329)) (node (lf 9445872513900345131228) (lf 828755793682972708) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 8707745999584586399782) (lf 10000375941)) (node (lf 31338833158153) (lf 927820694518611984) (lf 31338833158153) (lf 31338833158153)) (node (lf 1614019) (lf 927841585239539766) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 765686706665242632) (lf 16443613413) (lf 16443613413))) (node (node (lf 11745222791) (lf 3178857) (lf 1062957271447273520) (lf 11745222791)) (node (lf 131403384971431) (lf 6442876952) (lf 131403384971431) (lf 131403384971431)) (node (lf 129755929673868) (lf 122604673957896) (lf 129755929673868) (lf 129755929673868)) (node (lf 111225344864161882050265136) (lf 765688907835981836) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3825410057) (lf 138549404860440) (lf 103361072988220) (lf 3825410057)) (node (lf 93091568025198314593337364) (lf 7084387479601361141788) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7852433429) (lf 129757338239012) (lf 7852433429) (lf 7852433429)) (node (lf 8121131113) (lf 945837291111579668) (lf 8121131113) (lf 8121131113))) (node (node (lf 1826971) (lf 1135039058432458864) (lf 1826971) (lf 1826971)) (node (lf 138001394393267) (lf 8855419032465845207080) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555817045) (lf 1004411581708681284) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105535) (lf 115454224236580) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1122313) (lf 3408183) (lf 6936804527508742930474) (lf 1122313)) (node (lf 12349415560) (lf 1116971880478933008) (lf 12349415560) (lf 12349415560)) (node (lf 1035945575865442498) (lf 9150539929242110165056) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8121032745) (lf 9002812823478508863496) (lf 8121032745) (lf 8121032745))) (node (node (lf 720655664502898824) (lf 3449251) (lf 120953259130928) (lf 720655664502898824)) (node (lf 62126769446959) (lf 1080969471201902616) (lf 62126769446959) (lf 62126769446959)) (node (lf 8781650092016033906830) (lf 945860934504169484) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 8707664920497642422284) (lf 16443662547) (lf 16443662547))) (node (node (lf 1286173) (lf 963862690173468712) (lf 9002956971651933814852) (lf 1286173)) (node (lf 135801968418983) (lf 981870487116922908) (lf 135801968418983) (lf 135801968418983)) (node (lf 990909030104334484) (lf 105014501376038) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8255135803) (lf 9002839851673342902292) (lf 8255135803) (lf 8255135803))) (node (node (lf 6509830161) (lf 1134986279256260624) (lf 6509830161) (lf 6509830161)) (node (lf 68723570860085) (lf 8855256906177794457646) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832853149) (lf 1004423676470984774) (lf 14832853149) (lf 14832853149)) (node (lf 8658034801) (lf 990893079265738788) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10403029131) (lf 3506497) (lf 8707755008982864412714) (lf 10403029131)) (node (lf 7315267627) (lf 1134992876326060056) (lf 7315267627) (lf 7315267627)) (node (lf 7047094341) (lf 1117005965339394126) (lf 7047094341) (lf 7047094341)) (node (lf 1941613) (lf 891787499989942280) (lf 1941613) (lf 1941613))) (node (node (lf 12013756563) (lf 89619861536784) (lf 1062947375842721842) (lf 12013756563)) (node (lf 92487031319405306755432466) (lf 1080981565829988376) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102158438002440724053245970) (lf 105013293219860) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187076642734132) (lf 8707745985290935238668) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 88521223348365) (lf 837769597188259894) (lf 134148204068944) (lf 88521223348365)) (node (lf 66524279136281) (lf 927833887449972776) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510272597) (lf 105015306240048) (lf 6510272597) (lf 6510272597)) (node (lf 114852675792889672658288700) (lf 1062930883168305172) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 30239321546759) (lf 7822176171160722800656) (lf 30239321546759) (lf 30239321546759)) (node (lf 139101174472861) (lf 864791188308672564) (lf 139101174472861) (lf 139101174472861)) (node (lf 106390194929471084095471648) (lf 630578717038575624) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3457297) (lf 107759119400996) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 828753594659766310) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 1134986279256490000) (lf 31338833174565) (lf 31338833174565)) (node (lf 96718788228421268019740704) (lf 981902372551442484) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8929278100447367282850) (lf 846751500763168776) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1171471) (lf 3244381) (lf 882808885621522480) (lf 1171471)) (node (lf 11068532865973654683660) (lf 981880382318559256) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 14832722117) (lf 9298239996915272777818) (lf 14832722117) (lf 14832722117)) (node (lf 16040911055) (lf 76971182948364) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 105564055535640) (lf 1062950674377801784) (lf 1237015)) (node (lf 33538930286629) (lf 9297915703657241051164) (lf 33538930286629) (lf 33538930286629)) (node (lf 5704933397) (lf 108864469516324) (lf 5704933397) (lf 5704933397)) (node (lf 16712130791) (lf 1098959680723779604) (lf 16712130791) (lf 16712130791))) (node (node (lf 778267) (lf 113260637192270) (lf 778267) (lf 778267)) (node (lf 136352328261800) (lf 7822347321140702724136) (lf 136352328261800) (lf 136352328261800)) (node (lf 1794139) (lf 1062954527366152242) (lf 1794139) (lf 1794139)) (node (lf 9335178535360133824700) (lf 93463857414180) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617319431) (lf 3506479) (lf 801734195516145706) (lf 2617319431)) (node (lf 57728186064937) (lf 8043735258429244735504) (lf 57728186064937) (lf 57728186064937)) (node (lf 1613893) (lf 9150666024534118629430) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 765686708812726280) (lf 1892455) (lf 1892455))) (node (node (lf 1187857) (lf 3441009) (lf 1062958370958917680) (lf 1187857)) (node (lf 1071961176664260774) (lf 864791188308672536) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1695823) (lf 122604674154504) (lf 1695823) (lf 1695823)) (node (lf 140753663541484) (lf 9002776796880513089548) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 6107144219) (lf 819744752848519196) (lf 9003002003250161090620) (lf 6107144219)) (node (lf 65424633258023) (lf 7822284264148849655836) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135043605) (lf 1004400584578973734) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950943288) (lf 1098959680723877908) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1564815) (lf 783705503086870544) (lf 1564815) (lf 1564815)) (node (lf 138001260109979) (lf 1134999473396383784) (lf 138001260109979) (lf 138001260109979)) (node (lf 51133398294557) (lf 122608700489796) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056383) (lf 134148203610148) (lf 2056383) (lf 2056383)))) (node (node (node (lf 92918464454791) (lf 3522871) (lf 7453331375972059414570) (lf 92918464454791)) (node (lf 7181131819) (lf 9298275985030361579536) (lf 7181131819) (lf 7181131819)) (node (lf 8486466157489704943750) (lf 9150666030031676768320) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 828737105206640648) (lf 7315742763) (lf 7315742763))) (node (node (lf 87970662170760) (lf 3391869) (lf 134148204068912) (lf 87970662170760)) (node (lf 7583703081) (lf 963883575726948376) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192783) (lf 105013292859412) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315731) (lf 828739304229896204) (lf 16846315731) (lf 16846315731))) (node (node (lf 51131384569869) (lf 1116999921246863400) (lf 108858631127110) (lf 51131384569869)) (node (lf 9076653869361651826838) (lf 1134992876326617116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653250196) (lf 1099000915765919782) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980598971) (lf 8707709960891962720276) (lf 16980598971) (lf 16980598971))) (node (node (lf 12953329809) (lf 7600761199080276983824) (lf 12953329809) (lf 12953329809)) (node (lf 4362575925) (lf 864786792409727022) (lf 4362575925) (lf 4362575925)) (node (lf 139103053717661) (lf 1099000917913403462) (lf 139103053717661) (lf 139103053717661)) (node (lf 8657838145) (lf 882808885621522468) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13624270987) (lf 3260741) (lf 9003074050948594499626) (lf 13624270987)) (node (lf 4093992973) (lf 864783491727163416) (lf 4093992973) (lf 4093992973)) (node (lf 7046995977) (lf 963886874932985940) (lf 7046995977) (lf 7046995977)) (node (lf 16980484331) (lf 1062924286098538504) (lf 16980484331) (lf 16980484331))) (node (node (lf 1220629) (lf 89619861766160) (lf 1098976173398753330) (lf 1220629)) (node (lf 133603213598867) (lf 1080983764853276696) (lf 133603213598867) (lf 133603213598867)) (node (lf 118211795902611) (lf 1004423673115541524) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028069) (lf 76972793921548) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 121508719763613) (lf 1080963977066709046) (lf 121508719763613) (lf 121508719763613)) (node (lf 31339638497305) (lf 1080956277062271016) (lf 31339638497305) (lf 31339638497305)) (node (lf 794711) (lf 107764957872176) (lf 794711) (lf 794711)) (node (lf 139105067245805) (lf 1062930883168501780) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 88859811084653856798556166) (lf 9150341744470226436112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1135012671898730652) (lf 864793387331960884) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942187) (lf 6936606350433440595976) (lf 942187) (lf 942187)) (node (lf 3227925) (lf 108858631045156) (lf 3227925) (lf 3227925)))))))
set_option maxRecDepth 524288 in
private def p32448 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17cc26744d58be613521adc41106b50d7e208835e86c310441b0450d887a14321e4c40f07910f0e20783c28783103c1e0421783d2085a109c1e9042508660f4821884db07ac136430183da0c02182c1ed0609145621e85148a1f10f4287421183d2084222ec43908b915d62f885748ae717c42b945718be215c21acc41106b10d76208835ca353103c8d4430983da0c22181c1ed06050c1e0f6830684df07ac137445f8872117a22dc43908b5115e21c845688b310e422c4513887a144a2b6c5f10ad915be2f8856e884f10342134429881a10a2212c40d0849498e34b91aa8b6717bc2d945af8bde16ba2d6c5ef0b5916c62f785b0a49b10e49265239887a48e2916c1eb245948560ee9214a39317c48e451e183da47828e8c41123a1498634c86c6a4bf026490b525d81be012c10a480591ae2012160c211042e1924160525b81e2046a92cc2bd016e02bc0314815902a069292bc60f0e0d20b646b882ca4ab00ec08a485991ae2162929c04b038520ae8ff882aa4a30774215524f9006233233dc67b0d02187a15dc7cd0576070a926c0530c9e117a925c0b70166007a924cf39214a05647674ff585ba0b7c5184511887a14427f9c413015e0472408c87b1021058e0b2829702c53c5e3af83c28b2b3c5c7f98f110a4a3fd2223c035088d15ee2ca858d0af62bd255fc6950d26187a46ac8d711a90dd61ba8abf14fe0dc453e4abf87120ddc5c1437587160dd41c38abea48f011c0198062a4831ec43dc87968a231b8c2884b8b97164902922d0b91e7e14a486a451181f61442921c43b0ce6187a1e2c40f078930d60238062971730d41c2836f171530d65cd8373186949065638a8d06da2b628c1d199230613bc64a523f81e2144a91ed2372477011c10b52398bde17c428652378c9a19243e642f583ce0bd2806c28d052e3a5278cc75f07893c5e8068f170a423c62806c53b0a52403291ac7e50851236e21e8510906f236c41b523383b60fd42f0922e878f103c1e35231881e1d7c1e3522f8292063a916c673010609b2915c7cf0dd61dda161c413058548a620681dd0849489e15f8c0d8d421a7430f4bfd9e5a04cc7224aa9a3422aa46068bf707122ff2606c36f06ee3032554d1a115762aa41b88aaca44b1ee43d7874ca447103c36a86d90791488638486d70aad487e31684409103228c44048039146200a90ec6370f221c1a3b5c6050c0e1daa8d6c64f2359486e0838164a4331a3c20582d901420aba90bc0af01b948561fb92138fca10aa908c7d50835483e2f387db09d617da906c1df0855482e3ac87e10f99211621c85f30be2117a070c8d91089036e07081ab01b5482616982e91411481e05880d8a40b03ec28a434588120d12901c349235940b600f91b105fa0d72115c22b046e088481652018be246cc00f8145038547fe4768836a3fb229c405c8e1101508ae7128f8f04563f523acc75b0eb2187a8fdc1df015e037a8fccfb5204a088472651f78cd61a9210ac1e9042946b60f491ac885b10343f4838f085947d6206842ca3e704fc2d144d38be602ec26951f18ec214042d751eb8bce07648f585f723df21dc455c8ad115547b60ef80dea3d7076420f51e9881207d434782b103420d1a8f3c03701d6007a8f2c75702860eba8f1c7010f35478637180fb0609064e05781df01ad06460c881a70325477e31481f0a3bb1a64362474f8ebe1f323a5c74f0f621d2a8edc7e30f2d476604e816d02ee070a8ebc0450086001c8e991d58772070a8e9c17d01aa02728e8c72d025a0d728e7c00f001201928e6c631005a14fc22051cb8a56039c08651c98e5a04b42b851c7821a47164108801917220028e1c6970d8947060d581a905861f041af411d8d320b0a08bc11d0016045a364c6c905120a1c70346c99bee0a3c715406d80f20272035c06d000e01aa361c0eb022903b636187b30d9103ae07680eb038546fe31c9014a37b15ac39744d38d46134a8ddc41305811e862f986a309ad1e7e3cf87af0f41465e0f69196a37317cc26948db91da22ea442c8d91109225604e8887802e0452423c88711a22252414c82911b6211a15ec4130579209e46c8826a36f10dc22351b591521fde46187f6a367049c095801ea36304a4092801e8857103421551af8eba052c2d751ad80a6085a8d5c5ef0922134a8d4c3f103ba10aa8d3c86111da237220ec4050839469607783048e1f017c030801e8e131c3c3038708a347468c1be836506f22e2a8d1d1a3186a0d9c5cd51a386d60e045c151a1a342468c1c1836b157d468e8d08c3506d22b628d0c37d06ca0dec563519fa33a3ab414a904ea33b0a2414382711d79466e74a8fbd05063e528ccc58f0b1a15dc57c511f8d621abc88f519781de1b641825195835206c40c75193835606cc0c7519186920e628c6c1e90c1e0bec10c5189a1ce46248c68fed061a43ba873d0e706460c2c18f8fcea317462c191831f1f7d463e3db87af02920f128c6c311064e3f0a8c4d18921cf439c18b832d1f81439e7ee831321cd462e7d5832d213946267e890e3063644228c3d1870d5e1aac8535187a1521ac48a050fda30e422c35890fca30f1abc3559088a30b012c02781c2a307460c2c6857b1919460e64d85771921460601b811a9ef7146c2968f7a85030a5c14682811d5945fe140828d05263e528bec1d90835) (ReplayFast.packedGroup 6 0x31440988050271030e4068809100a1fc40618138a67f4cfc0a78300a69318dc383532b8d464caa9a3c2bd03720d8299fd1e1267e0c0a9a2c67104d94d0e0cd83b082cb04040e38164a6831d4c3bc533f8dc216ba99ec03300c94cee15e826123614ce640c8064a66f0be49254145828a04440c551e585e647922f5c1230bd54cd60778300a66704b42b945eb8bd6101c38d82f3068a217c475529d8fa64a72998c2c3040608341cd532fa4960b0a996c2f321054cae05d82c29153096c90c88a907614ca60f78faaa64f1c6c1a2532589a648b493441538932054c2d8532380660194990c01102294c7e05b80649efb1bc40838f7ca63b053c0e152278b6206cc8dc51d78f621ecc98a48e991d2059a454c86310711ea633c82e509d61f4c907922711521ea48eb531b806e01b298cc03701394c5e0d985b0a627080415f82bd0f824c4a98ac20105864c4e0dc835ea623193c029845ca61f13ec22e5269817649a2986c099240d4b6e20792daa61700cc40c801ea61306cc06f53078ce646e2982c64b08b94a5e3ae9296a607154c8db527783b249da980c0ef02314bfe30286150e154a9613582670ce64a92718ce7d1c4a088c71852fd883a059c4078876a5f7028c06752f98d1a028c8f552f7a1464bd686682931f694bce8518ecd05223ed2978c5dd0e114bbe34b92bca41b1fac90652ed828a051c38752eb812a4802962c13d25894ba60a28147003d4b9e0a681c2a58b0f74962521383be484a972c14924614b8e0a2811103194b863d887b90f394b7e12d9042a5bb1c943e652db8ec60f1436ec6dd0f994b660ee92d78fd610aa96ac691055d4b4e23d909ea5a3012403252cf8ce209ba966c767078d4b2e1f387d508394b262e387d30bed4b1e09e92c58eaa0ec2961c66904d14b061438eb6a57f1f5495d52bd8fd61b1a95dc41d0ef24ae64658870a56f08041af81b902394ad60a59296a567026c089818aa44f1f6c913920e8feb022c3fa52b1857a0b0c34e826c9107209444147f585ca028412d80cf243247fc3fa52af8b8e1fda93dc7690b651fde0e684eb05ca022c907927b115206743fb80cea55b3a7c75b82711d994aae16a80a12553107494280cea54f1d8c0a682ff07914a960aa85b0902b202c40a48e9902223a2951c1430eae0ec2950c04704294a7e34b80b12386037425491b8a53b489c2fb529b829616c294cc7530b454a5e24885b0a4f7073493d5295892a0212949c49109a54a46058928f81320372946c491251705543b485b08d7b1f042b946b78d7a1e9435b528983964a1e3ee841ca50b1fe443b52838be213ec8d75281815e46ea93fc7df083949f634387050f2d49ee90791fd02cd49e6057926aa4ef1f7c20e91efa3de17da93ac0b124c549ce09e8166918f21e4463527185ba3862937c0311032019a936c5f711562312935c699237549a635191baa4cf1a441584c2995761664614523d919622d2913c779243f232c4535211845e3eea904c099031520660218045038500160028818a3e7069445951eb819e1ae43fd88c6a3d31a5c26a51e3813a477e0078062a3b312243a988d08c633ebc3188fbe8a4f149c79851d791821ae28e9c699057d470643588aea30703ec8bec6e3060d0aee20982baa05b00dc8ec500d882240b27fac00f23ad0b060f482c0971715ec8c148f58826489a479c1e924790b4e16991e88457015c11548f1880a47aa477c1dd24bd23b616d8ff491c30a4c806437586ea2e2a46fc2eb24112366202921091af10bc90f48d18bd247ca461c1ad238122b60f191de914700c48e9489b8fc2478a20fc405083d0abe20582ae8bef179c2fb434788120d1a0fec1e503f907fe0f281fe8563102c15842ab88160aaa246c43309190d0e2048342868310241a043ad880e0eb2159c40b05650ab620582ac83e3078c0f842f783ce0bda43dc40522f9106e202841a8833101420c4441885e110227bc43509ed13d621a84f48b4717a42d144c58bda131243cc87b10f121ae43d886a90bf21ec42f47fb90f61fea0d2c8ad0349203e456880e911f22b4447486d915a226a3fcc8ad0ff1201e4568806904b21b4412484b90da212a002c8a30009225e45188969183230c460488d9186223241ec8c3107920d6461883490a3235c42848cb91c2237a431c8e110c5213e470884e9063238441848b191da22c23f8c8ed0fe122664768898911723b4445486191da218242ac8ed10a922e645c88ca914322e4450489f91a2227a3f9c8d10fe5180646c86008fdf23643f7489391b2224a3d6c8f10f5923ae47a87ac916b23bc3d648b391e61eb2458c8eb0f5918064588600903722d43004819916618020d2c81b0349205e40c81a49027205c0d247f190260692002c7f100091fbe3f780048757101c1d543af880e0eba1d8c4070761130e2f684c2898f17b4263448f8866123a245c433091513e621a84f89ef714d47bd4f17881e3c5a223c437088d48d62069234a47707a491d524383d6490a78cc40f1e3148ce04c9232a47f10f491f52038c9e480a907c1d7241d49960ef9216a40b1b8c90251cd885e47328f2c40723c947c62f791f0823b104c08e51af8bb246ba15fc413057d0b1620982c489af17cc26b426783d6099a135c1eb04d509a60f582688b5717bc2d5449d887612728d2c1ed234913462f984d0899f)) (q (ReplayFast.packedGroup 6 0xbc1b982231aea22b44118881239a00bc1b98223115a0c242078411279e33146f553cf9046220429484409aeb103c208841306620c0418180170c2a1b641378d751ba309c46c84db9a79e208a32fc2f1081e104432f933527f20cc4678465f8612370421a8cd306e6190c11181e5081e10442098301266a0c0c00b8cf10d961854015826f115a359c40e86010cbe19846e484a91b7136f66b38db5854a35fa693c40f082619a49fb4d1f80e21684247437386e6349a21fc28904fa35821b9c43f1a3e0dcc6da8dbd27b936d61b98da91a3e0a1c13d8d609a4f349c1b993e11b6a349c1b993e108ee11946e853dd86e636a468f8cc904fa4f726dec4af09464fd49ee4db59b6a11ac6de4d6d826a042a693c3731b12347c1388da91ad9347e1b993e11a62347c2358d26a8030b2c1708be0a7ff011c99e53dd86e636a49ee8d7f1b1a3584257827b19954f761b98da9050e09c49ee8cc9095e35c29eec2711b52359a6eec7310de536a620784110826369613493dd04cd204e42c88129b371d1c39c8c289b2f18543834cb1881e10349ff8cb11a363654a0083131b964f4c6d64cb1a7c232c469884651a3d32f6078854b11b532c69f08d971b360c3423e8cb11bba36a42328da499634f8465e84651961500e00380110231377612593c89b374ffc9f08d9b1bb9365e9ff93e10636365c6cdc4651b35500668d831b1b294ffe207841108264ff618183010c1e4fee0088218a7f3103c2088dcb198a36526eec40f0822365c6628ddca7ef01e413753f58f7e103c3e4841108264fd430686750432003c13353f5881e104c144827d04d235829f9c673010609ba9f8c66109194fbe3f7881d03e14fb62cd8c8ca7d7160c64d53e98c660c6c0f84a498b12166c52453e7949a27542c18a56a7cb17b405481a4a7c7270c1b889c6a797039418c93caa7c3104420993df8c9e014c10c53dd8c1a003c10c53db809211729e8c795030e0ffa9e7c8810881357639b85370de50c26207841101f61b8c1844d5b98be0ddc6194d45881e104c69d4d3d881e104c9614d098216493c379437386e63422671c18107f1331636c830296e7005c08c481f8fe6207a1b9c3731a7a331418d8d5d0626351418c8ce3081e10341fc83fb03021e445b94d5780762f126a3c411081a0e62662cd57198a11ec6a34d4f8e6e30a269dc07904cd331669d8d5b1a76355c3e481bf0f6e06b42578cc51a9e037436380c90d6228729e5c10b238a22b26adc2891ab54c0e015810b238a07c26a8c0f10231350655b8bf7956a16e455e4bc58c764c0a1b9c3730436103c208840d0606478499a86d91aa2338c6ae852b066200ac31981f1104222e49e8873107322aa46a04373978a34f49e58372978b3424208840d279e0dca5b9cd5b052a33121b9c41106e610345fb8b7308262f129ecc76d02ae0ff29e6c03b236d2f169e68bc486e71044206839506e54f5e31d8446a7ab1b3c37953d38f220fea9e8c40f08220c0c36586d90de635721b9d3d1081a0dcc6a0523f8dae48fa1b9d3d306da0dcc55653d394f60dbc5ba53d19a124f2c69e8411081a4f3e18683951a814f361678d3aa797103c2088303266a1b646718d5d066234229e4c4110826011c10853c787c223629e2c4070eaa22c2954c7dd03aa0bb4954450b8c1e116c28553c383d607a415f450b8a1615d2370c7e70d811b7637086dca7831d543bc53bf8dfa1c1460653bd8f624eee3e086c0a77302640ed818ea76f05543b485aea76b02ac056801ea50b4a1420f53b38e560d8297dc1d709c24bea38dc71b02460d1a9d8c1df27430e4c9d053af85864ac43d991a8a58f0fbc12d92c6a75b171c0b353ab90b221929d4c86311694e9e85e846721691ace35988c10f592eb62e38baca74b08dc7dd53a3a43e1df29d0c7e923e94e7e9cf823f046240529cfcfbd047243729ced39d273e3f641199098a73f090411d8faaa73b391472f82351c39479e03c81eb23cd322e2e085bf191531ee2728c7aa737139426c8b4aa7334e6414a828f1f754e6676882891d454e5e9cb8ec305123a5a9cbc295051e3eaa9cacee1050e3f6a9c9d01521ba0a1c7815391a71a2c1c9c7c58515e94e362c3859d19294e2e2cb858b15e14e062cc9380a71315fc54253878cf21df29c2c12d0ae94e0e2dc8a76a53b1d4c94e53818b2e03e62bf8af881eb03e407a81c295f72c3c2c08afaa6ff00d40345011851e40429bec009001e01a29bdc7eb23b94de6207814903854dde0a483c6802b00440098015001e076c04c870f015a03629bac5dd0136111425e53738f5e1b1a9b8cb0f0b722c029b7c5dd2566051400f536d8fb619e43a985b90ef14c1e135869b260d31de26d8c76a6d7026406d4c7b89b231ea9b4c6a3017613529b3c27b1a214d960a39295816a4a529b1cfad1d8a09ec821532782464c9a951c3cd04b64a8a9b0c17901d54d761d8935d08394d7e1d8935d90c621c29adc07926b319a4135535784d601f403c80dca5cb0fd4972535598ba1364627527f83b249fa9a9d35114ae137463b535189ce136451d534f8bc21e729a6c1491e314d2e36c870aa5f30b740458e94a54b054c0aa92a5078d22a63ab88a8a36b028c0e484e12592033e8da80ce90131f6c0eb92f8841b02dc10682c2900b00c404e40c389f615c2060c13d080e072406181610182) (ReplayFast.packedGroup 6 0x34a2537ca6f1a622bf42e38b029a6316ec2e08b089a5b2bac57685bb14d534a66f78adf0bde2adc55a85b90b6e2af455887010b022aea693cdab1a4e34cc18f8325061a36c46808d9d03021b640778cd9060e0ecc13d8d6e9a4f2b7c6998dab037a17c43e185f3064a0c346808d9d022e465c2a5835f249a37a4691c5611bb1346e05492d49a1b0c9c6994d078be22ba2681c6850d8133f629f85291bea33c666f8de8991f1d5c9d491e498db31b426d8c9298df13646374c6b8be217bc2f98c8d191e137c6354adf8f8e1ed436385f30be22b7c57a8af709be379a1f0c1d90fbe1d4c2dc83e1278e4ae43bb4ced8be216142cb859d15e933ae39885f10b364e32673c04700d13396078851498431624610450f8be217bc2874cdf8dae48e2287c0f10a1d337621e920499ab0cc40f84cc799aa49346634cdb809211625a9cb530b722d3266bc76902aa0f1a668c7d50ea64aea667c1e9049d29be537938314e133362a3844699931f9c3a6474f8fc61d3a524ca4927cd33061d0826c985f200c44b810b0b1213da5f4c04103fd2f4e43183ae978f2f1c18d831d1c152f1e70783311c351efe2ff84f8887f19a421f465f8fce4eec3a2443f876609b2217c26b0c1a08521fec3b3060d0e8e1a48216872f0d2418241fd8e5a4e120fdc823110200bc31a844083ef212c18481f703fa07ec1cb83fd07460c4c18c8cec874718d40178517074636e45e943a38c6a00bc28b83a287fb18d4017851719d6364c19583a39b722fa21cbcbc719a107ee0fe81f710960c240fd8397085e0e8a1cbc635005e103c20683971a8a0e8c9e983fc874718d401785171b7218d40178d7906e50e5e28b8373199a330466780e50632087c0f88823100635b20fdc84b03fa18d401781f70a2e0c2421f8ccd1982039418c81fb19ba0e8c8e2839683f71b3c18c80e506e637cc0fd443f909607dc21f8cdf0abe103c20693d0887f10fc6a28cd71ae110fe6a2843e885f336c67583311b410ff61fe8d030632367a1fec3fd04fa33921fec31904fa358a1cbc40f082210340f8821b07f61c041cb43a38a2e103c208840d021a055c1fe41fd83ee145c42583091b2a334c67881fd1a8a359c1d1827d1b910ff61fe870107310e8e072831906e6337c6e586cf27ea07ea0fecd9506e633c40fe833b1b460c640158dad07462fa43178dc91a4e09e46b343a39b5a365467880e5063200ac28b8411081a207441188211126200c45c810d021605746e283a31b960e6431986cf1bb90e8e07285170a86370436887be83fb0dcc9fa802b063203941b98c2f03f907de42583a303ee10ba2fdc6330d9e07c417a80e1103907f632f881d03e217ec2fc82f5105207f232fc82701c2197a617cd451b7910be66983091b2a33c418c8413085e2f346a28d671b6a0dca0fdc02b0c6607ec0f8442f99e214dc2988dcb199237120fbc3a310960c240fb8cc10a6a0c2466683190c6a00bc1b98db91be607c20fbc1f70a5a07dc29a8cfd199214cc68341f983964bf20fbcd4503ee33946a28d63063207e20fdc40f081a208c4108803117204349ec86f483f3104c2068c07179a0b246b041f783ee0dcc0fd8ceb1b420cc42098d77054a2f320fbc1fb19ce336c0fb81fb1ba107de0728635005e10bc1b981e5081e104c3678db903e230bc0fb81f903ea2f6412e825f0009339e1388ce699b70c6c18c8d0683f7103c2068cdb03f609f41fd87911a0507ee0398373082609f4686831901ca30bc5e68635005e10bc0f281f503f64fba617c40f0822104c617825b17a93436207840d27a6367a66dccdb19be09f46f14cdf881e10349e94cdb84fa12a466bc2711b19311e0748c469993103c20681870f260ff2623c6d109f10e8e42583a319a2311c6a28d64988f311c13e8db291674f944594cc38c6e1c32623cd271aca09c46bd4bd386e607c410e8d7a8747212c1d18bc784f20a4c6648d3d19b50e8e425830917a60c246ca831306e6103c2098c471ace0e8c6da8bc6988f349c1498dc897d30dcc0f8821d04f235146b04bd3881e2fa46238ceb062630041d18bd2988f103c206832b18020f346034be984f214d45e9cd4519c9212e68d847b1a61206e17b884b10352006086880110fe1102590c5a109f11efe2c384f68cbf07f42fe82f48613197c6618309081e1044209840d06024cd418180170c2a1b641378d0d16420fec6948d1b19be14a43df840f0f961edc209840d07f2061c8d78d2d0aba1e5c2548d230b42311c12d8be89643103c30a841304de343469c8d291a36337c29483731a2e0cbc59082a51a212c862078413081a2f345e38bc90aba0f441e78bd30bbe2c8232fc2f10cbe18d431993f88cbf197c6f593cf1aea50149e78deb0cbe35d4660830919ae00bc9f083731be708746654d7586e635d46f993dd043a36229eec331005e4fda6f9d3dd1be535d620784110606339c30a8d7504e23392a03c40f081a0feaa02d3dd19b94fde0f88823110247329f0c33127c207c29eec40f082233129e7cdeb06120bc41b98dc119e200ac9ee93cf27c207c49fac21d1afd4f86366852b01ce207441188211126200c45c84f70216162437953dd86624fe29e7c2f127f137ae2078411266935e60f8821d043e35e26bac40f08264fda32fc40f08224cd432f4cf78e721bca32fc65f1aea11dc67b4d758cbe))) (q (q (ReplayFast.packedGroup 6 0xf40ac8dc70c7613bc01e81591b8e18ec0528133088e32fa038c6cd0dea472a01ec03d02b2371c6fa87bd0f6a17c406c84af095a01c206cc587014900f605285871bea05646e3856519b203643e187b50e8a158c01e8de10f7a17c424f84a100e337bc6f38df10f2e17d43b88c96807b13c46ec80a5007a37bc0388de90ac210c42608de6886317c42f98ceb18e101c605285f10be615046f384c118d21624631403d80e213c46ec8431006a10dc05285f10bde16846f492050836367468081e7063a0394012815b026a04346d587fd0ffe1fbc3f9803d008202346ac80bf0496018a06cc7b50f861d1465f8cd9014a07042f881af1bce03640638a488acb37d42b285371a0115966fa841b0a3a37a22b1c0a50f6a17c43e185ef0e8a158c9f58c908ac717c42f7858927d913ce0248844891719742d0848a89e317c42f98cda82b305642318dd889df4f34680441b8a92143a1f0c5ef0be6020c339849c821f1e4c2f140a7801e0272052c4f109e633c40528adf09e215943a984f30dce17bc087876d0bc616d465387c7038217c40d781b70bca17cc2b085631bb249342778aed15ba1f4c1f080a703120f2c3bb88dd11621a441618a9a814f043c3e387b50962379c35f80a687c31f0c3da84f108361d3456f856509e617bc08780a50eda178c0c283e11b6115962f78afd0aee2baa1f0c3630dce1ef40db84ef15da2ac41f083d715a22b241c79197078913ce27887b50f861c4c3a28d010836143c6f444f1821e2b7c2f885f30aca10dc2a7854d0a8212b4255849f1a0237d43598de919b237c46f084f1086a13cc2b0802500e219743158dd9249a115c22c8d590c7e00f40f280048acb2b7c2bf856489e317c42f784f10d9e37a49028d9c8acb15946fa87c30f6a1d1469880a48acb371c0878adf0a8637a42b08dd902b317c42f9847d08b2012465f40a582b2043c3e387b50be61bdc68080a50b9a17846f386bf014e15945348107155d159626c84db1609029e2f98aed15ba137c57740a58dee34040ac8df1021e16d456f8ca70bca17bc2f985170bb61774581893512722b9c5848a77027e0734399854d0a86371c6f4802d11ae039c2b0856510fa02943f88817114a223405384c70f4a17da053cb090be62b9c3e387b509be1afc58640a5814a029c3f74733821e176c3da87c30e8a2c242f88afa8def043c3da85f10f861bdc2ed855116121d1457d46f795be17bc2878de90dee2c0c2778af28def1ccc087441b95be17c42f78b8b0ded056608781590836176c399c5e1022d05660ac8d008e2737d456f87b50f861d1429b86f795e2160457646b38bde2bf456f87b50f861d146934159821e12ac2588dc719b2106c2ed85e10f2a33f46d8815914d5106e0878de7096207040d785f315ce2c2427080dd13ad043e20d810f0b9b2c242bf8ade8837173420d8db107d634a220dcdef0bde043c53786b3083634cc6c5828704e233646b781810766340418c8d9c8d67362c37b8df10d6635bc1388d328def0a2469946b38cd209b403c8cd9050e34ca2e6cdef0bde043c53785cd1a021acc0c0875719b11ace6f7810f083637d46d8832d1a6517366f7810f1bea106c1988d32883717bc6a0410f9a66106c6808abb0eda37bc56f802b14ca055c1fa810f1a520c646ce86d915b60c1c6f480e30a4a04243ff889f0d6616042e646b39bde106c680810f1a520c646ce8adb1bd2149455d8a6507ea1b6418187330d66358c1c88af08d67106c680810f1a520c646ce8adb1bd232f456f410f957629941fb815708363404015876d1bde2b7c65387bd0f6a37d43cb86330a7a0cc455b810f155a200c3ef88cd0d661c4c37b4a65883634046f785ef19ba37d41988ab7156a16ec5324cdd883634046f78adf1a520c646ce8adb1bd2149466e8cbd997a348a66ec5ef1a5932f66f7841b1a0234a418c8d9d15b637a42f78701155637842d08ced16012b6e2f885ef19b92aae2f885ef0be6115c22c860d001e127220dcabb1bde2b7c2f785f30836045c28b8d3315561e442a585531be237a46e3862f0ac200bc2208dd910fa2b6c4498017002203bc4228d9d0c1a311c24e85a11bc12aae20d8d331bde1ef43da85ef1bea1e5c3ab8cd9006e12a408a8de101e203bc6f48d9d0b420c6c55a47579a1a34ca20dcd33197a367455d818119b20fdc1fa83cb0e660d8c20d831b1aca37d220dc5ef156e2ad45558aad02861d5c3ef81d904f64d7c20d4d65830233643c882951be132f655d83f501de0c1c8be860f1979358e0f78a82997b32f456f4d0d850e362a65ecde90be217cc2b084571bb12aee6f78adf0f7a1ed42f881af036e17bc6d8879b0f3a34a455d8d0d031e00dc2548d331bc20c4c6ce86d901de32f408c8de90e02168457e8d278b022c02686cabb0f7a1ed43cd873315be06f42f881af0f8617cc08b87010a9637a42b08dd9249a2b6c077836108560e6256dc5f30be20454003845895771ef43da879b1a5236c4680832b1a651bd692786f48e67349c3de87b515b61e6c3cb87c30e8e37d46d58def194e343455d8733156e1f64359c6770bca17bc2f98ab5155e16ec53283f50d0a2aac55c87570d1a137c3594adb8f6a1f0c69387471bea37bc2f78d3926e22b6c2dc86eb15692b6e6d587b5035e2af41be91f515b534e65848d31956e1bac5834d279a4e) (ReplayFast.packedGroup 6 0x228439c86f30a2e46da07cc31b064e17f44508349234903662798d21021617f407c88a109e6352c28a80d9064e15042b2856108f636da28ac10b0bfa03e445084f30f6a1f0c3898db70a2a150449c85618f6a1f0c31d85530e9a4d2a28ac10b0bfa2b6c52480f9114200ac11c862903e2208c40180e70a3e35b20dec52b0de5042e2798d4b008e00043e381c1037a1f0c178810b11420d7410b8219043634846c191bb0c520c3428a85650ac2039401581f1103a208c401862b14921b441f08287113d0f861f08dcf086601e42c4462b99be145c6b6458981c2079c30082f70cb633022b0c3e11b9e34846c185f10bde15042878a490b12043c6eb85a11846158460f4589850a36ba28ac8a10f6a1f0c3738d9a821713cc6a5888d1a4216246a5824b008e17c42f78629063200ac6c1823503e22074070810b0d961b445248515001601a22fccbbb09b22e8a2f2c2351b0516266a585cb0a81000631f86430c82121c46b84f31a9600042a085890bfa18ac2e588a08b1318fc3218641090e235c27980010a8203e445085890bf215942a98a688003190c320848711ae000431f8d4b0bca036618c83250bfa0364450462b80020c342f245fd8be217cc53245f98002190432180290a82227c2f2830d063e366443e8dae8b13000419385e489ef00d42c442f5847607c2085c3390692366407282f4800319043218001119a159207cc4f11a96036612580470745000632086430002292466f854714d1000606c80010c82190c2fe863f0be229a408585e501f215042a98c1909db160c60a40f9908a30a427681bd036e03fc073802b0266235c2788d4b111a0ce41a4838f1b3203f417a80f91092200c44b810d09ee055c2c18c1909f31c04201410b94d2036408586430c82106e24388d68217000432086430bfa18fc2788d4b111a092c02383a3067236642f280e905ea2124401810b0052150444f8553248e026408b410b8056042a07cc4370f8e070409988d709e200d46a58daf03d2092c02392a10522007c44f80792375036632086430a2e03642b28cdf01f2292428d869081b31904321851d0a5e14dc52480d90c56150207cc5170c82190c66f8a490a3e146401480d9095a227a000c6410c8603e4014889f0836292400085190a36036425686908003190c320841b1492228407c85e504721504014889f006e17e42fe847b0d22128c3598bc50aca24d446488cf112620940f8800109f2168425680d8883703e42a0841b14d311ec3484a659b32493469f40f98c82190c45081350f861ed43a6873d160e17c407c4a498be217cc6a9924d1ba924e66cd8564926b17e42fe8cf691af17c42f98cb3249a32b2466c6e70f6a1f0c3a28d4e914317c42f98da7249a350a44fc5f10be6331a446c24b247517962f885f30bc921fe03c826a90fb03bc0c091808ac315842fa8dd2908b17c440bc81718422ada40bc5810b362aca287c54b0a1d1ffe023937e8fe70d2418147bd8bde17cc03d849c8f4b1ef45b045cd9946136463e4029805217343d284a10fe600f23d2c7a50b9a00a41f082831a1d1fce23d8d1c8fe3204447547a5807a1e9401447ef802e046a3d2caab08de376a2e6c02907c217343d247bd993e16ec65147a5852a09ec6b945cd807a1c4c2e647578d0a100a2e6c02909420a1c6c040298b9a0a1c01485cd0eae0a546c74757807a12ac23d87568eef03bc08a4757890236fa2e6c0290eae34dc2e684ab1a391d5e1478d12807f190c01f822f03fd043e0c285ef0aa2043a399c66904d91c4e23f846508ee1bde6e984f1196d18ae2a2850e8bcb190c3208d0b249a3482014c0290a8300f467c846b19e613c42428ca8805300a42a0862b0dee1c4c01e87b50f861d1420d85e50b42121c2378cb909e23752389c541005218ac37b841b007a1cdc2f885ef1bda16842cb858519191bde01e848708de32d42788dce8d6717c42f986430c8235349268dce8d2317c42f986430c8235249268db68c571504014803d0f6a17c43e185f30e8a17346dd8dcd0e6e17942d08dc308de158c6db860f08ad17962f885ef1922326c2c18b008b9b11ec01e45cb806616261258ce68acb17c42f98d5f249a377a2b1c5f10bde33922a0c03d090e32ec278846f1bad127e01d84318c7246da06cc5f10be6190c3208d55249a375a014c02901b210c424f44ef8cd21a2224fc087096910c631d93cc81b3337c04381af036e17bc67f8cf5031633ec2d080d90a322d3206cccf519fe337c67d85a10bde057c67784311906171c642879101b23412218ccdf0a3233ea014c02919c20a1c67441598b42311a06cc29519c100a601e855301b20564014827b1a5d00a601e85170aa6152c06c8159005209ec6924029805209ec68e40298cc2189c014844110fa221468f8d2b04e2361a1fec6d901de0c1a0acc47b1ad103662a585530a2e021c01e81af036e17bc06c8d1d1a5e34ac6928627005211042d0887d10fe224c4508c471a2a1b6407783070766063c68c815f0b960fac59740d98aa600f4143847b1b01029636c83fc807b00f40ac8dc6807b036401e80a50f8e1ed42a685470aa637bc6f48d01026632fc2788dd90ac210c425184af1bc21afc6f385a118d510c606c803d0a8e37a405285531a0204cc65f84f11bb215842a68def0be206bc0db8cd90316056c2cc8b5481b3)) (q (ReplayFast.packedGroup 6 0x35b662d82c917dd35ae60582c917a135a6613859915713596551859b17dd358ea008a31059228326afc2db058e2f826aec45b0f6933d667a88ed13f9356635691509a9f354c6a74d558af64e043598c88919b1a8c4664d538d621abc7bf4d4f9eee1ab47ba40d783b6026406b4d4d9a0a01aa6a5d37d04d535263e487c70062018c55592589a871c5409091f29a83011c02283609a7f2bec74f80c51c49029e00380a69a6f402c1888fc89a671ecc3e0874899bf405466f90009a630ecc2b24d2f82e6027244ac0371129343630286031a19233646b8457001e02dc46692b107720af2693c0690f921f1c00788191a4e33ca696c34f042d33de67b8e2108c6388a67bc47119ed34ae1d98361072933de23e8fee99c3338467b901499c31ab46704d298f821ecc3a24d2787724ac2692d0151a47121c7154d21a02a32ec7154d1fa37e1ce480c4d1d877202049584d198f921f1c1828303076a03cc0e14d1580f20af2689c1ab02fa01b415e4d0f87e60c1a67ec7c90f8e060436140d799fa06e406b4d0da3f6037c685c0b10d4934160ef91f4912b060444a4d01802e027267fc5db0f2d33e6708847f1ed133c604c84029983330467c8cf099fb181430187c9199a035c2f980af0d4933ee2318ffe99f30a347f44cf78d5e401a67ac2e105ba2e62679c0af057933c6660901499df0adc1274ced99da33bc1be837b161533be6148389157133b662f8c0b07062b5a675cbc907d62f92674c2e3059a2f8a672cbc105c62e6a670c6b12011337e2328ff899bb0adc3524cd983b6037a666c1a70366035a663c0f3060933062408ca6997f012422d4cbd8d46235a65dc473200132e665c828d05163a9265cce99051e3faa657c6050c0632ba65bcb9d07de2c5265acff908fe38aa659c1db01ad32be15b8215001e09aa656c08104d532a615b8268994f40241468fe4993f08a47c74c9b8f764dca64bc0b72661324630d900c8bf70c6c2fd4c8d8b724a72645c02b279531d69cc939298e31f449c3480989c62022635c1cd275931a63b492a498cf07549554adf8b923df2479d3c911e518fe1658ade8af715ec31f40cf83ae033a287c5bb0a1d0bd631482f489e71494279474f881e1d3a631c40b27c9311e2dd8c8a984b17749594c218bb649f260fc3ef255d22863f591f4825304a4450458987c6162260ac63b19992f160e592ca976f07349644b8b8baa4a5a5a9c5d7256921ee3ef887a969f152c91f4b4d816247a259fc5ef235d2cbe83c82a520712c860d381b301b92c0e142827120c12bee06480cb1bed2b9e23584771fdd2b7e16388fc95b707b40f58abb87f62ad62018ab382920f22038c52b00e12abe9ce8231047e38a2555c0790086011c7fa8a77a562099a08dc0eb023529a6019811894731cb499945d38ba628e2532c7150689292603c8075237528e627d89a4946f1f843a649a5829616ba49cc03500c9141e3b08506926b014422c4929836206a40c545078296141c2eb85ae8a170044093850a91e323c449484dd09d231d2494c8f1146e136c52a49278cd61272478c4e709ca136451c48d78c8e116a466c7c90f8217c40958573119301340e148a1840e0d7a44fc23d04864e923dfc4dd18951ef60ed80ad03851ed644f87b50f7e11cc3de47b5913e1ed4737846b1ce1227e45087bf113e1ef2450c7b51cd9227e3df8485228d1ef63de914e8f7f11e43df489788ca11dc7fe487d90fa1194230917690fb45a423b9162909303940f148458c8607fa401c80306320cc487c48039ef20c6c7a447cb8f960c6c18c8f708f973d1c19890f48f871f0c87f83311e951f0e18d83191f011efe23f846722bd1ef6242846d22911ed63da8e7d08ca39d23dac47708c239da389c3730442087465745f38be602c40e146f3924e24a430f46b38e624e349c74691934a160c4d7466183b20744583465b8cb61984603810115a1198608381031559196e5338b2b020a2cfa320c1cf03a6295a31fd199160e46642be8c94866f0bcc19b462b8d8e094434a82188c031a6c30f40cf85b2028427580cf241d17f63ef88f08bcb19e43e886b88b130b8c94444c78146138c34684c68acb01e413645638f661eec3cb45618fc21d122a0c5ef263914560ed930c8a1f04fc0e6816680e300ac198807089e7039c590443583024c6a20dc04700c90f8636c870683c700ac8e381f083832d4c5a7410f87660d7206ccc67190e138452140298b421efc68f400188de106c2788dd309e200046d78d83050a3482000c4f11b061ac43da87c70d8e352c00080d90c1a17bc6908235038200a42a0889f0a1e043c3de8a491bae373c2d08bb7184a0824125919711420c342fe41c189e2352c69087b50f8e1b1c6c1804701b2183c3e581c103c60c6419285fd11420d24125830307660b020f1c6b10be6304c085c4d9184d03e60c0931880030364308856501f213c400040f98be217bc36686cf149248142fe40019a42078c6a580470aca189406c86130c22183c3068001021613cc0148541113e00cc2b180f90f7a29246e784350c0219846b58079003e038c07783e10bf913ce6908565066200ac3128d83046a07c441088b91ab9042e6a58625103a2324085802b066207c411c88a109ee36dc29f86570de5042e464881d1a96189406c860f0c0615042f2803301f207c40178db70b96) (q (ReplayFast.packedGroup 6 0x32f4660828505120b947af81011379347e0f78cef85ba2872443c7c90f8e40b401b888699830b944f74cbd85be0b944ec4afb8c06043c30286030d4a089622d80b70579043e6da80531979035e3d98cc115f6035c1128cef23ea06a468f8d9b049e181430187c1008e0adc654810f0431364e23b8eda9a9b304c50e84e1184d284e50982e51b45347e3d98d051ba133be6608afb01ae089468f8cef00be366c3028603049e31d415b8ca904320ecc8e8845d1b8933be68f8afb044a366c6778d629a3f035c6a6822500be2bec30286030f661f041278d951b2621fc6d38d1f08ee36f431d874719d1364e12786a3056e116c6d3846b1bb535366608dd101ad352617182e5145934fe17182e51465347e7ed8aab84ee3e5a115c14d0e1d089606b8afb0f6608ac6a68d5f0d46366c6578de11a9208944768d5f015e36fc06e8d1f1186364a115c0d715f633043d98aab0455347e17182df1b852aae01891f51a0a477c451422b99822bec06b80310c1218144768d5f01aa33841158aab19e634742b28d751b26339611f82251f212aae3028caf1b2a369c555863b08ee36f2555cda70f661f043a3863d19ca347c39c8da0845700c43e487c71fb609dc7cb8aab00d1035e57d8cc10c0a180c3d987c101ae08ac8fa81a91a7e09346cd82b7195209ac1d9800f1bd30d7410c4bf397e60b2c52d4a139bd2284c4e0836b1385284e1bb8383142537a65128c2906d2275269fc22b0f66341467a86a30d92378411e8de91a7e27f26f4c23d05ca27ec4fa84df1b7d379e4ff82e5178137869cb8fda8457036c4768d63049a0adc6cd40d795f6330406b82570455276e4ed89bf0202280a6d1cda318522fec1bb8ab89b47368c1c1836b1589368e61f83691615344e17282df13ed2e265c48b7f06d22a2a115c7b323ea34143028ce119ea1a8c4788d951faa38948038d8f1b46230c6898f8f045611fc1d98b8900720cec7e240d795f6095c06b4d639ac60b8c17282cd141133a66748de11ad533a617182cd19d137866f082c906fa2fca6f0cad70706317a674cce9152e0e0c5e44dc7a23e446435691169b872e4426f8b969b830e2c56b4dab809e085a6c9cb9917120d945bf40d799822bec6d588ed01ae364a6d5ce1d1fb212147ea4d9386ea23b46af80af0d46338406f8d93118532d665a901481af1ecc3e087470dfe035c2014ce599ca0b6c16f8c5e9b37366c6d54d0b8c0a180c9328d0b01b92bee57d8dc6908b01044224afb9b862bec6e080610496330430280d501a633846f083931bce18243e487c71a3a33cc0e180792366378a6f0ccc115f6370467080d301aa370c030824b0c0a37846f3c87f1b1e12046d34de18c121f243e38d1d19e6070c03c91b31bc2378e9c0938d160937863d987c10e8a377e37f8cf09bbb400c789831d1f8d36f66de8ff89bb73e7413b90009b8b11bc6e24bf597ea0b2c52e4d2f80ee34ba6e0cafb1b8637046604dd9899a12ca6ebc56507e201b26e9d18306c1370612586050c06374c6e08dd118ea11ac23b8dc50092019401a8dd59b963fe26e8d1cf006234bc6e84dd399c2358c3518dd318ea36fc2358cbf1b89374e68e8dd1a39e1f243e3803111464ce26e7c0450ae9337e6e28c7508ca337c6e5c28f1d35371674e828f200135267c9828f1d2130d60188c351a91360e5458ba90b1e2eea67acd8305ca0b3416f89ec91db33d447682e305ca27ca6e1ccc115f6370c6e286050c06372c3528421016203746e780310c0e1f243e387c100d20e6c00888191af235026e7c421016203740188ce10c0e01a467e80110092134425184a7092218f438185130b2a37365778599190d372e93280311a4f02bc2108d269b8b370c6608afb1abe02bc6e28dc798ea12046df4dc581aa00c4693cce71a4d370e0358afa9b83363c6d18dbf00f20fc44024dbfa0120a3c74f4dbd84ee3e6a6ddcd8d090611d47104d8d9fe211f47124d5f9abe0b8c16682df16c934ae5dd859915152bee57d8d8d1a55367e2398e9c9b1b094430280db1b2a363443f84831b3d36e60aa83c89a572bec6608ce11a56357c2108d0c9a572bec8fd860519822bec0578ce10d46364c6958cf29b6f31d424386c89b4f369c80a4d5f9abe2e641648b6c9b6b014c10a4db39c2a08a47144d2b8f82036c06f8565035234aa6c9c6051b2a17e416d8d8b989a136462d4d2d809e34b257dccc119c22bec6c98d8b0726296c6d7c59d13a5362e6608d9304a233846b186a31b15364e6708cf50842364a57dc6051b5e094457d86051b2a094257dc0cb15f60adc6cf4daf85ba33846c186a31b5e2e8a6d8c703151604145d44daf85ba2eec2708e25090e401a6d5cfa504ea3a926d3c2771f45368e8048d8f051e159474f4da184ee3e9a68ac0b31a292bee57d80cb10fe367e7158d9d84ee385a6cdc28f04ee3a4a6cccbc71c5936568048d8f051e0adc43f8e9e9b27360c35188f10c0638948038d8f08e632bc4668ffc9b1f402413b8f9e9b1b1a8c1288d8b84060adc46b8d219a4209dc7d18f9f090a385a68ec1b31a3a0af26c3c155029610026c1cd8313fa0b1c5064d8385960b745b64d8193a60b2c5514d7b943a0b2c5e84d79876a0c1a6bacd7503724cea6bac7c90f8e1f040e1933706c135ce1708a1c9ae316649c54adf984e2d746438adf194535be55c858f1835) (ReplayFast.packedGroup 6 0x452c31d916a9bbf0b8c5678ad309b611248b04dc39b860b341718a969b872b5c1648aa29b4f165c55b4d759a3a070a698c60b0182035c6f58d3104a135be5828597161535a62cb8ad89a630a241388dc29903160c6404c4b8c16035c143827105122fa405f80c10436180c6258da71bde0a8c3518d69082a0bbc4208843104e22046f9824b197e211475586451df521163d981df0856092c67986030d4632fc9d880af0546086c302862119fa15941f98d310c761c244228517088300bc2204d318c0a18f469884431ade309a6b4c6031bde1a8c30580d701822fa41448271050e312c6d38df3197e33041258cf300c2017c057860b0c1218143e487bb0f8e035403c856523ce1c3c0a681c31aea03cc1e283991ad2377c6984df384a2370e15b8dc29be316642ce8ca09bdf182c06b828904e237bc1438f0309023c026f7c60510fe383c240907c9bd7182c06b827105122fa43028dc310fe036a6d3cc4b0c16035c13882890182180c2cc8da70f66182c5f48d051ad9369e3518257197e093c15b8d79a0fa41dc235907a9897182c06b82870512030430182cd05c637c42cc8da71bde1a8c6bc8cbf189633066f58f029897182c0608be901ae0b341718def072635e41258cf300be02bc35182890c1218143e487c701aa34542b28cc10e1e3024625814d0632136c0e180f321ed35e613882891af137be1c98bde9b4f16646f8860b01ae0a1c138828917d203043e487c70f6637bc0ef842b1be602bc6bc824b1a3a070c7088da69c2703ac0974e118496018430586091a2a46cc9c64df3859a182c06b828704e20a243028df31c1e3c0c3298bf09c1f21fc83d4cfd806e33f2705c4db1895381e04b91b09beb0ef40e14df38d62369c43f907c9be31ecc3e0874d0f66182c5f48d051bdf0b8c2cc8ded8b3a31726d8c0f7038533063e487c723ce353a61ac7c10f661d325f4c0d717d236c430287b31bda1a8c144919d050e358c61a826904d646a41d98009002e3b5c6bd8115198137b606b80c117d2181430186a50512467414382b70c0631d41288cbf1bd73bec2358f009bc304b41af4ddb9bf23ad42398eba908b452c8ad8845206d374601781f09b7b00d420d41ff9d5607fc77d444d94d2112e008806483ff113422581fe9aa73c0c6a98ef6995f3c0c70384731df52fa606080d7195e18146de828904e22fa443f8dc39c8641ec242907c97d31a8c5f48dbd8f6637448e792511009365621391f503ba10026bcc251056e41ec358907c9a3f1eec3d98d0d87ea1e72657c0c101ae0a141448d631a1a1a8c4788cae9a1b09c41448d630d462fa64788be8995f374489c4be9a0f60adc12846458c8a2fa2443c1870ac5152e1008398818303044438caf0a95330618c8e8c995f077c6854b8381ee35e22a5c88701ae152c5c14bc781ea144a5c1cd2b05c629fc46ac599172d221e06080d7051209c45c18887043a08cc65788d50c0a180c43f92a12039221e5c180c101ae09c41448bc70f66077c21586050c06026404b88870d4a21fc058907b0c0a1f243e38b7f08ea41c431d8443023634c25e3c2cd01822e0c06b827105121814443887f16d6139483d48e9827e23a49a04b8f971e39e42318e72971f11f4238914a9707357c06b80c1178e2e0c5c782db03de302a657ce43195e38d25c7c0d70182357c5e38d2b17071a8c138828905c60b7c5c78b97170602bc30487c90f8e024404b8cc103e634740e191b3172b29fc2c18b94998341ec657903a970718143e081a920f632bc2b283b320760d8487b8b8306760e5488c4bc79abe1a8c1388289050a419c6579033043a2f1c2fc9138978f44e45c7c2e31b852e265e38e130632395a46ac0970f66077c2158d271a09221e3d981df0856025c6828d2702d7077c686416982d206540b5480d8dd61f44406880f11aa239c915877d0f4e36523f8c5e70fe231aa060c0d7110e03042a5c21d051246741438caf1d55030667a88ed0f66330468f8db1050a0a248ce8287186a32bc68e8cbd018247d477088c31711030631d82b90f921f1c21081c3023e0d8c3518ba30bda2c744fe87bb151604040608e8d171e045c2a582610aa216bc49384ba9b630a241438da798ea1ac47804d5388ca3bea68fccc10c7623b430386050f6649448d48cbd05124674143826d245a005c1838ed706323a340c284ba998330d465e8289233a0a1c66083b31e0a0c6c76b4cc18c0e1814144919d050e09b4782801706360c1c76b4cbd99822dfa61ac28505120a1c777488781ae347c44388ed112a369c31d8cbd16fe0a241388d53163a33d461a8a8b020233e667c8f7e9aa71b9c1e5860507ee0fc45e18565171e3c9c3aa8db106320eb45e088610f9e344e46e8774997b369c373888711da22541e5860519820a2413882e51b7a32f46a983f30e0a159468981071e4d354e1728cc11402354c4de4dc58b8e2edc90f8c709aa732f40438101038e354c6d089fa9b7b0f2c1fb83f1140215944f887d11e4e1d5418c8775234e0eb26d3c887112a18146de8da716fd36f644388951982221c3028da7851209c4698cda706620c6483f8d312201369e7c18f27063615941d98f4c9b43171c5db91fd02d53656356873e910f23b43d9842b24a206a40d588871b2a347e16f8d1e9b2b23b43d992511b2a2dfc58e8a8b050a0a240808f5e9b2b))))) (q (q (q (ReplayFast.packedGroup 6 0x37267fc68519fd41fe3dd87c105f641fc1b05101825a0d847e381fd08b632fc02680dea1ef13f42b850f58d0a03b2879c7bb0f664d3a1eac13d07aa486a83fc1b1079141ee0ed9290a0f3140424885aaa0e700dc08a506d8cc61a2281dc5dd032140de0f481ed06b54076336887ea0330e3468246018d3e180280bc7c11ffd142e35187c1181a142c387500d86f630a2801c20104a13ffe27e8ffd8ae215b4095845a9fe310f421c856c9f8f07b421e86e30c3d3e9e01880689f230bec1e24f83856e0d827bfc1eb03d233ca794d1b30ae52abe36b870a847b2abc11e939c9b1f3ca46c74ea79d4e0b2c5ef4f7d97920b2c50a4f778d0603b27b8c0bd038537ce1798df29edf3dbc16e82c7141d3dbe5b782cb13fd3da603e826a97cb37ac708827120f12e765f282c9058e2e725f2cbe505b62dc27a6c105162d3ca61448f289a2716646894f478dd21bac55846f18de230a273ece7d11b93ca683d827120113c4e54482c715413b6e78982c71db53c4e5ef82db16d53c162ce8bbc8c57037c056862a9e072a841648ad49dc33b8416d82c7152d3b8653c82c914fd3b6e1648b969daf3b5c16d82c717c53b5e5b782c9173538ce11a821d1c653abe88b911108ca443243ec0e703c5090643e915d08d645320b5c2411d5d03060b580ed01813abe803821d2071327e950925c848308d464f42338482089c1198f909d5709c47214d9ba33a366a753ca2f14170b245054ea5937e0b244e34e8f8296175c2d84e8b8bb24a6a744c3b304d139f638a93c49ceb166452b4d27937e34662cd8a0a919b04044664d138b3a2fc25f4c59b185128265f48d1305b60b1c5044d1397d227b416489f297d30b7417082cb16c92c3683c847f20d92bfe096836095f716645b548cd87da36820b5c68301832fa44668afb02d6030431b8e291add23363d98be915fe077c2158afb02d62ae406086390c062a2c0f782c715461a8c57188cd160a13647084aff95f605ac55c8be9018218dc3dd89d31b020b743518a8b1c522c2c57189d3160a075c27086870fb219dc58683eb0dd616346468e7515de2bfc53985d30b022bda625c2df059a29e20b5c7b317d2344c0ef842b1a4e34141c682cd018218dc7148afb0c0e05ac6148aa5015e3464625416b859a2bec0608e790d0e05aa73cc597154105ae5f48d271a26030431b8e2915f618e430186a302d632fc2cb8d390ca6457423191689a270b9416680c10c6e2fa46938e2915f627544df86a31cae270c38a89c90bda270433b87b313a2137c73e83cb1cf21f5c3d9868b0dd639cc4dd91a91a26271273ec9c913a2137c92889bb1ce639e634389d69ce70fa47394e758b8e2edc1f693a29a4f2bec5f48e7505be0b343d981df0856341453c80af02d6349c01880dc9cef34549584e7595f60b7c17289bc9ce71bac6e24b5197860b7452e4b339ce62d445994e738202040c60d4e718dda04147384b51820a2d42738cf1f050e3a3a737ce6f0d623c6c1438e8a9cdf3a241438f149a271d549e28d12991f10246474a03859a0b945014e57871a388e100824e9bcf0e3c3a34d999f4e09d47534d0b85ba295267ec2df1bcd312e3d981df0856342c67e88030d621f0e3e18c4b1c46405a401c80320163c5418e8fc897132e246cc4e2197820b7452d48cd821e2332677ccef19792bee0608be91c42395c57d4e6d9cda3a5c1388eae9cdb0a1c13a8f969b1b279c1658b2695f72bec7108be90182363472bc6371c5237c2701c2751d3536366c680c10c6e1f043d98be91a0a1d141cd4d8d97d238843d98d05071e37c257dccf50d4601ac5f480c10c72180c47887b51b1a2bec087845b0572001c00793af00da0a1c7018eff08fe3bca710c0c10c6e1f043d987451c42167416f8599177938d602484d09c470c741988fcc9c432fa406086371c4216747118e298f661f041c987469c4b0b341728a0e940b0b341728a049c432fa43d98d05276216740ef842b1c42092c030860b0c121f243e382cd0b322fc40578d1d03864e348d98d1524c930f62cc8c3c9c4338845f4825707261674711c59905ca295a710c16b17d1386e0ed928e97d3030431b87b30f821d145f44def9c362b5a5f4cdef17d235ba70dc2e113a538562cb8b0497d303045f48def1be130fe1c4836f187d384644b90069c1f076c2f94df3a7520eb26f7c0c10c6e1f043d982e31bde1d146f6cded15a937be06086370f661f043a282e31ad316646b44deb912e09c4839846520d9377e43e9152912f225c7f84c8b9916090411a8e249bbb06c41b04d7982422992698c1cd07b249ca660c5b10b56053c46d4c8ba00e08cc73e487b8fbe47bc43d4c4b8f863c6a5f4c6371a511f2e3e58ddc908b3ca41388f1e9087094410088418732095a177c8d70f6907fe16682e30b322f7a06bc12b043103063058be9191637bc3d98d310182341412584150c061a8c65f82a31896035c1438271051202fc10d8cc115c60bbc4208843104e220442281fe9983180c3518cbf19821ac423791609983459c23491749917322c30580d7050e0a243018d311bde1a8c65f8cc09917180c698860b17d203046f786a3197e02bc030805f1896035c13882890436182430287c90f8e03546bc80790aca479c387814d01ea070c07991b30512377c5718af70892459c8b090f31ede459464584770a56) (ReplayFast.packedGroup 6 0x2a941638a8c802b005421e81611e06165c55282c915b1005687a81610a0e1a5c21e8015126224cc5528ae5160e13640608abf0f66077c80c920d1a0a1a4c34a869726ae363c3158061197e092c5978deb095e46dc06e8641276a4a9c20040158f66030428381df203234141b1843d0d6621148d486930d2a1a5c34587c1013219042ee801501ba1c1c46b81b90ae610dc379911f126e247448d91bf1231211621e88450b2e2c22422c7b30a0e483420086b30182058480c83cb087a165c3e786970d162b84550892d12562b0c55b85ed08162afc38a8ccd14de2bf43a9923d24551ace35980c10a0e1a5c21e8099002a036c46b8447108a1c2412046b382c2141c0ef8693087a4d5c35988459ae234e2359c1170e1210f44228d7115da29c40838ab68bd7069c984443d9a261acc16385070b3a17ac0ed843d12be25745de858f223e2eaa21ed0f5018217ac283859d087a23e2348c5570abe1b5c383443d83b61a5c3e080990bba005406e88d7037215cc3208707086e1a4488f4437887a10dc2aa464183b6186c30e911e8bd7167435982c70a0e058406087b311f217ac76b895f12ba34149068abf073633fc4ae895f157e1a543e08401177a0bec2c1914b176517ae87a859d0d261a5c35982c902c219045a284030bd64d543ec8fe510fe0a1c774464181da0304283920d0802077c0b0869326ae00742ce88f90f66406434a86970f761f043158061197e04542c3890d0c8206c42b993811929190632083c91f8e1562486c4ab09622c8432083c91f8e156a00ec01d00364a9c55f48f98b3a166464448b387062dd23eccb031fca09cc7cf4641a4461c1a2f5c3e907de303a2c6c1a92221141e06086410a0e0b2c16689d511ee23e44e98abf0bd627442c68cff139517ae283864105960b344e980c111ee23e455f82c7137a27540b0885313ae1f644dd85eb13a11f664eb87cf0d2e27242f6840b0f661a2c8d492d9138a0f2c4e08d530eaa096c4e187151be517ae3208507059627543e782cd13a61a5c4e485ed018223dc47c8abf058e26f4205816110a61a2c3e081cd0b66271456589c30e2a16342c089cb139a333427e8571139e047c09f8753116516ce2e392c71a3221a4147880f1a61141e0b08641154a2a840608915122e26fc1728aa3157e0b7453c88530a0e163467f8a9a8a0f1a5c54c87d90bda245448b8abf0f661a2c55385b314c607748d492d911422a541e58a911aa60d8c3aa8a930bd61c5454e8c8f0a0e2a7a2d9c1d70d2e2a6427080a3122a245c55f87bb0d160fbc0458bb71b422294453888b101613142878c6b09122a7c09d85b30a022a440838a9a90a73a9416582e1152d1906060896502c2283c2ce86b30596242c4298bf3121a2afc52f869714763dbc3d9868b0c82295c3e98a4513d207748d492d9114228a41e58c291aa60d8c3aa825b144a17ac09082f3149a0eb4283886914a2050c6314a4592ca05842ce86b30596297c52b885317e62f7c2c78a4497bf0b2c52b869726a22f7a68cc3ef258e2fc68d393c097bf0fbc06082cb14ae1904485890d157e2edc4528861258e28a46668c2914a223341478c8c8d6716740b086b2941f259c50789671a320b845ef859b12cd283e16582c90b3628ba4b3c967141e0b845f1496785960b24519496590a605842ce8bf31cea2fc4060896512ce2afc2c78cff17d939d62ce82cb1ce9365637e86e49aa71ecc1c68acb1b29344e4298df0999b05548cc4c5b810e3332565c7b30f820e3417d91f503520d7252acf0704ee3c72429c161059a344a359c59917e11746336826882c31a648be8d53160a354c0b0917d05c62b52285c00f016e4ac219bcc5b05c229520b0d17d0d32354c5828d5322fa2c1c16f8161242a1ecc92883cb2352354c8be86a30d161f5c5708a891a722c2456585ed1cae19e43aa8ac31cfa1dd20b0cd5322fa1a6458291af1aa645f406082df0a1605843d981df08560fcc1e58f7f0d461eec34587c1160e24b45708ab715122b2c3eb8c0d277e17b472b8ac30e2a323c2e88afc82c31ecc8d781df0856142c1f982df079634141b18d5322fa2c1c55b8a7115122bb45658e570dda041c09e8ac3066e0bcc429884d101e21544308a650756065c13a81608a170b7c8d78d5322fa03043d981df08561004583892d1512142c35951af9aa645f434c8b051aa645f417289d09aa745f434c859d235e328266fccdf050e354a8d7d1c50b3a3dfc8be86a10d4603043e089b1181a471c7ff938c8a17395c3d98d051efe1a848fd888d235e142a8e3d17d0b3a32262c98c88a38b0b942ce917d14ad46fe3aa87cf0bd53a3614482871d1946be1308cf2a33b040c5bc51998b9e47c28bec5990d421a8c06087c122fa3dfc2cb8933181a35c47ff93808ba31744280933f0dc945f62cc86990b2e2c2c8bac2e513a945ae13b8f9891870adc4615169a72e4e528b3c7bb0f661e64258879a9e4f0a241388f269c43021c0c94cef83d607a40f69346997b32f416f8cee99fb33f47104b5196a20b7c1728a00a2cb019401a84b69bbf004c22d42418482377a8b1c4af0f69458630786150d49457636c8f18a2a717843428562995b0f0c65683c4a2a305441354cff8dfa1eec3d98cfea29b06e406f514b825a13f41b08db503f9447e04c85dd01b603745908145031600cc9da51118372)) (q (ReplayFast.packedGroup 6 0x43442948f38a3371994344519985d21a3426d86ba97a7065c0ca8bd2999b21cc437885910c233341a2517f8f761ebc360517d8bb61e7a8a8c12d147247246da8dd2a227461c851419985920f3412d87dd0d1e444c1578199033a4d72889c83923fe218c43783b1032a4a1a000c001007944363f386c69edb22840d5811c82bf056c0af8f2e9ec73d8c2328f6c9f6310e48a84b6188d63ec21e8c3d116c143de64c8ca30b822d72826cbbf0b822c6a35bc6550d6d409e768827b20993abe886847b222d27d675789f5221e118488940718c6601c2803cd9b200d33763368cdc8c5b18d43164f0583063c126bcc72521ed32a61bb8d7885eb19b4654402380460bd2745c75d1d1537863968de09b6b193c6da481b87ea4d320f3c1e7103530be0738c2e9b9f01246e7421fa04e087c7dd410f8c92043a8afc223203d4546323861ea29b1cec39e90dea297002c00880689b2b0a046ca5007a336401c8cf827b1da53c1e78385330a6a3cfa8a3d147052a0a0c7cd51479d6609f474d4281850238cc74c827d1d6138ce14a8e32a08f411c8a3846f229d411e23d846322bd05ae0b59046a22300340098068a217012446b510188c611ec23a915e9903320464350e99fd23bb413d9064a1c348b425a50ad8c8e132465f504f808e3c4a755c27b20c1149e7558527248914e68278f3f0a723cc2827c53d0a7642e2823cfb52196088c81250398c92084a640cc8115de2bde2bb8af69903163c6404e2f8fb649b435c4233846638ba5d8c583176140662be8bae99bb192466e4ebd85223af2803d19b04fa467a719c283052e3e625a0c55f0b212ce659c8b409bf32e5c1f18b1a9ab7356c94345f98bf2136c2728ba09ab7231c6ad407380e64fc26d9c2791bf1010613f8e16800b01040024233846638cc6d949579226255c2c189589f1f12b43cb4f6f8c664382316c62d0c4e4052794c6290c5e18d48ad4f138c920852318c6310c6618d485c4f07a17214dc7984f05806e151492d4e2f844239447178e18844308849088f86844308ec11090269e07394411c8e189d574914295853f216138be11d82231c5d2d9e1648b669d4b394c70c827d1c6d39f6866827d209139e682690a704f23eea724ce491ceb3934865847f215d392673a8477090a392273ace5108f242d2718c9c30bd6037c2f986409b4336847288e4b08ca39226d0d3a708e611fc8564585879e368221ec43d0b0a165c5d7422f845e38c269ccd390b2e16645464d399e0a2a22117cd39045e08ec7c74d39a00e088481c4b0d961a38ec72084771c7d2c3658684851a71398615b85809c8713248fb4a9d83da2a72584c6e31611310631781f0968331045a04dbf9b7e0a2478082871b7d37ae7da82951d9932866508dea9c2b3eec826827d21b9382e822827d1f5d381e7d8827d208d37ce6f98d53216a118485e4df3a15e42ec23290ca994345fc82782791f79259665089649bd7410c854827d1f5931061ec8c409b4304f40fc49f59d5e11dc235910a92cb27d44b24d959dde419c13d8fea9b170f8c1e68b3a978f1f043238ffd13991f1e3e487c7178d35c66c584e51c1516466b888f915da1644583441f8fba107a6bac573139117ee07285fa9ab71f7435c45278a4e3cda6a9c46b08ee42b261dcc3b06de2c1269cc47920dd2ce61f183cd167134860488e069a333c5c8a88f18994327d40e881cb14e1156e07d855a98f72edc8e092c498ef31ec63b8ca09a2718dc1f04bd397a62992435c4070e2a0dac17988eb10be21ac67fca65199b066c1d74c9f80ca094264ad1cf04a12f4e5e9885697e32fc49624c8f907a216a644ccbf18c727144e44c6184ae0d3c1284c3f95c209425efd1170e6e446a5decf5121c60c647e84a9d953a007a514c7c90f8e28a492982189767095c5a2c24f083700c420d4b2f81de41ca584c0fb0a252c0e5818b0914660e0c4e34b0986f60df44ea4b03985228541c489c095c300c40324a25944a4f8c1c483771441289651989d506de2892565c4d914791efe3df8a2e9587136450b46bd8d7a2722553c4e509b62b82550c399049d2a7e05880dc953b1f243e380f31b612a6609689c8845705441154a9586ba092c1b04a93935e16644984a7983da03dc3874a67a1f20c4c8054a639fca43a418d913a94af191c22f4a51a2721ab489b4a4d8db20c1202ac0ad00a929163dd87c10a0a36521b8cac506e22b5a51dcc3f1ab528a60278160941f13fc2b849f583b207340e98a6693d327a423d84871cc127a6891847d1cd1275e336826e939f28e44e449cd8c8e115a4afc60312bd0f766308b4307ba310a4e4d381272127167f88f28938706a48a6496595aa071c5a0495f8c0a1a920b0c7c90f761f1c3d9816092bb01dc03a81c2923b1f243e382b7057235d248bc7c90f8e17447b491d4921b27ec26c89f4908b03dc359c3b506011906026845a8c573aac71545818cda09aa283cd2104e20a2483e907708e6390a21ecbbd0afe2eca21bc0810385058691b8218802b10f40b08015086e2c2c1668aa4886f10f40b08437059a39e221bc43d1c2a005621e8161002a3c4c6b88507087a058400a8ee103be1a4c9ab8695193e10dc3d98d05241a1a5c06087c10736440431590f50b0118ae0ef87b30f8246a404c86410bba03740a281b9060e0d822c0c0c1080241fc2c086f2886f) (q (ReplayFast.packedGroup 6 0x1419a8a6a84bf2ac4560814115de0acc5418679000a29ac1f787d103be0d9c0f7829b106620bc41a885923fe218447292c51592097c3f483350ef21e9c1698a9b0856001453583ef0fa219e419a934115d617bc0ef8117150607bc3b6840d075a361c3ba83b30dd10eb60028a6b07de31c419ac5c715d9097e12f8af08567001453583ef0eda4ec457882b3022e2ac43848f47107242ac79f905115920c641d9908c85672bc4558825f8eda1bac3848fbe82831db4002920d0282097c9d88401022e2ac457887090dd63cfc82883b3211a0c647df425f9506097c0f78ab084bf2a0c0a087eb1582048c54d81f51f0e097681c86c6833b07d41a0834303421eac1594141823e048e34c92bc823f2a6c1638a8327621642044c11f0246341c0e1400583ba4854579840715e21fa455893a123ea10b48d4925115060d8c5608ac907960bcc1d88a9b000a0b7447789ca800b4854579840715e207749d08a830fd247d41b1842d158246a4564925107962ac417983b115361d540f7840d075a096412e825f24d22b7439a83af23ca06740cd81950276050457585ef0eea272c0028aef0d320afc9078fa8800b17b417989230fa219e4346842522be47ac45f88c5117602244288859111e4f1419a8341098e1c5c38c86ef00091dd60578cf32376070c3508daa8e6b4854579840715e207749d08a830fd247d41b1842d158246a4564925107962ac417983b115360eb412c926915ba07bc433883511821cd457787d10cf2457c15089cb010e485a39ac40715e22ac43f491a9159207742168ac105e647d41b1886510b24c9c574921515e64e84541925107960ec454d869923760afc0dc91ad05a90eb690a8af3080e2bc40ee93a115061fa48fa8363085a2b048d48ac924a20f2c55882f307622a6c3aa81ef075a219c41a829b0cee19e48e58aee87631d5416381f504b60ec41d687ab10ce20f415646b58c06183c386442589d62bb2203c731242a2bcc0ee8ab10e123d1c1f58407158220e456483f125b22bbc85582e5059a272c92f8a9a880f36b490a8af315620fac7a387310e121f3c0ee842523ea0fc43f58aed15922bbc2f384070eaa19e43ba88e5119623046d88a831cae2a6c34782cd116a1ad439a909c9b630e0416f909c9b5b48545798ab11e8e1cc4384838d150607bc7df82dd058e272c4778a9a90730f5c0d143b187b61d5412d8839033a06841d893ab068d10de133807d086d20e61ed825b0eaa0aac41d883910b2218c9a18346991f323c1a147f5871e1c8c3a641c983921fd26bfce130385359e25a8f750979338e56784db15ad334e78890f106323daa666c3871b810b160f582c497a728e46da8de094d31f9c1c8874c824b10440928db114cb1c8c1ae48d9957e1b02469d14720e23fe413d8ef683ef35fc0fb8dc911a635141478cd291a707dc6e48d7f04ee359a0fbcd7f03ee34f41398d6690ab005c004811483ef36b40fb8d7f1a7a09d46b341f7881e10346698ce303ed21360758a6883cb07440ea89d082bf057c743815d1d8900160f280048e7f1c042b046a995162c740808b7e83470dac17987550f9e1bac42a884d11ba0cd43ba81a310ca09f41d641a38dd61d543e782f306d6215446e87750cee1c54469873f199a2f4c46c8859195229940d1886b0d161aa42cb8ad5160a33fe3f586c097a70dac1798bd290ab21544308cfea50f36d405d906ea45f206c0a4922f031a00dc980527d8e061bec30f4e0988261a843e64dfd9bfa382418d8df6a4f72afc363407b806201ea939c1df084949b62489226a4cf1244259525d8daa1b5c4d252398c7646dc006861e887710ec31b9238a4b7133c26887c1037215d2929c4cf09a21eec98b476582aa49ea3b0c7610eca187a927c6972371493605884d48fdf00243f746c58fc61b12923c03525a1491601d8549236d48fe01992d0a47b00e48db52398cce187a597c181165d01ee03d801ea45701e400f407580ea01ec8dc521f8fca109a247c65d091d21ee0ec887aa43717449f991b8a4231be437f8600a40b104439187cca30b1a64886506f80a64812835c2c705922dd26cccd99050e09c475f4f45a30a0862788cf1106620c6c7a24e3ba0d641bc2398e3aa41f1b743f952058c9e116a8fec7290ae53f161dd93449e233c4418e8fc4a3ef47dc15f46f18dba0c0a374cf09063a3ea236fc6e90de11b6e36f86db0f9947de059826ca3e31b5436987cca3df092c03551e983920fbc0458166a0f31d8483c51d58ebe0f228e5c7e723b902a60549266a38f1c7c38e861ea38b1f9c33d871d0df21d1a8afc68d09c61ae2817c7210e892e663f48d0496db1f843cb49f38df2158216ac7210ae508b64f98b6d13fa0b545cc421fa2be087c11c822d1f0d3dd6333849c9ec7192c3e64d4d897210c425a49f393e60bb416b89ec93e72d9416c89f2939b4c4416186a3139935269e1801f2496011c1614c55843a08c481742c583d20b1250bcd4d09d2136c50b441d83aa1072521cf631ee9013602684ce945b28b41708c54945b290c5164a5b85c2296a521c2e3148531566a48c54a16734fc62f4ddf8c26377a6b9cd7318160b9450a4d7385c635ca29fc60f0c8114e629c90b321b614fc79c51c18a7642c28dfc6030c1a1a228d7c4e32551457e84c915f1f55469e22b804d88ba01348dc519fa166) (ReplayFast.packedGroup 6 0x97c4ea80af03be0b0c8dd819b0eaa1d4c5668b0104c217bc0aa81c3009e037406f8031003e46cc07a857b276e173c578419b9852077c5878b070532066c4778a7483370fac05180af2376096416181f30fa6104c49989310b8e1de447188e711ca037406f8859101e20d40438a490062011c635850f02d20a7c00f819b16020c6419283410a8246c456342998cee19e49bd8b0a84bf0b9458587eb0d8e028e0518b0682c7145c08b853881471a6458586a315ca1eec34587db09be00540b18b0f05320a6c2da85c726e229d40a5929b277212244ea80a3098a224444587fb11764bec35c80870ee6063c12f81dd15b10a660b18b0f002a1a6458586a315ca137c3ed85ed0f761a2c1e5825f15b2179433c88c5117622f4455888f11962edc9b68a7516020fc456693c1278a16d42e182988537058c58780150d322c2c3518ae509be1ecc345829b0cf238ba14dc1cd03b229d49288ad882c7005434c8b0b0d462b9426f868b05360a840b186771c5e075c0ec89d524262b620b1c16314ea0a6c87942a18536058c53a87bb0f6624cc49885b50f3a1e6c31b93bf181a2bc492e85b716010a6e0b18a75002a0f2c1fb825f15b1058e3dd87b3126624c40b185b50b8a16ec5788b0118424efc60687970a0216ac250855482c7073400a869916161a8c57284df0fb61a2c49989311c5e17dc45288a7115e218440588790b122b6414d83cb07e62b346148d31027a0f54141829502c62bc41d5831d0bb64efc809429b8cee1eec3d9879d0baa176c5808af1027e058c0838c2884bf2c1c3518ae50d322c2c26f87bb0d161f7c2f38661080a49fc93b8d5b10ee21bc2da888f04be2c3c9b885c70ede170c53a88b105332bc494d85d309122be42b384c284bf19dc2da89331262158c9df8590838b2aa443d4167960e076c53a85c703be2b641f187df038a02c48dc848909222c0409f87532532227444c881110f223740b38bc5051e1de2122c12d0e5a47441b08201073d089e36680e71a11053e0a785030b5908860758118842728ec58541c986e632ac1138d10835f028c8d740cf873e0d7a044c6991a05001604489cb019e2a0c002805b035d00160678a83156207bc04489cb000a29ac0e48063001e027497c41c98112272c0028a6b019e2a0c01892f8835f033c5418ab103de02244e580cf24e22a0a0cbc1ef1c31033e0678aef032e2bc4886808913962494490819715e2033c57781af15360b2c0028a6b01162bb434b8e2915ba46d457986ff0df22afa0d7d3a1035e0e4c3f4840d0d3247747b686830cfa08148e3861f23e21d1a067c08913960014535808b04422a6c5768c1f09d6033c57981c90425088604489cb000a29ac1108af3183e2bb2110caed032e2bc43f4800514d610344908925044216d42dd8aeb0bde1d7412287970dfe1be460687cd0e42471c24b8cc0848b001453582210b762bac3ae85ef0112272c172808b032e2bc43f4840d1242249433b867f0d0e20248e38add0d461f32110c0891396001453587f707d22ac2109cac90b6a16ec1f98c6915d506763f58426832f1cc42c840898112164208fd06f147102a618e8fbe81134ec4541808904b2077c2068ab101522bcc0f7811f15de0b7c0ce80af19e610b490982c115820fcc008819706023ea20ced3b115062ac40548af303de001453583e9011209640ef8a9b04b62b241f992311e2e48d40a6838f060a2b0430781f504263e2a08fc08904b2483493c83f31536096c56440a995624ec454187e9011209640ef81ef033a2bbc6829279023e10b41b18a9b158207d40d08add015220ec416824504ba08820d0c1df253d06769d88a83156207bc0028a6b07da022412c81df081a19e416f8b9906c60e3c56081a111ca20d41508087033a2a6c0578cf30326011c160419d83ea06720d0cac106c62a0c16f86790fa22ac40028a6b07da0a6c044825903be10349e0877926822b243d3875115d617bc0aa83c905e247843ba8765153607d41a1885b107a02a42488adc833b0b7c33c88e311ba239441691ff106a091405482a100ae2b74043920682831fac68240898112077c216859081130014535840d12422494560814115e61f940448aef241a341455883cb07e60d8c564813d05e60eac432886710b220f49938ae90be206741a28343034207cc7f98a9b03ea2a0c9d8825f05321f3439487250cf61b0214cc68b002a0aba12fc78522fd06760a08af30fca02245778d0506c62b04558920d07e62b24179800514d604f41e583ab10ca21649938ae90be2219c41e840d0e221c5457893b11506067454d869923ba091e3c287cc811305045798ac1000a29ac2c893b115622a0c1f4836705be07bc0cb80890f5619541238a9b24260fcc564813d07562194433882d106a092414c80571c41091e0fa82ad1056091a0cbc7e503be2ac41798197159102260a08af3000a29ac044813d04be2b22044c14115e616449d88a8305be2b040ef8ab106ce001453583e9081a0acc54d80af24260fcc56483ab10ca21641a28343011207cc68e42b38d1e07d464782ac84bf1f940ef819787e610aa0a0c29b02822bbc3e88ac103be0014535840d124224941f7867904be0b7c1668a8315364ec40578af1002a2ac438a836b10721bac1618ac903e620343be88e310b20d1c0cb819b0112059c1158c5a8537)))) (q (q (ReplayFast.packedGroup 6 0x3e9c8a5864f24d2098c2098b2101ba46e493281db073e0dac20183c50f5e169c1a28228848f41bc02480c3250e4c4408791ad24d220d47d38069006604b43278247082647441a385f303be076c8dc86730ae23f1c69c874b0e061e9c6c1434780923e9c59042d3a656235c16142478186104c2788049087220ec0f4928720de4c44327810f235a49a441a812d00d63e9c9be8571068e0b4c1b582df079e077c122839f2306091c6669168879f04b420983cf06ba214412243cf8fbe460a169c34710764c448d6812d106a15c4837806b00923e9c03480352296030c934810f0c9e4a1c06e81db23724a4c25e82d30bc618f46bc9242868f20ec837810f250e21e427880c3107646b441a806b00923e9c8a58069006600d41a3878b20de41ec21c81e9250e193c98891ad025a15c4432855f021e104c59091b924ca222c3d787ed0e96480c56f8403078a0f3c2fb859915dd222e3e685a704511e2e21c80c3107607a4943864f262246b409688350ae221940248069006a00cc087841309e215843c18b40868f20ec943906f021e21e41a347838f161e0c3e6487b8b3a369a43cc4a523710d1e1748439018620ec0f492870c9e4c448d6812d106a15c4432806b009201a401a8033168221643a59203009201a401980350abe0d1c32a87c290cb1b5c42dc637087521660ef842c848f104c27882db18be077c12381c318520ee40f78cb890a31dd4909483b8186012436dd32b11ae0b0c057806a8187030c03542298db6144a061c0c31a7201249be8fa71b6a08a410e48358c961cb49ed424783be13c441d82470c0620d241dc1df0c1a20d654f8cbe848f091c95e8688848f1f94123921284530a1c13a828f045217922a1c2cd162114266b48dec8a03192c39093da88bf1404672850884534d647c282291f450b9e024937e843b117c10e82e688bf3aa411a8e90818713c402488331abe10343f481df00d23e9c9be842b006a2c842c685f308be336c22d88d70e8a1694301860f0f9a1e0438680c30a8520ce3f386c7105f1a5c88542f19e220bc2415c6370e89204e33186650f99202e4058d5e90230b845cb480d92ba3dc2405c8ed002a0ec2404c6830c3d1fee2ee84b48fef1b5c38647f5856a4b9c39945438a86359a21dcc0d0c3e19a48dd43e787ce10ec25285568fdf28cc16d89fe8fbf0d546fa47cf966629cc0838ab88f574ba40ed81c301ba023c8d847a785c6196c737443d9bc60b7c21e43e7894a157a1eec6630cd24a021e8c2db05c62eea1e7c3dd079e2cec1f38c48879f0f3c1e847798c0a365a3bacfc508461f323b9c3410dd303ec8e445ef8bde1ba41b7836918151dbe2c78c928e6b049c2d2471b8e42283a203c0b5080d18b6794862d1ff2188c7fb47198df21bfc30f47178e2e1ac46ac4717a29e1abc8ad47119faa0a2488c46ef8fd21fd2374cab906ca2b5a330d0b31a7e296a2fbc5f71eb214cc7b045f78a6a14dc89345f1a30e29422f7cbfb158a0dec619445f8c961c8422f45e783d6012421c8031245517962f28229046a3e4a2f2d015043a40f22eac72306c1169639085708b131f9c93d457b858604742b3c0c120d9109633484248aab3c6c18a8fcc8a8315047c682291fed150611a821d20690b9e1148ea2859f237c17382d1059e28c2173ca0d05ce2f82287c6cf05ed14262808f8904523f62281c7e30d8d140611a8c54898f3f6439b8fdc88771b5c21d44c5800a2b42261c7b109371f0436344978a3e30ba212c73304d201f41614407893646e2202d18323a10fde8f0908687ab1a5c52b43b1815e0b0a1d7c0b1249d07360e685bb0bed0dae1b58560875b19a42b2436ba4221bfc9054347955a164c6034345a4fa40ba1a1c3cb06860a1465c434391c23ef41488ed286831cb457f4335a11a0c6479f42f199a63fea169c5430dae169428942c186360cb41988f4285670acc18c832b21dd0ace7b083131e9d0abe10082c2855b04844098ca885431704474429f84ce02d490d42618c0a185438641c5a4421c1a0cdc553022d059e2a787ee8147066c5859175053e066c58581670146484c0e240a3814602bc8dd8259058607cc0cd8b0b02ce104c1e582df151a080456382a1242a34141f9826114ea30a41b1824b159a04f41798193075629244328fc510b21f3438d85f115f10a860cd81c516150a7e0cd8b0b02ce1f940e242618796028c05791bb04b20b0c0b392151a0a0fcc53a8c29159a04f4130429b800247c214cc5f125b909861b181f30e220d4456382f307564eac1a1419b82ce02263f1808882cf066c56c816705c227520b3c16714ea097e0578e1a82cf097c0b38b0a84bf066c0e2c2e315b1059e12f8b0f03362b641f38b070b8e02bc33087d304c2059c06d8087038a0a7c14d8b00838b2b641f380a3015e0b0c10085c7038909860cd8ad905b62a320b3c1a9014602bc8dd8259058624cc49886c701da1ec433b829916020a7c63d8acd02ce0984837870f0afe2be42848574853f13649318ae48533171c3e98c8d268213644738ae510da4764269425f961e066c56c83e7160e171c05180af2376096433087d3082624cc4988299159a098417182db16162a3406f870f04be2c0406e8087053703b433b88e885334b1409e8869101e03740438c6a84bf17bc07a93b70eca129c06e419b961e028c20989331262) (ReplayFast.packedGroup 6 0xb0416889690eaa0b640cf87ad11d620f442f9219074a32a216cc09f0d1e02840e782d9081635f46a142d1813e102c0f681eb02aa0f0c1e082d112dd0b060cb82c107de24f2160c1ed03d60b020d1c0670726182c30e870703da006c0f5800d03460d1c08a82c1914e0b120d1c067032e0e4c305861d0e0e059404f81a305b207b40f582b3114e0b0437590aa858307b4996898e856707b400d800d022a0acc37582c1129a24c40808f0e834707b400d81eb001a0e9c48581a30dd6240415988a7022905961f683d702ca24221f6c97325b224f41d4c3ef0751059604f80a103da07ac1eb892f136a073c41c898d02aa229c1e089a9129604ec2f485c107da05921ebc1ed0036003496c8115068e0ea20cbc19700cd0d6e0f681e9071a0d6c1ac87b1035210a20cbc937032e26e42cd89b285a31d4409d85e91a85065e1c9888e80cf027c305861903d618fc03386891941019e1688067032e016c1eb83a8832f27fc47e406785a200340098067013e18fc0f6801903d610240cb809d1022022c1e081a725ad022e4a0808b1201065e0f681eb114e00340098067081225540cb89688813027c0f583db04b638e2168c00d0026019c04f82d103da07ac48788e109ce1024453899104b638fa204c90f003207ac006809d129e022c40843d783da07ac1f783db12aa229c49d43a783da07ac47f83d707da240445388fa85a326cc168897103da07ac1eb83ed1316229c4a442d192b2027c48382d113660e9c4d683a98032003496c809d12450e9e30586190d4e19e434490a885d70bac1e983e912810bae4b483d912790b16162896907b625d2162c3eb07a62642156c7b3035647d204fc7a3013e0b147bf8905055a13845198908858b027c17587a3058a07b40f481eb1efe4f0c8e982bd11fa1a2c3dd8909036606ac1e483a7274223dc2cd890a874f24040f5890303b20b8c1e690491f6a09f46ad42c585d61e8c0f681e903d64f0c8e982bd0f821eec0d98cef07920e9c4ad895512a60b144a843a783d202fc490825085db2fa448c42c585e60b9484342ad858a07a40f591d31341027e3d182c5133e0bac4ac8a33135a1a342f681ed03d207ac7bf93c3057a241c48287c10f661eec04f81b3035633bc1e4897d13161024176899908564e841e5892b135e25c40e787d710d60bcc82a83a905590bb620481ed03d207ac17687dd03aa421c8249025074a0e9c19e833f23e528ce0f481eb23a50bae3d181e903d6474c1754995a3aa0fe2175c7a3058a3dfc1758995120a242427089a0932b07a40b542eb8f463dfc10d81e903d600344d6890705d6241492c91f8923f266448f8583132924163d182c5146624144834a338f460b1427584e3133d28c67e48fd5061e3c52482c4df1209283e0f681eb156528361e683e3128127fe02d805d11ed26c64ce83db13050b1605d86a30589268e33b900692c705541ff49339d563ba2496d16b1fd5248e0f58923124a3a6413a8f98924b09c41438eb0924707ac9b1491583da20be89f8fe7063643aa3d1c9630b3224523bec1e920410b3e3e8882e856707b41598fec82ab055416740778c1202c4208812d0e5a2a542f98a7900ee03723bdc77d0f461dea490c00d00260192477c39300d523a617c83c88c6b0f141e0867110fd189e31a86271f75239e60c84eb1431239638f865091c700d403348e192c2016c48748df8a6614748aa452d8a5e14b428c91568b7f16fc2e485c51939057e0af924891a31a5c88642cf83da07ac3b483c8845b0b3c11648c58fce1d1a45fc7bb0f3522f623f90749137176c44d48bb8e460d7a45ac7b90f351ae627582e50d7122c610c8250915f177c2ae48ab8fca3412453c3f1112120267368808914b41047d5827d21350dfe1bf838b185120268208fab04f63b0a28fc51f22a91bce28c8f648d77133c478461b8902452230bc7dd05ae1aea304c617114a182230bc57f0c13182440486170b3216744d84617901224b42cb89328c1318244d146118fd24942304c61b0c12185c30885990de522962c3892c839b22ac43681cc836f06dc3e6489d8c6a374244cc72306b522460a483c0911f1fa421348798e4629a23e5c7b90f5e1d2222fc7b90f31087e22f821e839b23443d181cc85e30bc43e584650f851b6e1f886da90cb0b04159485186a2085a40ac1dd274105960908409102a059241dc7c1057d20be33c93c0902337fc6d98df690131c847f845298a5245e23efc1b1035206323d3c697099d1e2e05d87a08db7463c92845a7871e1c8c1ae81a9085913c6301860f11b110e63758d98845320444fd40c3845203b40618229105e104c27884390a021f9c64d87cc8873030c11484390c9e169a21cc22909e220bc0618cbf265646b441a92690cd20f3c9be826d025a104c21c83b307760d743e68423073d10e60618cbf24d24cac8d683cf045220bc9e1937d087232fc934866926fa1b6c13644398cd209b421c91d105f6202236dccbf2656480c02491ef1f4e2c8464d83c48bef446c805831f2275169e7f9806a879f4c449958cda8453030c02486db045201aa1b5cf5f1fd60cc48a2424790061f0c23b82f08453091c83780c304524c921a3c347065a0aca1a3c3471e3e0c5c7854347862a0cbc7e7434596fa166453d4229a62246b409688350ae2480c8378049087213c40f49287021e)) (q (ReplayFast.packedGroup 6 0x1c4c0e442a98d320aba0f2c1d903c90a9e38e89f2854b173c83c429d80f23f12140c69b080d07e630482a3013e492a0e5c66d122d071e3079016834b183c7ff41a38fa616ca0cfc1c7119906665738896832f0fbc6e241658e4e32420aacd451fe904f63248a28827707ac045ce7d1f69019e09d8067032e022a033c08b00ce485409e4143828622a209ec13d0276027c0f5815525bd04f609d81ed03d6019c78b809f033224040b2898d027a260c49187dd010e13a46334165813e07b40f580671e2e066448082cb02c9066604580990276248a0b4c0b1237105963428ca0827f3ab413c8e948277022c0339215027504f60339215011504ee09d81ed03d6019c78b813d07be25a209ec3cd027707b40f580671e2e260c1e9896a8027004c0f4800d193d022e09d808b03da07ac0338f17013e096c4c581ed03d6019c78b809f04b60bac0f58ca103da019c78b8685131a1394851413b811609cc13882d8811707b40f580671e2e04ec045813d1305022e0f681eb00ce3c5c04f8019001a059404e890101160b2c756413b80ce04fc90981eb02760f647cc8067013e05a416482cd0512266c342906682d307ac09d83d9208505969098066827704fc0f681eb00ce3c5c175809f0276252c16681eb208504ee0f681eb00ce3c5c04f920d0276250a09fc1eb00ce027c00c800d013a0a0409f894911f605944a581690d0a07ac75e8fa482d3019c0f586851b29059634787db243220dc35c413f87b2248a09ec1ed03d6019c78b809f02770b24506904280cf04fc09e813b034a019c04f81690332096c0b241999282171c4c541699286171c4cc4165854e027c0f582c9208504fe1538197013e04fc12d81eb054e019c8218155813e0b241658902827f019c09d8983034a1f5409e85b5054e262c162814b27722404491809f010e17d4633413d8276019c04f81eb027e260c16482c1013e019c09d813f13060b2409e82a7034a42942eb898b13120764668413f854e027c0f5825b20c604fc0b29066827f07ac153809f04b63e6414482c0827b04ec1538067013e07ac09e894312820b2496f413d827e04ec15381a500ce027c0f581551306096c09e92c71f32418c434886710c2203c41e88dd23d20b3c481899b24ea264c68d8289124a12c48334155827e04ec15381a5013e07ac1648bc510ee21bc438880f23fe218441892c702aa0664141828104fa05a47f385cf095a261c29a8fde8333027c16481a5178a21bc4388861258e232c0cc82a7034a1dec373813b122a25a20ccc09f059207ac65082a702cb12c44914155827e04ec153809f0c1618640f590631a3626140aa9067053a1a2493a808a82ab04ec0d2801903d6003433c8281131a027425383ae827f04ec15381a500ce027c0f5816502aa019c0d282a70276059404f81eb027e260c12d81a320c60b4425882a482cb027c4a1894712820b243a9825b2546050c0cc886910ce21844a5886d107a21bc2d18d1b05da12241d7894482ab265c4c487d50592096c5f88585052a3e6209fc13f054e069404f81eb0faa0b240e581f91c66334209dc1ed03d60f040a48155034a04ec0b2819e827707b40f583c102920b44043809f05520b240d287d502760f0c3a882a703f20acc160c67719410ace95f81d11221067e0cf8946855307ac15381e905a20aa415982a5854e07ac1528f9920ce0a2465042a5813e07ac1528ca0855307b40f583c10292021c0338943034a05544cb85c1058225e409d83c30ea20a9c04f840b03d212c487590632062266419f82a90fa61fc2168c923054f069403381ed03d60f941f789b11122250a0d2c06703da07ac4ce81a5079a0f8c4c88891129d069604f8067133a0b240f581a512c20a9c0fa898105824b7c4c842a7813e019c4ce82c90ef9069604f861d03da182c0f58975034a264412d90531f320bcc18d898120d20b4438341a5813e019c4ce82c903d6410c19d836300ce267404f82c903da07ac1e08149129e072c20c887702aa26ac2f482c1130204ec033899d129e072c4ba809f0816006c0f4800d126e04540908101034a0a9c791433b813e019c4ce82c903da07ac19d825b132205541e082c1029226ac09d8981129e17a40e5897506ca0cf443b84188677019c4ce81ed03d207ac80d905320ae0cec4c082d113720e2449b433d813e102c0f681e903d60d94871902b20ae0cf415381a485db1f5420e8bc511f50b6604f81e903d63eb47cc82a51f150b460f681e907222262162c9910b7226220cfc5b9129105962e385c1134d019e0cf860b0c32019c906868902c9067e0cf860b0c32019c9068689013e07ac4ad82c719410b060f681e903d60f0c1e087b91bb90ace80d8f8b04fa40ca0d1c09f03d207ac12d83db2035067e305861900ce483434481df0c3a07b40f593b108561ebc38383c3058a067c0cb8165056625ca0cfc60b0c32019c906868902ca26da0cbc0991245059604f81eb059a3282033c09f03da182c30c81eb00ce0d6c0cb8165033e25fc0d188a712ee1a2433c83db04b6419a0d1c19702ca019c1ad819f127e182c00c861903d60034344809d07de36520cfc35b25b20ea449f416582ca067c0b2861d03da182c8c4888f0e0d067e4b884270fd20bb20b2c19700ce027c205861d0c160e4c38381650d1e1f440d188ff185224640508715039e) (q (ReplayFast.packedGroup 6 0x4c6401b816d0c6a013c132890891ff0d0c03c828d050a34d420b81a9035623fc78e83211ef926a61a18079051a0a1419a92292632201478e8e2b064204c44e082cb1521223e37089a9111e358a4d4c6e1050a0d0c19a927300ce095c06a80d3078233844d3c1250bdd2686504819d19e926764ce8335866a0a14139828d05163e5c7ed935b1d2d267e077801e933b49cc76b899d16ca0df45b1499da4e63b5c770838320d508fe58a82c9162108c619a8231047e3fa24ccc6830b110cd67e8827105120a1c82b910726b63b62054c3350151265e0218e348fef18ec2a387f68207265c08189c1020e26ea081c103020a27724cbc9cb143204044f0499383b605240c54991864a0ca47df498f864a3ed2132c2f904ca007a4c6cdbf1bd643324c5c87b1851262675090111f7106b60d681bf01b926162728984930f1d4c2d5437181e604ba109ca3b06e2084a4c2c4d918710cd6198833493070b1c5e584d9179d260670390be92fb45a44be497f8c6600ac66a497da72e426a4bdc0910781123e40c806480072214449848f000613d24bcc091003d25de16d82c717b925d65bb84d916f911262248baf0b322a12224c57f08922e82045cd8f011525c69568087074a3ed413d904892df2b0c50d496b89b22f9a4b4c6dd0609258626d8b488217258426d810a92c3304c2728c1092b325644b08efb04f641da4b0c27d052a3ad2454c8a90815232e46584e7159500a6073815b004a00a43fe810c92bb0cac1968f3e92b7256c192830d1e91256e7a9831921c9126624c85ac92b33a7480082831f39253e06e8b2101fa17a24a6c14d003d25262c38bae921b243426e84e7174115ae2b59304928f37cc8858e48928b2ad41e1490383b6240a3eac8650faa3c3a4a1c94309ca136c4fd924d1741250e5dd89fd09b249345d149418c7210ea49fc3b32305013e027804b038524f607d86e3072d24ee0b681c2926f15c40938118926300cc361492b8d2e46e42698f68924710b43f4937d11e63f142154921881a0d441a78775123b02040e1491b8e46379a48cc2b713ad245e0e186b90d8523ee06a80d311f6070a40bc7c10c9605a422d403d807a205a48ac03d24dd182601e8608901f00f440746f1807a1bc23fac03d0fe9203601e880c902700f4409488b807a222a3c1c03d0f051dd601e87748efb00f43be4913807a35fa110c03d044110de01e8436922300f4704484d807a2132092c03d0249243e01e895c921700f48f84909807a3d12483c03d2409046e01e811a8f7b00f43de474f807a1d3a36ec03d0db9241601e9360920700f49bc45b3807a16ca07ac03d01e914d601e8534920300f496d4819807a206215dc03d057523fe01e902c91e700f4479440b807a102a0aac03d02a91b0e01e86c281d700f407547cd807a1f320e1c03d0385227e1b1889f047a3c0a30bc1db0c2d15de56a857715a523f647e88ff174e160c5d248ff8b1e406247eca83150a15dc54448fb807a05b436148f789a64c1a47ac03d102e116a475c03d03d21dfc3c3867f246e0ea2474c03119cd17fe2ff848c8da31b4417b48e18a9a4f5a441c6371105237e2bf8ae891bb001c9904029910a224c01448d98132358a37bc033022900f601e848108de121c37b489d8b722c62441c6690f221a22220c44111062272466c9eb13c616e44f241fb83f62272448c89118c9232e63c84dd14b1232651f85c314a521ae4358c2a9153176c3809240914f168c3b048998cfa1a0c1d448978cfe1a1c346489189c2138c643437586c605041ba48719b6a28e2436c17d00d9089e1948131044d1c9639281270add21ae59885c1184521a62cb892a90cf0cc47a04861936a24bc2cd89ac90bf421c867831b1f690cf684e8fab06364202009c013067a244c2cc895890b73dec7b3483d9e7e3cac18d8f0890733bd441bc4631df120c61938c288fb7175c0a587da902f0144464480f8a6a062a3f8c1db0132177435c818a8107020c339826a8fb7076c904400183e6000491b47d59fda0c747e147d38172007a3d6cdb50f57134c83747258ada28e4392830480ab015400f4765a76e129c3b247a3807603c42a481188c13191c7b145898c12162221dc60908751df630487aa8ef7182442d47198c121c62278c60909e11d86304932e8eb3182493e47558c1248e203dc60900f51d4e30487608ea3182446c47158c1249ea389c6091a911c3e30492ea8d73182497446a78c124712346c609238d19ee30492108c7f182454e461f8c123482115c6090455187630492ec8c03182430046178c12447a2f6c609277d17a630493b48bab18249b745b38c12479a2d1c609181914d6304930a884f182433d441d8c122afa20cc60911e9102e304920a8813182490044078c121d621f6c60923610f5e30491b287831824387401f8c12007a1d4c6090c3d0e9e7128bf2874b0e9413892c0874b3e7c13a8e9e873b205c614436d964202121adce8506623afa1a3c2b71b350cfe14382891ded02a60548fa8867b086c0f491110465079e07286cf03cd0cee1b682ed923625ec2c1897c85d74dac10d9110836f0e741ba8808836b06d40db42d983da07a42ea42d18a5e237a0e6c5bb03990b3e3478616858b0f2c1a3429b86e60a6a0d0c7eb03410b0648e81ca834b1c740d242b395b6019a0b2c61d02c90abe0a688e88393) (ReplayFast.packedGroup 6 0x104c06a824b0b661fd407983d7078a21943dc87af0e8e0e72474c4af11d227a24dcc1a3083602bc143828500ce3bb44dc857b05861ecc3dd80c1002a168c37c879b09563ba423b8ee493730a141438eed0346106c05789b904023bb41328ee901b61ac412585ef1db126e613b81a3056e08d420d8287050a02fc77480db0186250a4dbcf19012e1a1c00f82ff075124965ba82e316fd106e14281a3124a12bc20d89e9136b019c4d589b38af60b0c34380150b461be48b349ab816e2b824d3c68d0815106e492841b095e0a144f44925834624949958287050a23c47744925850e0a147768287050a068c23d8ee509423ba4269906f08d63b9a480c55d14591f663c3890a8e9f03bc0c64277850a09c43a74273a0da192438c916682b3211c0ac41a383461f6413b828d202a09cc691427783463fa431a827383461f6465c827704e60a347d28d35202a020c80e887f00f2099c3068901124a26aa480c87f0c1a40740419015120224960b49009197e11ac800427783461f6465c8d171fd23fac13b8f990106407443f807904ce18344d38925135700c440281dd0292123a4d3c1a30fb232e47f582771f3221fc306901d01063fa44d3892582d23f9465f8924934f1f64480c0ed1ac51b6e43f86150c1a01e41338cf504a20e3410c8007002201b41cb86da913709cc1468fa48fb324049ad87d9034612bc44d89a704e611dc7d149a792024d6c3ec81a3095e226c4d0c4771fd125de4928fe89203068c1b5890103460a2c2408e9e9203068c2408fe4916325dc4d5489b9fbe09cc7cd46359fca121470f436b9fd20a2c751433588ee11ac7ef92471fc108c68df88b083470a24138828506e2226c9ad91392282068c2428e6a83470a14144837104e218d40d1920d2426226c9ad913903be10ac3d9808302d221fc3f4840d066a034c02f85b30ef20dac08541a38c6a0dc414482850462068c1c9838d002a4af4480808326b601e489c88f1260e133c05c93df187d18d61b88289050a18d4480808326b6407443f9139228205a4306848508d639ac65f912c92030dc41448271050a226e48090668c6b0dc413882851ac603b49ad890086e30a141438eed09023ba20d1c33504e20a1467a80ed25ae4b6495e935b034e1eec3ec90651c720f1c3428235019627c450089ed13f6068c4ec433585120a14061833501aa4834069842b0f6613541b8808326b626748989139225a1794260918717450dc61448271050a419c3ec906520ba12a4358823520be13045d14335806233d496c91e284cb077c06e423f86924f7a118c89b047e4d6c11889b2847f18d4118c89b010608fc1b88fe3134249cc118833500ce26d49ad901d10fe01e406a80d31fd605a43068fe5197e1abc7f084c1135609941e086e1134d26d61b88cb9047e3fa44da824f113619a4134823f06e23f94033847708d63f7c7f086390c9e4c449ef83a905f647424dac89b06e232e44d8d37d26b10dc644d89b106e24d6c4d9c9a124e6095c0768d5e93630dc431ac0db13410dc614489a124e6226c041823f04620cd403389b11a8a4d6c80e887f00f20354069913102d218341339139197e44b426089ab00be09941e0822b024a03d431a81c30e6a0dc24d8c289047e0a1c777823f11364d64004800f1dda01a4127866904d23ba4033847708d63b9477386390c9e4c449ef83a9231a47424d0c9b104ae26824d8c89b136226d44d049b19366226c4d88cb89367268444d89b3136b093c4cec031008e26724d9c23f11360a241438eef1363473c9ac49ab96ce2e424d4c3291fd9267643f80790c1a26a4133492588d63f82480d065095e416c23b87d8913708fc44d8f99047e09d474c82771fd63fa42578fdf08ee3f9244dc289047e09c4833874f924a4194257905b08ee418211fc28504e60a34145823f1f4a3a4c2578f9b08ea3e7a353c7e7244a21e432dc0010431105e0248ae086ef46e4478423f866a105c033837726b234f4334800f00fa0204134899d24e6196c3a786a7047e093c4d5910c8d4f1f9c3af86810d1a1f3434a86a68e9f020c4ce865b075e49cc1bb866904d24d64040807d050a0a2c9ad83350e9e093c751906f1d3a11ac74f474f802a0a2c20b80671db608fc3f1874f1202109c3268729043a2e5211fcb9d07de386c59182c7047d196e4ce927306ee19a41349359002e00249ad828b066a105c14289b113661d7c91981151d06226c32d49b385160a1434486391d463a6c23b8e9e936326749398dc3066a105c2ce89af97c60b3462f49ad99921d2c31b868c9357019c3dd80c1083a3e440b0499d93420ddc47fd359111f473c12b4377851a0cd420b8285068634d49cf901d10fe19c41bb89a124e626746af87e70f9a3b6c3908b9486ef0d0c03c826710fe183480e8335050a0a34041888f11fe49cc132824d1c560ddc01c847d1ff10dde1468285200a0d0c20b89a9015a081c02984d7200240242608c4f18620ddc56749a980ce007c10c814d05f218d2132c07904ce21fc033803100be08ac132863491ff0d0c80e807910fe099c447828d050a34d419a89a911fe201401881490c6a26ac0bb8853026a3c72132c265155126ae1338149082e019c40c8265003e03bc512818d0596178467548ff93520d0c03c826710fe183414682851a6a0cd4033824d1c5623fc42981311e3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc042ca83b306b5175e019800b082625a4123410586d635cc01f8d1d265646fc2bd8403197e06ac05b806500663094516810511e2290a2d4c4990496005415f803f13960ecc1dd82c3016e0ec42098065006616a43c687910f9a0e646b9883505e116a624c824b002a0b0c05b83b100ca00cc1b582bf15c219a405981ab0cc200fc68e82a3013e1a2431b8d73080639c42ea8a2c893300fc1288257040a080410188390726108c210801523f6126431c84af0b5249a437645a98546027c209866909de0ea43c283f3053226e224cc03f1072095c1c980150842108c12882030402277415a85a909320fcc9168764893300fc4ee87cf08260ad40e18669002a1a2424c87cd00a21ed224cc7cf07763f143b584011372002400b85d70316126427d8118907309441018205108620e431c84af12ee036c1d24839882600fc4f089e30b5220e44ee8d73007e27ac1fd49dda4d241bc4ee49eb93c20a8c04f803f0cd20ad41d983351b760a1c6fe8483090e3bfa4f1c9e1082600fc05785a91966100c41cc7850f1a20e24f0c2b70d46235c4eeccf704e2119241cc7cd0e424c4467b82871072121c2378e0093b31a1c4bb437186e220224e5c425057d270633483a89377097c201492d815e00fc12583b10af61f0449643a5a4d223c41d249b988260ad43e78733038626d600b812e93673b8c1438fdc935f3e8c13a8ea293571e5420149a185ca28ba1adc271050e0d6a4bbc2a3013e104c33482b7082d1bb647889708dbf1b7c3768a5f05ca3292081c2a3013e104c13683d702051bb637686df185a0b9450f492d8f2215823e7c3b901021cca081c3b90385001608182e516661f3c00249018f0a1e343e6456b859a2f22028c0510ad523a60d8822b086d239e1e085e9010922f65a183d918851cc6398873d0e76450a44dcd931db9214644d8ee88deb1bd4891846f22411bd6231847b2255043637a810c88cf019c11583c688cb38ec23288bd1c79119623284671c81127625784a902d212723bdc77b1cd22144732477b8ef644ac23691368ef721443bd489ba26a44bc7ad80292265214623584851cc51eae34687468ef711cc8944765a3721272398d1090e6e441231ac6a10c6919661b886e1155113063268850882f269c34443718bde0dac17182e514420da450a436b86d60b8c6f7436b938e0b9456b428d87060dec4d7428583e60dcc0e183ed1211068e3f0879880ab085c35c83ed038500fe14281a30e6201541b8932b007e23c44d5811c84e70044389403f83460dc499580550e6200fc05782c3221625dc01f827306e2068c05782c301823fcc35082850ef601e473b805504ee338499587bb06d6442c398828d0cb24004260900486e309cc0d182850e6200fc1b8828d1fd211dc235876486e3405423b846b1ff20dc480040558e621eac02a889b082e068a398c273007e329a02ac1a30f564cac14282730ef601e401f8067015e270c2f58e7705861cc43dd80c10b460f143718dbb178e00e402a48b78466094467086a8913709cc07647ab84e6068c142803f1a4a0a3470f8fe508f211b43b2cfdf06e23f82139c285034609cc3b289b50f5521963df84d9145506360d981ab03191fd61228841042d09ce14281a30f5609cc0238ae124f203543a742738f56011c14284af007e068c1398ae10fea3f7c4d08fe48feb29240188713008e12bc2098067015e03541ee92810fea0f5c07993111f4e4da4102824b066a439c413c10b208d1eae14284af007e36ea2d4c4a909a6127683787b486d719cc24e836b0b5219cc916836b1f8e0f123bdc03f113624b23b2c0af11d116562ca89008ec3239c60d427380ce030400a866304e51d3e34c8a4900621c4c20983ad0fea0534079937307891cc60338e7705861eec06083c505fe168a32ccba305b631349098c1307d631f231ac7c10f66030400a866320da1c643a3436b80f219cc916876509390a2e3918560850b0a140d180af01b600fc65c836b05163a7c23b846b1d363a74024886505a50a2e01f836b05163f9414281a3015e036c65c84771fbe1284269846b1fc2012483782d2883732dc1f183e5163d105e99588f0866b104c19a4285807e0a141458ea31d3e11dc23584851d363a749238df6866b18dc3bd87d90d110a1601f8fe91fca0cd431a42778f76019c01880d500be08ac31f83c4846b0c94981403f85120a1413b81a30546450411a862908364cac8198643082e02bc16180150e6200fc41388b70cb21ac489c403f807e1914735910b2259105e142827705120a1c7779141227211ac242912d082e39aa20dc28504ee0a248a0827120ce0a1c77781a3056a0adc20d9125227211ac896906f094646e220dc47722710dc625187aa84ef068c20d86990d8e1ebc13b8371075a26cc08e81b3078a06ac03c8ff3095e0a1425889e900ce00c4402874f0ec126de88483311ea126ce20d81a30d321b1c3d7827706e20a1434184af13d201e41d686690826019c0188047003e05341e282ff01e60ea43fa820501aa018a432c4a10f55106e0d1841b015e26e443288e980ce26ca432c9b904ee01e41d681a3083619a4142806711d208141018865137617ac4db49bb80f20eb4209806701aa08ac1e087f501e63c62432c1a3050a09dc20d89b911d212bc4f483ad00f2019c1018097003e05342778637015e) (ReplayFast.packedGroup 6 0x1f32337d1e10e4919867018f9a86b73a7413a8f9c800b001434c92bd000a00fc1ad866123ba1f8c1fd466186b6001401f868507f519666ed8271135e367c6fb435b800a03b4002835b23a608041028659111a49ac025927915c220248c28aa88cb30d6c00291d30402081493581b30d320a8c04f841304ae0e643f3865907921b7444c46598f7220ac332876307510d6e002808906b6048c0024273800e09ca294c2990e520ea21adc03f07f60ecc29480050d320d6c08e824f0372163c363435b807e0fec131835b0a52001434c82050402080c4468ae100ca00cc01a86590cc2001434c8659007e100c151809f0d0622642ee86910df61a3446246598cb245a2330c2a3013e26b42c846358c2a09b2316c62d050e18d4778846f1de918d623d88368c5b18b47f7846f1fed18b623d8cfa8c43386c20145b38aee16562628c510b06314a2c7c7b10fce2a541cc45778aee163c2be8c588a53001434c92bd000a0224209803f07f6094410080050d32095c1dd82050546027c1cc86e10fce09043a2871d1131126646485b70b72291a0e9c1d3138d102694087b31a090dae151809f002a1a7438c8d32868f1d9c1d44335946a137c52041c781ea236a082c5db0975028e304845a80a31cac39383a8800b0a8c04f8413007e041405181c700a2093c12b820504060cd45708d9b068e0f3c1b587e9102a473c0328fc5006a1f3438e85010f4219cc92180050eb218f21b5d1691cae284a028c1c7014604141c98015192e0144125932b15c20f3a028c1051b6e094410281c70726005464b803f0842395c05181050546027c2098a4900a20fc42eb83350eea0dac2b283a50c2a00e4204872e80a3041405181c7072600fc2c880151492094419a91bb013a00e402883f30bb648b42594051820a028c0e38393007e104c00a8a4904a20cd48dd8775013a00e421084010772070c02883a4879f23c46df436b87e205cc2108413056a1dd42b281c30c2a46f2002c005022e0dc219fcf2714a905160d58144866f1f84151809f0e82244438c433581760ad44788d8e83c719bc3e641c781460dac2cc833705c62682051c1050932018402f81c71cae4ec40ef8015076208144468d050fca14a463a91691b46194c05141c783c61264082833f038e093c100916918ea36fc35885ee838f017c03080af0546027c209803f04964cac68e83b1018200542d191b707220cd40e381db12261fc219fc1e30932041401f833f079e16541278205013216a614e82a3013e100c1fc87e104c612b438c87968b2b026419a433f8932018404c801514924a0406a80af007e0fe413181031391078e24c805f00c204140f18e572762077c00a83b1040a223468287e5067e14a600a9281015e0a8c04f8413007e29244e4870f0206098c20041e3820a078c19fc33f08f631d219fc33f1ba90cd6151809f04960ec434e86a10f8200fc20187190ac1078e24c81e3066a0f3e151809f007e33cc9408205040222343dd80c10b4634cc36c86f915750cd624c81e3020a097c20980d5007e0a7403c82a3013e0f3c1278205056e100c1fc82630e320cd21e7c413015e0a8c04f83c101ea017c030803f04960ec420187c101821a8434e85a30c7e1c6437241e38932041400a83b1040a080444681e3155245a20f1c0150762080424c8205111a4a04082862d00be02bc10d82a3013e104c01f80d500f216cc1e080e301ea16540ab81870e1e0f3c4fa821323421c5c6708d4f0512078c29d85288b2b126400a83b104020814446928100c200fc55483f904c6165224cd1fb04a204142eb8257007e12644218db701320a742d484028baf49a483785068b531f8420982b704823e3a24cc2510406095c05781050546027c209803f13ba27841d293110932292414e884304821c842b0840303b61c3a24ccc750d9211fc19f8dcb19690e9667b8289171d0dc67468e83051e3c7219ac63d134d09063a087430f990416151809f0932041472b83710482093c31a820504062b841d28669056a0cd45708065006a1d2c50985d70cc109061b881050932086c01f824b07264cac00a8c9700ca2b8415f89cb006600d41f983b3237e13bc65f86210c6e0bc412086df11e2384414384411de50dc60828e5709320a8c04f803f015e0f74030805f2762077c00a83b125020814446833523ea1e34277863906e2485a051c0a318520da461e4371a5020f740578413149216cc1d684a902060ecc269931105e2209a082c7650b52041412782030402081424c876b15c20dc23b5c2a3013e18d433482b5066a1d2a0ccc971033209c41438ebb08ee3aca0ccc199135d1d96151809f020a18d41ad824f040a104c2d483dd0d0e105a330cedd050e3f522ebc5d7050e226c76f45d79fa611dc7ec45a98b5219842ce836a8b53041412782050546027c31a8413007e02bc1ee85a90c72250434487850f1a0a644e445a9807e0a8c04f81050c6a093c102849904020d6c3c2878d1552104c05782a3013e27d41e782990d0e10ea2cad281015e035452489f502060f3a1adc9bb007d041624c82a3013e041431c844706b61f0400a906d0bda15821adc03504960ec498f82c2820b1264125803f0b5224b41c88d73020a1e343ca879106b6010c024850b057a0fd41d988dd05e10d6e6b9932b007e0194570800b0066175c88582f123c2)) (q (ReplayFast.packedGroup 6 0xa3c01c84af0a0e21fc80e860d0c0a46dc4548398851f001467b83a504e24d6c23242758c1a0a1210bc005042e00fa114c7850f1a08a211ec001121108a60f9837306a20e4400a87cc842f236420141938c560a246ce40559b5206ac02a40639ad60b8c2b540559ed218344844005800a0154031819324f201aa0c9c00500c6015410b819300d5085e002806301860154151809f007e23b49408cf30f661eec06080150d421a7402388f30b460b6c091836b0e32172c1d184f705e1064e9408cf303be102400a86a1085a2232031c05524d208f40028055042e08a43f2803f24d2104c3c2819300c61a841b5842104ea347447a916304e509d60028055042e08a43f2803f0f0a064c031810f04e908a61478055000a23b49408cf3021e09d41144217842e0a3e02a91d3045249a4837827593ba12bc139c659050e09d44d7835b08e6385a10bc05524d2085c11ec229057e0af435086410a0d08a602a85d6842f085c02a8567057e015493489dd095e1bb210bc055250233cc2b385d683271f9402a8413007e1e143c8891b002a0afc8dd87cd03560d448fa413180a21f32091c3fb05f62512031c413057e46ec025870e80ab001402a80c3042e00fc0318131139d018e02a8217000a00fc03183f100d64df4057826d275e183491d40f9801e09ca031c03f000a085c02a80c300c6104c07c806b2296077c09186f706e2064c4918d1d10324dfc114821d843a0a3c2f2422998ea1aa43568cde8327085c02a8005007e01ac8a586f70246077c057937d01f2018c63a80c3002a0e6c2c182c30e2645a4200923b006a368c1d986030c1e194c38382f1185103e602a8005082600fc03c88a300623e9c6738d1d103101667ee8fc1063a3c3202ac21700c600fc07c8131002a33fc01f821701f204c402a819300c6001402c41318fd2169c48d842d0af60ecc0ee8781080103e610b80550326018c00280f9042e064c00280630fd2477411491ad26560f3a07cc01519fe016667e8c750d92195c329871700b227f202ac217007e0a74177857b000a0ffc031801519fe33f402a82330b3a1c5a02ac2ef042e00fc14e857b002a08340318cff00f20ffc07c80050546027c20982b5041e142c11e8717026200e4036886d00a904c601f82170af6005415a850b00c633fc1068131074a4c9498883b323a115ee3f4842d071e230c483450b884224821ffc2ef042e001401f80af03be216400a82c312420ffa177c21700c60bbc15c8cff0372142c01f80050af608cc03c80f91a3a166c01c806d1bae07e41f892150c2a32f418180fd0fee200c5c487c30d62032c4fe459b800a15ec285803f0466085c03182ef057233fc38b80b700f203e4995829d0263085c0318413007e1ed46dd80a30512108c67c88f11cfe04c438845838fca0e6c8fa42ef8a1615ec9958079042e0b0c9d7806d000e00e4177450b807e085c031800508260ad48d6857b0a1600e41d2450b80da21b4285457ba3f6085a285c3f102e615940e1860d1b5508a663a82290d91085e10b806301d90ffe11e8d38848b0e5461a4229848a11cc65782891d39085e114800511da02bc031803f042e0fd404c85e1245a32cc25d937f008e142a10bc03f042e0fe2122c287051e31d465d86c8842f00fc1d983bb042e0ffc122443da0de273a122c00511da08a4031858d18ea36fc35882450e463e0c1e84245848a378a1ffc217007e08a41dd83b90766001447680af0546027c209861f038603541ff87c11f050ffe00288ed015e0b0c106820f07a21fd421e43d18fc2241a10bc005007e08a416d83bb11da02bc031839506d60b0c10b8db711e645a43f091a2842f00144768097045202bc1ca836b0586339c10b436b8d420daa10bc005045200fc1ca823d07a20eec0318413235a1ed410b87e1000216a210bc3951552085a114c00511da02bc01f822907fe026465980c326fa452c53b89190e2600d43164229807e0ee400288ed015e104c114809903b632cc40c80c326fe18b2114c403007d085e6e380b39516166c5e04063807e018c3c887850f1a19a4002868704520fcc399800f0166085c6948014842f0a8c04f84130f9a0b0c028864d042d0b6e49282db05be302a114c03f00c6001434387910f1a19a4151809f04520b76346874484531a14343803f0f0a1e34151809f08260054405800107520a6421e406380c6048c114406389de03048df857b04520014209803f0dbe0b740ee83f10e661094004800f0166018c10b892104790b7616e82df13a613bc060803f08020eec3928cfd0fd21f343908a4b0b06342a392c9d30b36342a36fc4ef0c6e03043038cbd16a246fc209803f0e2e1b7c0ee83f10e660eb4212800f002e02cc10b83071242169c67e86eb070626ca36fc71709de030401f840107761c943f487cd0e421b7c3b282e517611d962c189f88e4b1c5c67e859b0dbd1c5e4de82e5151515ee11480af0af60adc95e80af0af600fc3e784130452077c0e180050546027c8fd91bf09de030c91d86390c3e18b2114c03f07f60eec2018669000a1c5c341825f0e4e1c9411447278d320a8c04f84130fce1a343e64725873e01ac11e4229800a00fc201871704be1a6411486c70fce1c9453f859b17351c9617089bd0b361fba38bc25f11d90f461e88b968e1f000410b46df93f60b945dd467386a2) (q (ReplayFast.packedGroup 6 0xfca03839908061df40f583cf0327027c164899a82431da46dc4063800a00fc0318d63074e06540c98791242a0fcc20292c3085e0e0c204838d0241064e0028063015a473c9ac8193032a0e9c1b88408832700140318193032a358c20683a7002a00fc2118273087210120cac00500c600fc0568d63006234bc5a2840d0842123a031c015015a001401f805f00c6065466781990f1a1e1410b8639035a19fc3e680510cb6093a10bc195007e06643c6878500c602b402f824f03e60dcc00a87cd015a00141278001043220d4316419980c60dc41448005237e02b402f8195049e086410b806300c200fc2c6826503320daa0cac063002a001401f81950f220a341f992c3054612844b8816907fe31da151c03f000a0fcc96183ab074611dc4b8428d807e06543c2878d002a0e6420887cd050f1cb44e4427186b609c41438eb4832b018c00a803f237e085c206842304e60a240cc8063015a085c00a840d007e108c13982890166100411581948513005431c84a109de05a41d18d9912e231dc358810b0dd617320cac1df081a46fc002858d01ba17cc0ca4217816646fc056806300c200fc20181990c72185c8db4199815a41ec65f862c832b02ac32093590331018e0568061002a018c0ca8ccf1a0a1ec43f291bf095202440b48c88832b018c20684af015a034c06a8015007e108c0ca87950f2248544988b40832b017c25780d301aa01840598273096202640488931003e03d42ae859080c712bc00280ad00be005401f8dc3032a33c43c6878500c6093c658828d0f9a00044fa88350431065600284af015a018400a803f032a1e343c8878500c60e6420887cd106a0d4c1a688fb05e10656678803e827304e482c82711fb504e61448aaa824302b402b8005007e0f2c21783a7080a0b8c10b812105960bcc654885d10ae201c427886302720ccc0ca82a28a1700c4697891486e318dc3bc868885df0bbc1b881010a861aa2283c0ad000a034c4988d3b067f00141e7833f0d520b1c5e88aa302022c9a27bc101067d1196343867f00a109ce4859348833f077c20680d30c3e024404c819f038502ce30c860b0d1102b605980ed04e602b400284f70c6e11940598a090fd6004c38a86c70c1e1bec36c86970b4e09741198507095e46dc004890d26b225c2283c0b3000a02b41398a090fd61b1c34b87b51b76116c138800f26b22c3227bc005015a09cc504846501661fac00986830cfa0b72239c00f1369119613980150166001405692bd141110266cc83a30e7220221ffc3a30e6e3662147d1d1262109ce059828f04e50eae3308271050e3aca147c7eb0d8e102400a4273800a02b412b82cd04e60e442cb896684e7001412b8251051e02cc9ef827326b2003c0b0910d07310e8e4d78271050e3aea172c08312550b8624a91b8851f02cc342825104ae00149ad80b3007e100c1fd8173095e0a3c11f8c9b07910b3675382e1141502b606d8099016603b406d80b30d0a02cc166800526b600fc00ec40103be3ddc04880970bd6326c95e80df0792007405681ed003d0b3601f875701650b2e1668a2705962f6a166c2e5059a281a151c2710755085e50283fe83272fd417282cd142102ce10b8005032633d415180050326085c67a803f07460fc4059800504a24f7c6d28272874700140c98cf5042e0a8c1d1442f9b020b9416689be880b280c6bd43bb880a47221d1c0050326085c01f83bb19ea0fcc05983a308c90b8e171842e88cb00141288da51b350e8e01f82170326004c0028cf507761f943c886870cfe11941d183a688cb0e4c3d543bb800a064c67a821705460eea217cd7b1b0204046c644098726095a1ddc005032633d412b8193000a00fc2008cf5042e108421184090166085c2068005007e09446cd83b9077608f2204c03f080246fc01f82170842001467a80b3081a09449ef8909077209ca1ffca2305962f5a171c2e5059a276a0c9c0db016702cc002821703260a8c67a419f929a1002059c005042e064c1518099012221640ef840d007e0b8c06f84af015a0ffc119819f07e6099c1e780b287ff001421792870a0d0dae68287b10fca40dc1ae840105b70be42f442a3871a095a0c9c03f042e064c0028cf50546094412b8421007234bc09e86db27be12bc25186bb0115067e17780b3059a0dac2728b6a832700fc15184af042e0014048819f07e6099c0c984830115067e2f5821703be10344e185f3013200fc043800508020b6c9d8821104660e941778afb059a2f0c5dd8b1d174613640cf42db8546085c0ef80df0bd6270c04c84af0072103400283ff04a208cc1cd82ef1a0a272416d87b103d621fc2f4860d0c0a38c48db84ff0ae90ffe00293df00aa141a1e7c08b19c21abc358827120f902ce0598bba87470e8c6d782cb1ac90e8e17282cd1a4d0a8e00283a3054633d21d2cc4b1515084602782108747085c0ef840d05c50dae1668b6f16222dac7398b7085df2d8c1668b7e85c70a3c0028dbb1c6209c4306887f16190b6e10b8233073634143d783c90eee0cfc45b86a9064a371a151c25127be0a3a10bc0051ac6085c06d422983b6062a10bc217000a358c6af85eb04a2095c1518229069208240f98373007e0b6c28391d51c62076c1fc42db84ae0e4400a8251000a020c0b4843c845308a401f42a383e60dcc0f4800527be) (ReplayFast.packedGroup 6 0xee619990b68757001475243a79f5a429c11d8e46874b0f341f28b3c811b0f8c1f783d9188902260768089059a02321d1c4af1c910d4e79783312155023606d8089800a023404480ed11a244342578946811302343f38089033204fc1a9839104963fcc9ac92c3002e02048868c9b0f820f1418286d90e890dae002894686b711ac850435381120664046805f00ce093c88691850b1a34cc0b08a650c6e1b642c4408d8112001404680ed095e0d4c1258ff326b639e4969815f08ee411413c8fae86a7023407684af000a093c25483af20de37ca1a1c74f13390bbe85190a7058311dc84f4275800a3eac13c904082bf00147da827920910236030805f0112483403380bf043600140cc81ad164204fc33482c119360cfc1a1824b1fe6020c9ac92c31ed20ebc0378017078a1df408a82fb05de4d24046834704ea12ac0af8b2d09b22cc21a3c3df07d20fac5a3408d9f5a42ac797897f10460234440815f239a12ac84f43438112066409f82c10b1a019c163824f0402082496182fb11310cfe00292f2858302241a1833e827f0014160813f052209fc7ca413f800a04fa1a1d20d073102367d68ec521563cbc012897f103e023213ac0050c623c1c13a8343068e3b1c1488fae868f11dc0fd8fba86873eb4220909e867f02249068aa903950b7e69e82de858300149b141cb800a423c76182911f55066600283431f5a3b1414a90a8811302240e580ed276206620e5c0db058203b404493b100c2326c88686950cc63ddc34283fb08060acc0e58e1a858303b404493b10b1a443416081db0ead0cce0028e0a8113022400280ed095e026434284a9075e100c141c9472579050600288a48113036c0448c9b0b1a0b7c02f828303be1fac54f814085e312844a342838b22326c14186850806185c50783fa85df1f8c340871485c747f410c42df800a35849b38cca850702248034103800a410484d82831d850226076808926b63fcc08182cd895e0b2e0028e4882074d6c10280af00f219a4002806101aa12bc08193db1be5022606d80ed011219a41258ff31ed23a242c682650732163c24d8360859300b478442a3890242d20a0c6c701461af2044c0db02820a8c057808901ba076c20142a380be03b4127866901060ebc744858d058e0a8c10c42c789860d72151d06f053b19346ba428d8c5e3dba13acfb5088242ba075c0d501d509c6028835c848f00c48ef824684c74e2454442479146142a10ec3b3060618542b2421784c60ecc028836083ff17542c841dd83ba22820e5c3a9254e17a2075c0d301d60f020cfc3c90ec60d1a0ccc0990ead064e3d285c70b722d62060cd33076102b637491d080c71d8c1e44005815a018c035803f018202b406a8063000a064c0768d5f081a3e9c40c81732296141c8398155067d064e03180ad018212bc002935b01a602fc061819317ca12a42688199002a250c16f82c712d62fba0ccc0ad0182034c03180c3007e03547d380050326357c206881902e612a4268935b095e2f948a58b990fd22164839819f0d6606641234193807e0304056803100c63e9c06980d501862d340c9840d257a20643e080150d2a1a4c0b986c30d0a10041da8063015a03040188ce722224df4257800526b6030c5f2819f048e1d644e288fd220215020cfc063000a260c4ba419380c602b406084af000a4d6c06188b11db613645f240c1815a018c03580c100c602b4002803f22964df48888d9b04d6099c306840f07724a8410e81931abe0e940ef83f10a6a0bba0c9c0c101d904e69ac87cf1a7a02ac0e140c180c602b4061800526fa4d640c9406380c6030400a92bd033d03060608063015a001409c88ef033f001406088530b320b3209cc24f008e067a060c03f00c604e4060801503fd04e603180c1002a140c031803f042e072c09c4217818202b403081db153e04e43d8858d01ba085c2b985711bbe17a427f8590842f03044e441ff8d8e4af43f18cf083971fac201413980c60304097c0150d8d0306031803f0fce4ec406080ed0d8e04e469440c180c604bc15386851b361b840f580c1083904be0028063015a017c01f88792762100c0ed8a9f03fe366c37081eb0f82030434a8d290396160420e80170dae3ff409741ff80c600fc9d88005015a100c0ed883303264d6405580dc833f093c66487c50d4d064e1d1827108d625c2031c063015a00140c98d6311de10343f486ef244a093c023865a8327001403193b11b86064c2cc8d6c83331d040cac7910c6e204c3444193800a07fa09cc79119e1018e031813918ea12046df4139832a04e40c988ab0326065403182168327351c05681950272034c06a8063033207ac1e7819312e624bc90a893109ee252a0ccc063015a065409c803f000a06641e78df11add066606980d5006223a403c8d3b03860fb41f98398832b02b40188005007e358c69791cf15c210344518818827302b402f803100c6001401f8195199e093c0cc83cf027209d40cf8da2851302441eb427580c6065410bc005015a333c127819919d204e20ccc1f306e6034c06a803111d221fc03c8274832b00fc04c8401015a065406980d5081a00fc0318005002a108c1c68199079e00c44e4809110c208ac1eb81c28333034c06a803103d60a74474887f00f21f340e1860d0c2a0f5c3974195815a034c02f803100c6)))) (q (q (ReplayFast.packedGroup 6 0x17bc01a8b21035a088c11442ed890242f20fac09f05b20cec4ab82ed03ea0e5480f42458eb223f2114c5ef0c7201ac2c6816b006a194c12282290f8241b439f8430848b019c16c80b30f220e543a542298bde0b9c0b5865300d606b431c82450682239459084170cca19a41b6867f095608a41eec403027d08a60ed8229101e4ee40778aba868307a4375904f0a861a22122c5ef0c7205ac035858d0c3602bc1ee868d0d620ec43408d2906820912358c7ff0bdf195c151442f80661ac43bb42a3885e0a8c857442f88ea11ec86543ef8bde1acc26f842e86a70d4c7d643e387de0f8c60746598dfe102a111c1df103201a20b5c659044605aa32cc7ff02d705ac32bc0c3071505ae0b582230ffe05ae32b8d390cb211d40b5455b81de156a32bc7ad0715088e32b8d390736087a04ac223012a40a2389cf350662433a338c6710cda0902388cf3b0662437a387c78f06e11c1e2088723102502a6054883c8dd718341ee92a08dd31f843cd4131882204c22cad11122961b222bbd095213211ac84942e98b2a145c2bb88fd05d215f62be8af7160915f62be876e8b2b32042ca82e911f909be0a4826e88d3120423446e19e6a14f486746df8f721ebc3a246db89fa0ea2364c5e904c91af63e087bb0dca180235dc083200d1ace5408b8506de2e42358c1db0a691abe9cd896116b911a623490bc8677247c16c833b12ad150e3f085428d5b11bc85d42df85be240409f46a98c0e1a2232cc65921691a9e8a690990e6e4272350cb4b13ce13845ae46818b460b0a330ced11f760a448534659a046088c7d74089a3922c24044465785ce273a329c01d00d518c6318832b06263d2a318d0ed06323d72317c005130118b634388ea844f14ac113436d81560db221dc61b08750ad60028e1483430f7c0d04055856a015209dc005027517963ee85e48c57001465044198c361062310c61f1131049e093871a8c3f0074009461b9efe004a000c1f3000115ee2bd8c628c330fd491745e58caa46622ebc72d22a100fe01f8e788bab3c24792827b1d0d025619880951e751736195832d1ead171617f83c4817b02f40e145b79f5e42dc14a8ec68b5300147848f3d052a3a1a2d3d0b91f5e0cc4798459b865a0c5c7e5435986ba40dc1f6427184e207a41ac4597803e17a41b6458f883a241a2c4c38318ad160e1be837b15e115ee549859d10d115d607b81c28ad7426423b90908acf29c42c38b548acb4f7c12844fb87ae15c2278c4fb0b59109e3f184f10d821a4c38c8d2884df020413742998d021f8c2138407053114a62618cc881ff14a43e640a981fe02a22a1c68d05ba1dfc3e64541809e085204ac2231e41023e0478095003d142e201890307f5141e255894686b71c8466443438f761e721a0c6d906c107fe0ff83411fd208dc73443418472090c70f41ffa20a3f4411d8e5883972654201400186e60002046c99307f502264388340803b03b4342808901da12bc1658089003a483403380ed000a00c464d81cb095e0d6c04c8091011a37cc1e380491299072e04480d5003a03b49ad83431fe5022606d90f506b603b400e813f0cd2483404480051642142c64d87e70a0e106c0468347078a352c7f98ce7039600d48d68df283970d240ff81ca8a1703b4044926113610d6e00e80052146429c1ad8005003a429c851808908ee0b9c84f450784be3da470d4503a05e151c2d244f784f638e2207cea104fe3e821ecc29104f23ae2014c52500510f0e5d68b1686d70d1c59583e516690bae1ec8b2a84b727a46dd8279161906861e683e3165105361e3814d12d20f0a09cd0631dd609ec7f340cf88220fb400f81c301ee0d8200ec0ed0112033c3f3813903be10b400e81eb03da1a1464d81a108020f2488885ea8343027c0f681eb011200148d482eb12a625444aa82f304b640fa00ec0ed0d0a033c3f3813903be03b433e92610342037c06d8f690039068609c80ed03be02248a581a1095e00d42f480dc834304e495e81a106d50ebe72e911d04763f5a09cc13901da1a141d7413981da1a0c33e8685019e1f9c044813909ee44449be87ab08060fec04c81db0292103c40c92230baa330a27bc7e724c203b433e86851ed2188209cc0ed0d0a33c406787e724c203b4342808919361b1c2c6904f08060fec1598395027241fc4cc449b889242f4247c4871c9510be5448b9706de2e1a067c0ed019e1a1421792bd23f6036c80e801c888317142e18b1e885f10bc06780da887b227c9ce401d813200721d7ccf101b50e2e823910108d2186a1c3c47508f637921bac37f03fe0de41c08ad883ff07fc61442838e5219420ffc38b070e2ab2067c0ed019e12a41d784af000a0a0c21780ce836f3b547df827b20a1033e2c68b21098603b43428f7701124df488881b706ea1a64827841d0b02033c83f826503be100402181fe86eb03b434292bd06ea41ec2014375836e02242c684c3257a10f406741b781124df41ba81b70d3216041cd8808836f02242c680ed0d0a4af40db8139080510be04c842e8873103c0e1442fa1ea100a210c0051d8e3ebc13d9044827303b40ed825f027110262db8b5a880b3c04804829122710ffe74f82931dd1089e0108226877300141dc43a5800a4bda046c08d074a2cdc1ed8b4687e3423c7d582932135047e08f8340879f29ec53f837d1519) (ReplayFast.packedGroup 6 0x1e6e0d981ab0311025641d80948efb09441c88908877f322c7da90cb047639321b0c6a502320fb40778360812b106415e81b9012a07e20dac34b069a0efc0da81c28acf159c2cc857f14d91dd68cb91e10aad1dbe27384e513f914b629687cc8ed702d43e9476980961352141c60105051d963d988be89bf1ec445a431789be277a141c44f050505ee18b8a6282e305ec0b881c28d4b00245b9452d80021a921dfc1c3077e19aa168c52d05a10f0e1e18ba68b5b1ec43b2451ba3923552168c2d122b2146c8bd414b829616b23b3cb5f0b7a2d5a3b2c7b90f8203fa2cdc59b105d05360a685b986064584378414d878e05340d991610b710c5e18b8a668b37166c809831321f51d8e35089e509c62d223abc7b90f821f1407f4387870e07da1e7c3cf0609090e5e48be307062a5a11bc2370486403a3a7c18524811d1e2e48b1a8e5f101c3cc472980fa2472392c00b1a01174e25e85d3096d089e39c8625044d1c6e57884c506fa2ac238bd1b90bde02e422e47119c3238dc13d8dfa8ddf4244722847921291bae37787110dd62b52388c38306f63172379c75f07f11bbe6148c0907122ada375c37d160d1ace088816d007a007a358c5c711391ab6126805a8d531bf438283a88ccb06e42d245d38922178a09bc13717f91706000854084eb09d48474381a0de0e022dcc57506090bb617690e48a1330a422bd18b0cca1ab48554429812e25e21c0cde108ae24d4325835e84c7098c2cc8948841b083400f4137826e04d4706437f9ca6386414a8dfa86d319fc1d443678b9e49b21a2c4a3099d0cb6196910285db446c18d8fd4832f1704527405b80b610f469c405b80b6065c2438483222d065e72f84811cb5016e21e805b032e0d1491282ed151226f42c5857f15062a143808721151e33241f58a8b183e1ea453085b90ba62a1a0cbc01d068a1b9c002922506ce0f2c1768a891516162c2bf84e515062a143808721151e1d340cb87e914c229fc2e98a870b7249da176c59906d20bb43778b8686cf10a41768a8914fe162c2bf836507be2a0c5428a7d13d21c043fb91c885db0dec46a405b8e96016c69c85091315016e3a5805b139234e44c582ed06fe0d9c1c08ac7139e47448e48de120de24fc93444c7898e2af2284c0052651131e2cc8c2a83ff0c447d441f5815e3da202dc74b13161aa43a581f5131634e41bf81ef0702275402d8e2d0646387a0fac74b03ea262c69c850903fe07bc0ef83eb1c3a131c91a805d161d1abe4db8fd08d5b0c9c7d646a9800a1992284c5091a7107d693981f48cd715d418343f1800a0fc2332d18b211d10a60ef87e9085114260ff83df0a110bb64e48d3913162f4c1bf838105d9195e07785588bdf180426744098b7e170c204451f9ef6147c29886f28a3f3dec28f885a8afb18543544405885e0404357417f82fe2b521ffc57d07fe29642718c7887ff137c2758a3c852f10141ff8295052e3f921dac34b076a070a162c2c50fa911a63188fe8874b1e1c3bf813082ff271c2708ace82ab05fc0ba81c280d300142f780691f4e0124257806b01a600c4673937d0cae29dc0aa84690749195e15a862f08d6022a329c7c50f6e1d122f4c17d02e6070a2e5c4ef12023c622d7c2fd0d4e30a22cac60324ad15f652e8ca309c231f21a0c3411e1115d607985748aef362c45e45438c42148634a86508a1b273c1cd44d98c6e204c3bf8688889315f464044399e62148479b422384462ac21c2c38515610fbe52686d9079f03dc079843906050bf61e78fab1e5a0cc484e42ed86ce2b1a15dc32b05750ba680383b303310aee18c908280d300142f7806905ce099635690ca8447166460c421f8fc21d1a034c0050bde0b9c034806b04ca087c061924d186a07d210fc26500d6163459081ad0bde00d40348223006a194c673821e84cb17bc17380690aed09163c8921e843f07d410f88bb07dd05ae7d58f2d06324202034c24500d601a4888914b0d9200d4206858d1642077c2f9816b04ca1fa41c5850109b109962c8824580d601a4888914b0d9200d4206858d1642077c2f9937d0a6a194c085842f184a1abc080865708ea3cc20f1c66b03c5030e0588264817f1ecc928406982d6194c034806b26fa2c8412280c3017e4da46af40bf817e250c1cf83951472249c1748d290f76173c2d78547071509160b582ed0ca601a41cf839500d6124c05f91110576250c51c869f048a34a2176c39500d20aec51c844905d90aee17382a2812b0bf41b04069800a0e7c1ca8723082205ac035911126fa452c590858d05760a8c01a85e900d218ec25084470e7e142c0cc406980d61634590803500d21ef467382e70ca60254694924c812b042c21786af05aa040404a8f0889b3012446b8cdb11161692217caa715c6136458242bb88220aea20bc1ef1e110f3e4c88f09064e3cfa156c4d1055a133a1bac319210d0db67d983311e650d061978fbe862f0c5c1968fc88677263c79a42d58e223eea15dc5cb085e0d82114c9111a5a0aea0fac375079e07d41c4900c83eb22cc5cd416b800a17bc035816b006a16520b5c5ef05ce05ac0fa822900d6163416a84b90bb61ffc47e8199043e1e4c145839483eb08a4035858d02d617bc17382d5006a12e435881f5200e0664285840307f606140d580af1ed2185c3ed83b30c2a14344a7422980d6)) (q (ReplayFast.packedGroup 6 0x942118c8dd003a08c22d8c25f01b6094446e84a9095e08142698d5c82434dac01082eb081a4ec41c881210cfe1a1c2d8878d0f0a237432d45b1a762097c06d85eb04a20fe459787bd23a9048600e857d08060fec8d280990a2a06140b7825f19b220ac25a80ab1eea020c090449d8bc21e7a206c0db05d64ec401080370132045408b81270ece45f40eb825126221dea202c4e516710f66258801d07b21272175c0db004200dc048809905d6077c36181b3015e077c1288565081a19342bd42eb80420e64128900307320d4401b8099022a03c404887a50af50a76058932b05390a9e2ed859083cb019c2b086df112e068a010c02101b5015600e84048043026402a8021072207941289167043a0a9c9ef87b4854f1f8400e82052502276431e402183ca008402a421d895e12b43cf402184a217ac909919107323c6416282eb0041079602a81e527620fe43af87e10722094400085b1043a0a9c694830525024fea2d8c1e500aa4ec41fc875f0fc209440f485eb23aa01e473087cd112e1e5c19cc4ad05950a7603c930683cb015412885eb03ca0fe41cc919123aa08041a880791cc2020c0b4809720de15ea0f2c9c304a247ec14e85eb03be47ec206405583ca0ce42d881df071a10ac8fd91ed04a217ac3d793fd00aa0f1a2d8c33903ca075c12889c3127a46442d282cb003a12bc25685f10ab211220f2c33903ca077c9d8838d085647ec12889c327be1fd20f2c33903ae00841cc86df059617ac16284a3095a16c40f2879910d50ce620181df27620e348fd872f04a2270c14e40218672086c00290831c8e3cbc85580211f59191e323928a81ff1e343c280fe905746fc31c80b309de067a323c6471c85209e1a483ce8f3316645fb879881030d2c04081c28fdf0874112448f8fde11bc24747d5939e0e623ccd13d090e399a397c5eb0fa91bce3d987bb0f31146628c852f22dd17c62f8911288bb182422e463d80ce18f439746358952459c8dc440783d2014c00f43af8f2e1bcc3cf4237846e0eba1dec067080e1ba2040c081077a18d4335434799ba1f320ebc34703ad207e380917c902b4c44128480f8d5e13ba318c95b146115564ac846311a511a6318855508d113663dc87af09b106860d082ea90130a347de86231f751fbe728847121791f2626d8c368ecf100c1fc85db0ebe2db20f2c0052149074e0f281d2839f07943b381cf145d1e2e0dc80fd0ed51d9e0f281d315a91d8e2be8cc28c4f189c7d7862921691d768138fba89ff005c27f84fa8cdf28e433743d58fce0f523a3c093019513b660c84ed15610c4e1898f2a87c70804995436b9c1a202472a41d787c60daa07fc67f01fd074e0eb81d285773cbc15d8fac8d03004c00f868101390da615385610e3e1a1c1b443d587aa1b1a395c72b12210da6009836880533b348608f350052432235cc209073111062208747177d1a8638c868d12210cb6000821884733ed4851832b1e6907568c987c88193075494280cc818f1cec1968c28818b031406480c6846f08dc74082391c4d0c5e18b80d88d031ae407e45d5800a17522dbc0050b6d012e3c5804a8c37186c340449b81264d9202ac1b300a90ae633682b8881f07b44cf440983d627021f4c06909350cd603088e6842f07ac10b428583d20a1213bc0d304ed079e18e81e683830704204876681b303641f4833487a70f4c7d74153a5161d740a9873287b3257c275413987b2103c09c45c9900e496a275c76520d90c5e18b85c907fd0c5e350876309d61a8418b876287d313ac44840418082387a1e9d09f05223b1a05fc0bf0fdd063e35c818e83430fa40d083d3166d1f2604280ca87d71ec492843df87be0f4c1f58c448197044c088801e8193032c0648e048d5f19a468c92c282bf057c85140f7860a0c0c07b92308b9b1734357893285d706841758bfe85730ae47b447578cd23da21ecc3d902711abe14882791d6d173674f8f9f04fe3f92197c7c918510c8e197880f064626a4787432386460c8478f432f8d5e17347ee832f1e1917de3d88756865b0cb42fb8323064e3f9239dc73b17bd0cb62fb832d1fa91cee39d873d22ed203e192831f064e3d823e4c24307122a4232dc65b04a106fe0df87c92371051e24084831cd102160a38084901746e4268869f08b920261988e18900f1b8c07d816080e301c486346e1808e238a2fdc6e1219114fe2698db50a7d00a601490c682c31dac30091b88097133c268804b02c1008601085fa818f393c0638ece8a57434479c852b21b5200e1cc87ffa39227223e7d06f09a61e9224cc4990f9d1fd63d88d748fe305e40b788188897002c22543b7869a0edc3e647ef8ed613523f6c4770b4d1f963f28a1d09ce309a3f2c4e909ca286a170c01f0ed60b823eec64727b511663b5807b09a1108e128839e8833108c3f6429d8aca0a72112d3df24d2089205bc9cd016e02ec22c4225883241bc30182248d6705dc35947db80a20bec6ee8f18881b10341c687d59212094211dc23b1f69110622083c28fa707e415e47cf948229642de8a4e8acb0e342b240c5a1923bf40628e7a8f87467c29291c08f7b07ac10282b7134d1ede128839127bd1eae1a493fc8f530c5415d8fa88f4b4c448e493de8f430d441cc453f89a2133c05c8f12817b013c1a780bc883349a483784190a7e0af204ac2010129) (q (ReplayFast.packedGroup 6 0xb7e16f9006831f019c0c743e983da201a1d2c3cb0f5105fe394817e86eb18dc1d242e7835630943b542a78132145492682e709790a6e2488168841b1c045b641e5a2fe007400987e30f2e1bf43a84153894237ca063c3ad245a1ccc0048d4c818708341ea84ef018e01a4030815301861d2c69e866903d627242c885f701fe001427f83cf049e1bdc1fa82f4818f083403480c307aa13bc0a9874b054e0f540a9820d018613bc030805f09d6137c0f281a50e96031a0f2c66903ea07ac31a816905c22c8404183752459030e1ea84ef041a054c1f481e5242601a412580c309d60ec414d43e980d219a40f5878d05ba0fa4209935b1d1216341cc805115290f5631c822e841b113c106866903ea47b406f81a90a161a1c0ed83f907aa10ec15b821687ab19a40fa91ed07a908362179213089e19a40fa820d07ab34f40a9845307aa016a229c0210729113e9ad80da841b10bc06f81a7041a036a21dc2c3041e08044bb839f00b508360f584650d0e34f40a9935b075a01e404b91670b960be4106442f89de18e4165441380d2092c02f80af07620b4c69487d487d319a490983f304d20eb493243d58826054c010825686eb1d7c20986a3093224042e2843a85af0eb487042c5a19e3ed48579095064e07ea159d18d07520824182429b8cd209ac9be824b002e002404192c326b607ac1cc87db02c2069419f41538c6e13bc44186370cd207ac3c3815307521b6415981f305360adc40742b3856618dc0f5866902a61aa422383a90db201a402f88830d5e02bc169838a82a718dc30787870efe00040fe88830cd234f40a98609101e09ac00b89cf14990ace31b84ef110607ac15980db26b60eb42f5915d0b450ace31b84ef1a7a1f6431681eb0cd20e9444183b1101e09ac00b830483fb02bc30d41538f1e1c040f586370fc219a43bf86a10e320004159868d1a7a203c13580830f9a18240a98b09002e001433d8a4d03fa28dc1c8823307d10ace31b8669101e09ac00b937d149a0e4433642898c0205a213fcea31f4609fc874422f800a0a8a0d2c0050546015602a84470c1600d41178289045e01541ba8055088e180c65f8573045d015616b8035045e01a402a8ccf051215cc837866c80ab01a416b8035045e007402a93b10722049c0d2810b060a1cfc162861305663ff460a86de858b049c30b8289022a100c28187430589015603482d7006a08bc00e8c77085e185c14483d5152a0e343bb810b00aa200c0028c151e7e1cdc79d442f83d6377c2b9858d095e18bc23582b487ab01a416b8035045e0e6427f83d485130a242c643d592f61b2216bc22f0e420b5a1bac7210b210b5e00e8c770b3a10ba131c055021508be00e842f0b0e31b42728c6e80533ed479a8375005106fe0c481bf000a120c2408e50837f1a7c267844f0312193c117825104c5062634f84cf08a605a449c83d50b86180c306869f037e05a4267864b237202d40c4880505ae1a221eac53b0d3e133c227845307a9062634f84cf08a605a42e1853b2372113c32581bf07aa06ac0d9860d0c062b840c489010d11170e34f84cf08a605a457091648a771a7c267844f139114d625782a283134cf40c444e3831a12c43cd4499a656193c9b443ff81b20ffc2e185bd093231cc2718c988a673e042408f78861b0c342c145118d8e1a5c4a344dd866207ea1c3c96f09ba139c608432f836606ac0c54193832643da0cbc5c7032d0b8e9ef82e2861306ec049853483ef13fc3dc87c10cea17da0e4c1830f3d06ee00281bb03ee0e1c0e485331b2107260dd884b070e364404381bb061235dc0dd81f7063607ec10d8069039106ee0dd83870ca506ee2c881bb0f8a152419743879aae0e1a0aec00513123b3c14a90d8805b03940ae853b005a20021efcae1008e19b21edc66f0a21006e057801a879b0f7c1ed8c0f079a300a1edc3db07ca2ffa36ec7e70e8a1c7c38e93bd0d06102215cc4cf057213420dac6dd03691e2e3c58f4d16251e2e080919c8e530074671447388e61ca20dec6cd037916b61c58cbf059515b62d6856c8f0735e44e4471b8aa64c021b8c79106e1162631b919b20da09041b84583a1fe120487c4353849601a21a0c35312ba0d02197c5711391090e197824306fa0dec55243898e360e242c18588871330a41c48c068ef7168c4eb47698de61b1222fc7b108bd1cc63af8d0c8e5f358c054437383e60dcc3c092ff0a59050e50c8bcd182e306c0a18c008cdb093c034426784da099c306866d0826102a378c7cb0f2d1b3e019844c8ce7075c39843cf8e9616ba0dac1b5079d198612b805a8cb747849db933e8cb3024c1f6464d819635521e9c1f306e607a432c410d8d9e039408641ad80d2016a061c591018612c425585dd1356001419f866108ee0f4a061c4b1035a2c84255801d03be030c2c885db237e23d41c5463d80d2036a00dc06901bd0036006801b02310b5e3c184b4859f0b5c16788c724fd17c600e842f1ae20dbc4c2801d085e0dbc3e48c3a8883258c03343438f660d0a1e1c441078516c6035805a89ef1f341a686f0881b17840c843d9a7be1da410c4121824239421a8c1b30f1501064088041052213da1a3c04f09810bae1a8834684634cac3518672824304cc79d4021a6d600841758391081a04842d8801d022e08c434385db09d6036c254816907b2) (ReplayFast.packedGroup 6 0xe641288013239e48fc1f68d7480ff137c3b283bd04a248fc328403d8d0e19fc03f80dd00fa0a2c90a817902de1e340e18111007a19043da411180264cf408840ff8d0e19fc06e807d0516004c90a80ff02f205bc3c686b303860446128834f05ba0e6207fc07d01fe00dc0bb822081ff178403f84b500fa04fc2f08765242a0b5c041875f10360b0c374919080ff127c03e84a1095e1a1425580dd00fe1d948dc808591e20cfa03fc54900fa1a1425784a100fe19fc31c828b01ba004c1fa817902de1e343c287332586070c0079325014615b4239820106961194372861a80ff00ec06e8013010a25c409f817902de194c00f88f1007a14ea03ec07f0956037434284af23260fd403e84af007606cc009843102220b9c376407f800a1a1406e807f03020de41d6815f11e202e499e8e4880ff1a1c33f86850bc20374009919307ea01f425a897100fe23c405c84cd0e3a03fc346864c851706b490a839505160e7a03ec07d0e650de601b881b25ca03bc0fc935a86df03740098464863b02a41a482fc854f037490a868511d909d6002827485371a1447840719f6a3cd403890ce851f1f0c21c919e84bf00ac08640dd83b6026406e80af0b1a08942f0919307ea10dc4b841c983020722124c0db01ba02c40d24225813241ec0d280da836f00140db42238f5e1f8c55d41ef87ca16fa0ecc211009e1b220e8c4af0fce0736002851082370a3c11240e38c6e1e1c33f86090751033e99e82568183166446f409f898208a200dc09f00362e9c2cc8a8280bb171406f401b803a373400d80c1019e0172060c1d903a22bb202ec01b013e001420f887710ea230402e8aed1536030427286a30bfa1adc2da8677053605a41538aeb09120734535405d8036001420f8873105a017432a8599049207bc60c40cf86f20e12060c5e515b9027e00d82f3013e00140608e490c7648f406d40c1818202bc1a9805f05a64f5c6f940c181824f5c2b5909481830d8c1b28201082d027e179801b082a027c00280cf06c603041b240cf81b602bc067932b057a0694061898c819f036c1a99095034a49a4061897c813f006c179809f000a033c100802101c641bc08d90951c8a11b4849411b882a17c472684712175038e1b284d309461bba067c021082d027e04f801b05e6097c057821b00be018406a811b019e4cac1d8800505a639dc68a81a50c7e0e841e09025219e421c85d8f3501c60c7428788290c89033e06a80cf015e097c030811b06a602441e0857506ca016411140cf815e08041d88d150f82033a1b2c36f15820d94558437b8e961642060c20101820e221b7c37b06de2fe220bc0af076217dc15e40cf80be018406742f3953616645f5401b80361314179859d17d90bce00d852b27622da43f48bcd03be105c00281ef085a10ac8d48bd50a062f641798fa8882f14ac9d8801b179a13145928101022e2da40028416803714ac2dc81df2762006a2dcc8f9098914ae62985990989148e29585b91e6e148c2994751840a18b23a2cdbd049d016602c87450a660c642c147458636219a1afc42306bd1cfe92382508b7314ac292853d21a906be5cf8ba9172606bc4fb443f92e210fc4c644978b72125a108c5b90421140e2dc85028e5316e470744738b7211ca38fc5b90fe115b62dc856c81ff16e407f40218b72008227bc5b909ed11762dc845c810316e404041b58b7206d21dac5b9076908c62dc823085d716e417543b78b720eda2a0c5b90a810d862dc83608a5b16e4296414d8b7205320b8c5b902e110462dc84108b8316e42e0466b8b7219aa2bac5b90ae905562dc815489b316e426c46718b7219c20e3c5b9038d17a62dc85e883c716e40f141958b72065214cc5b905311c762dc890084e716e413940a38b72028a11ec5b9047909062dc8240809f16e402747178b72245a37bc5b912611b362dc88f4807b16e401e46098b721822364c5b910191b0e2dc8812844316e411044378b7210da359c5b9109919d62dc890e8cdf16e448445f38b7217ca08dc5b90235194e2dc890481eb16e407a46418b722062205c5b90815171e2dc86c28b2716e43e641c38b72070a2bcc5790b26161c63f457995ea15e457645bf90ca139c3df416582ca0ea20e0c1c1188e16fc64285c7190518d63b789fb09d22eea316d1f70c35185e2dc862c8c1703ac03445f7803a1a8c66e824e8bbf1f84380902e83d318dc0f486d91a260ea43bf87870001091e2dc82468467086c034823285734da404182b88bb34c4409384068b9712047ae43219eba12047ad431f80761dda185c31f06160c84785423b890a08ea2e4c06b1c9116262dc85888b8b17140fa860d000a034c0588641091d1716069808b0756121415a45c384ae094421d823f0395041e0838a7a8b7300146c484811b09159623790be8a771dac26845158bee13ea285c547155d08461a782108a07007418088450b7203cc2f944ff8a7e23c224cc5df0bb22c2224bc1b1035206e42ba834b24620c020dec73523920c120ddc8211172208c01583310d9a125c0de40eb837603aa241c1eb0ef50d1e3e2834688b3002c27f41d3872201a20e7c1d3039d030e00e80c2813b00dc04e8177037624ea208c77d04ad02f620880bc88a7180438b444f83da172221dc56504ad10be018845886c300dc359400d801a0d82209c7b704ad))))) (q (q (q (ReplayFast.packedGroup 6 0x48541cc91c914722d3c2f3818d0256206c1cb8250825701e469d820114ed03ce0028001019e1c0437e87050a2e178410d80dd002648543d892e10e6204ac0a1872d15520c0c4be814101e606040b98d3b245a01e4285803907ae15bc3e780fd114d050e00080cf0e02272209ed08b1f7a0c6479e412b850e0e62086c7890f02164a079c97d1f5642440c0816b03f5033e06785e100e2000406e921501e6043403c81910f121e042c991cf01090436049900681e701c400080dd242a03cc803862b02e605f43c487810b2601f404240f381e6033c2f0807100020374009921504da1834302875b25fe19c420587e1120e095c39083df02ba25f42d4853106ca16ca079c5e100e2000490a881b25ca0fd4398861905d201e43f092ff04d604348eb8aa907e1033e2f080710002485435280cf01e64bfc095826d04d6043430c412ba00e060431540f38002037400987e10dfe1d04120873104ce1e0431540cf81ba500c06740d9800a4bd2042c25704a209043d040718002021403885e11aae12f2063c4991a3e460a038c0dd00260004038867b242a031c079919104ae03648e78e6081e701c406380850d361a8c12880d91d12103206cc0010db20374972844b060d031e04280710d46206c2e89006810b01c400080d90c0e18ec079808502560604063412b810a05f40c380dd0026000434f869b0d5219ec90a8dd90bd21f1c07a81c71d1604b4095807b108103ce351901d25ca0c1c07985e1068637642f440c7967e037400980010d464074972869f0d361aa433d8697000a485404283cb030e0a3c06340d981ba004c00086a3203a4b9434f869b0d5219ec34b8005242a180436b8b3f010a0f2c0c3818101b248f414741118cda1ab206cc6d90dae0014063c389028605ac05ec51b07310216351901d0c5501c606e808500e22eca042c071049e178468f82f5200d01c62f08d1f00e2044425c40718bc21eec00080dd242a0d0c0b9817d00e21a7419b807d108501c61a1817d02e60374042825100e204f2042c34302fa03740b9807d8c822b82038c25118c219d405e402f805e0b247d7402f805e00ac798404f85760e941898f0880031784000403da5ca1a949ac4001809e1a1400080dd00e2485401e804f002601f43f088970e9101f66b185ae809f00f43cf807d07ea013c042918323a22722042d241051600f402781290002037403892150ac61e7c3628d6305fa0fd41e58b3f0a46050c2ae893904ad013e038828b0f3e0fd401e804f27fa093a027c001007a037403892150ac61b146b182fd00fa1db40ab8aa9212e42747d58f2d210218cc29e825e800300040e480710d7612e2000c0dd00e200f41458013010a031c96180d90f1a05bc0bc8785049e095c11e804f000200cc1b786c30d0e126c0b240d98eca021401e828b01ba036426a84cf0952464a06cc24f04ae014c99e40c780e200f414580dd11fe4b92042c0dd00e20c0406392e507ea4d6c04240c781b201c496180dd242a0c0401e828b0436004c063818b0d9e0932063cd6308ae285c06390cf0a5e43220c5c67f0f1a05bc0bc87850a5a119411e40d980e24b0c06e92150602358c01e828b0436145c06380dd11e1031e16284af12e101c601e828b1c4601c401e80050d461a6406e92151a662aa4478909480e31784063807101b245fc8ed40d9818e1a1403840c78bc200f414593150402490426f83f5139501c601e80dd242a01c41fa80c715524c9447880052129031e038803d0bc20374009807d112e1c7203ec7e10de101c62f084df007a037490a821f1552001484a908f23161f9201ec0c700e20b5c146807d007a0a2c90a85e10ac60364086c1ab0a960b0a06cc18b0a963472063c2d700fa48541cc80dd0602358c1fa803d018e02a48c1834d069615c42f085591aa9031e03e898a80e30b5c1fa807d007a48543c6878500e21f0427b800501520e64396839c80e30c0416b80dd000a1c7401e828d0f2a0fd4145868700e2004c06388f10fca180405486e30ab1031e4b885d1056e32543994071851a0b5c180868701ba001438e803d0f2a24a41fa828b04361db40ab80d9018e04344b880710ba20adc6e940c7818e111c3f2831d04a1036629c84b506d203642648df286031a148a986c485af0a3401e840c851b00141bc83f5051a460c1c282d7030e158c180803d051603743b68157076222bc8c1852300e21d8406c85a7017634ec25984cb08c218ba1d8d183094601c447884d3099e1eac39f428d85ae0de40c38301007a0a2c10d80dd02ae001405487e501523ed48438f350bf60a34424438586f201f490a85e915320e621bcc49d05af178425780dd0602001401e828b043614e41b487e505ae0b521b4d0cf1e6a42bc26e8fb486031a143f18769110e1b0216fc04b04a10b5e01e87ec821b17ec03890cb219e3ed479a91e10c4a00ac198810d210d01f603e80dd06d1031e2578431018e002c4b8830100ff02a43f2407d8ac21784920403d807a01f42b0803d093a0fd42f081c900fe12ec088d22d200d03fe027825080ff48541cc87a30ffd01f63a7845e808b011499e403d81ba004c33f8687007a1f8416e403d851601fc12585e1007a137c3b280ff022601f406e8013242a46441cc88430d5e0d3c103871702ee0b7a03fc5e1007a137c07f81130d0e0374145921500fe) (ReplayFast.packedGroup 6 0xd8c081801d049e4ffc12b410586c64ef4664410380d20d8c02d408f83b64b8c033808f0322044c0c740f78f1629840838a82803f026c049864b08aa116400f40f398ea11ec2db40d79392273c06b8d74813b010c26b4045a39e011499e80430139037600e80131ffa13ec24a8ffd0ae206e492740cf803a004c17040c980160f82063c1b1035206e492786cc814742c40fd8fb6813f07745544081919a065c52985bb14b100ce019933d0e3e045203ec00506fd01c66e78ae0803700c48e78d2f114601f2008c0110dfe028a008c00b0036004436c875f0fe607f41838017259e18aa008c00b0036004404f800b242601c400d800b0f3a020400d80110016027e06a819881030ce406d40718fc200e68c88422803700440d3800b0db21dfc06180f7078e460c909808101aa0b32008c00b2426007436c807100361e1c3bf80c30022053424b803903860f1c8c1808101a60b32040c0db03a6200a01cc0c3036619ac06f846700d1006e00d86d900e2002c3158083007217140fa8671020a1c2a01cc08107dd006e36c8071001618ac0cc80390b8a006c1f7407183fa02bc413401b869607b421b82db010100460f68601016206d2005c00b0f261e043c8809f041a1e2448386ff0022006c91e900680371e4c3c08791013e08340058789120e1b6437f81ed083a168c00d80fb23060f6c323851280371e043c8809f00161bfc3c48907002207b436c8601178e0ee4231862e80231b641d980a5002e120a005c09f0dfe1e4c3c08791041a1b64182800b236e33148f08cc70b4a0fcc1d9919700020f2c28f80050022007400d844912ca15e42d9868f09ca0b3c6ad847b066500463c987810f22027c10691e10db2331c2d28cc50dfe0c1400591b70f12004422e83b300e2155204fc09f198a1b64182800b07e60ecc3c9879103da028c385877507322aa44e48103094607da051c7050b21027e4e4872d021a28e48e491830f261b6407d809f0a264a2c856870b0c760b2a04fd1c90db203ec68787890f0228e4304872d021a07b43c880c7127e2e0c38285ed0c0232fc1c085c3073d01ee0ad8f3480e31b640008725060a1e243c081ed00e201ec37f858e80f7000406e872500e2027c3c491c30db20c1405383f3170601ec8ee8355019d027e3c9870503c901ee03880dd0766474c3c4800123861b643928305014e0fcc5c187810e16001431d812b0146091c6d040718002037439280a707e60ecc043879300e2460404f80f30dfe04c4934928d1ac62c2414782f300f630fc1198b7917562e4c1be823317562ea45c989f707720ad43eb80a108fe032203dc09f0f26000406e8725076604c493480f30c061b6418280a703da0d2410a825700f612ca098c0f30dfe027c00080dd0e4a01c436c830507661e24098834906ae0dcc98981ac82631bfc39291810db20c141f983b3010e1e4c3c483cb046604c408682bf076e1cb46b1824f11b60a3c0d741318e4a1f044af87d3057a00c40dc835e81e7027c03886d900021c9418280a70f261e243c081ed0e16241c33d8005096601ec4788e74813f027c038c6d90002037439283b303da1c1403884a30072058407940718e0a1b6400080dd0e4a0c1405383f30f261e243c081ed096601ec0a188ed00e204c47d88df280e3124c038414383da01ec38286d9060a1e2412883570402078c159412b849e0d2c06740dd80021b643928306819f0784364407181461ed201ec01d00261072000d21501ba004c0008071007a01a402d8395073e1d043f087010dfe1be409580cf0286164c205875b02be175c107862c82bf23f4119862b0332083c69d40cfa42a01c4034805b073e00f43f080ce828704ac01e90f2825701c406e921500d2016c1cf8001007a004c21386f90dfe1d041fa810d0cf6168c2e880f391e2022a067c5e10e61027e31d923c807b00043c8877f0f0e1e3c03880dd0026485404f8191232a033c1ca839f07a21c1c38083370e32500c01e8f1307fa4eca067c0710359027e0388069054e0e8a04ac09f0b81011e1278257008e0cb2038c00100e218dc3c8877f0f0e1e3c06e8013012a064409f8669019e1b648cb840906ea19243958c950b01033e038866900021e443bf878701ba004c40d86af04da033c2c985ed0d49033e33486370f821b4c3a88408812b0004038877f0f0e037490a80cf012a03cc0bb816d025608f400287910d0a057c127877f00260e64120867b11e104ae00080f300e2037401b84a91d162d3c06792e507fa004c90a846501260d641c8880281e704ac079800100e21e4406780050c6e0374009867f06ea057c47887e50c02050636c804e825703cc00080710f221e3c0c680cf25ca001406e8013242a12a40af8377025619ec662804f142d04ae3c8812a81e71a140384095819e4b9400080710f221e3c06e8141019e00040388637006e025407941418c6e004c3ef818d237639dc2d182030126026c36b86d90d0103ce000879101ba4854079812b87322aa413a40f38c6e1dfc3c380130cfe1a82067c00100e218dc3bf878701ba004c90a935b075a19a4350881b0db21024102872b154101c600080cf0e022724000807101e604340cc862b00f2033c38080dd0026485422c812b07e22aa451c8de10136101a095c0cf01e60374009845925060004038810d0c56066438086fd0bc2)) (q (ReplayFast.packedGroup 6 0x18d4977890c82bf18d4001415b82260bb20abc7e1112e164a0a9c3cd0de9053608b800104c104ee0eb8403005504d692681a4814302848db40eb84560f5c0e140df800a077c0018249000a000c07580c303be171406f8353053a0692075c0eb026902360f6808c826b0ad4080c0050902000a075c0050006077c29a824881b305a40d24075a1d209fc13c82911d7501564788002805701d4037802b00a901d601580d900de03b447840718e8a01aa015c02900ce04040158075088600d425184ad0c02265c03885590a0a13f43b5880a80e3128c4cb87c1006a152435e807101de1f74217408d81aa02440464075820200d4251899701d500ae08080d9005200d40338d57182a18ec2a684a3132e00ac0c493db00e21f0403a407189f60244038407580ce01d417084fb0a2a049c9708778820303640cc40eb82d2019206cc4af01b1039e0d288f081b30cfc0028481214d0276261808f806a491c8e7857a8117423c39e90a680df0014001402b8bde134436b86d906a100a60148321006a10c49eb800503320d0485484ad043a42ac85287710a7a3072014c11700520264022402980d200a42c680350052019c30e81db086217cc02a8296805300d4226402786422ef4192830f1f85008e024809c8007000c0b3806e8007432c01380030116433c9eb82a280171b64005870c80073ed4011808b219e0a8c31d80031e6a151c86380e70a9a432428b821b219618a40479095005208e418c90870db2002c1f08391037a196c2b3810114dd00a6865862900463cd4015808b219e0a8c2a390c701ce15348648517260622b443e881d0052224c25190c10b42161c27a408f826a08d2045c08b011e432c39b806900463cd47da8331185218cc29b821b072225fc41081bb1172431c9ea83f6811f008c37383ce8117059c7264027890e3932011d0cb0546008c39b814c80470a8c01184af0546009c843808b00763ed4865848704ca3934024815f0032103a045c03b0e35009e151802302ae054c7da90cb029a18a418d93d5119e20949f48027095e3b32011c1531f6a432c31490cd02b6433c39b808f210e217c9ea88cf104a0a540118ecd1c9a04ec06c808b00d2428c03c80eb0869023e86590cd05463ed40b2854f052a11bc76690bb02ce3934024831f165e023c9234167890e432a0b2c2a300764c020afd0cb219e1cdc84a874b1061056e6ab82a282af086c03483be82a70a8c6ab90cf0a5e147486490c709563c144c6414d9aae433a0a5c63b0a15050e8dc866508a504f6343801326d204f46b1814302a617ba0a1d369027a1be437e86d70286496c6aa41439ac6054a09ec7910f0e10ac0d584d1026700140a941099a52443207dc23309fe0efa072c4050aed02ae2ed878f06f5029675784750902443a046c3c101a615d203dc997127100a603d8ecc800702340148002811b00a44c64003a19a177486480010006433c3b88fb50e26131a001c09900264dd486685dd0a2e3cd40008fb5000642bc2ab80a5011a1a4419d8239063203b484a817d02e6421c20c91e1230603ec49f893d076a0edc3e982e712bd000e01580990bba432428b81570a8e128c863814b2182039c2d082932146006c726813302122bf43fe857f000502967da85171e6a42bc2ab808d06760c6484a908723c2074c73a40299f6a177428b8001005212bc2af90af0c6e02340e2833b03a2162484a40299f6a1774000903b125200a42af87130886262c4b886dd09dd00a605586fb0c6e3ed428b8029215e12d4046866706761a2484a861f1936107412040298942151c014843f12e2005c05240ab8f064872046c1fb043611f4037c0691c99009604681908033491c0248035002e0064012814d01ca00940349247029a3b2c74a80ab04960124169806f04363b4c4d1865d0332386c76684b900aa059c25f82811d0e1234744802b11123b0441283191881009600c8017248e012401a8025094203960618596804b491c05580691c36092c02482d300de31d4803898d0d76066402a84b9097e0a0414f81671d120e842d4802501ca0a543118f871f663ea432184330cba079c4708fbe81cb01a410d8143218a422c09e80e5115a207407088850bfe0bda0a6c49500aa3b320a1d01509024022098cf73222a45b473d9171044e45ca095c3490fdd044e193830c820f0c8c3398c28820b14648b6851d22e5040e33e89ac81a33d542408f52819b01a416540a18eb20b7204fc1851355015e10d8233235a01a4002848e802b00041b181dd020a005402b836307f60f3400290ab214e1ce42844057813e040c1b180ed1936093c10481f3020a0774002801d1606130c95b82430142052433e81cf0dd6188417d8cad07920f2c12c8083055624ac41f91ff0ff221bc12b927f00ae0344270817f180a0e0c627409f820a0d8c04f401586c607740828aa9002a040c000824f1c46041c07682730f621654384877903d20d742ee81b1035206e44948c2501260a1200ac10502060d8c0ee801d002600043e08aa90e1204a400a888f0195005634c836303ba04141218aa9003a2c0c08986930206005434587c10142093c12b81f300ae0ac441f87f903ba007407681e9039e0d7406680871251044e082800125e104161b1801d0026041408986151359044e082801d00260d8c089860d1359044e3108104820f) (q (ReplayFast.packedGroup 6 0x15e44a809f0969013e016801311e218e401484a1009e015c0d980b9008a05cc031803f00f60942031c4d300c617bc327823f033d018e8c6806280af00b447880130c7200a425091b90c021b2c83680010d3e198c0278045095612bc25f800502e61f949539255036e02a42ea836d1f8e0cc47ca8fb71f7201cc42384f2809f00b447884a109a618e402280050cd213bc9ac8e890002002400b811500fd011601680450c7212bc250806f11e2134c25584eb027e1d5c8dc4045805a001402a802d000a00fc00182cb04964cac3f28341267a01148e780bd027d00b601f802d0042015c25780df018602642f585890f2248c40d089e8805b015c01f805f01a60354254806f034a05a44058077000a1ecc3e0809901aa034c06f803f0dee0e64046802d01520654027402d811a12c4048809901aa034c37b80050f661f04257806b005a06ec07282c080d7030c0e5840302e606542ef822b02c625b202bc06f1642030c06d81a5252a089401f80df027e100c0b981cb0d0e1e140f683c1254e0be43008157073101063078209031900fe037808f007e128400285c8807f027404780ab121a08cc3d6803f0d0619f464d87270a1900fe019808f01562434119809d0cfa00fc0208f6904d24d640a881e10362070a020c03f013a1a1402084b107b9010604780ab121a08cc3d680cd095e0e2a01fc0ab011e2434119809d1936015c01f806b00ea0d240b78040807f00fc119808f01ae03349ac800f073e3c4c88640d782fa0762066c233000a023c25a81930dc208ec388403f84661eb433e800504de05240b9813f007e12bc6a94057813a19f4258805704de05d409f40578bba023c4868233013a326c00280cd00ea0d241a7817102aa015a066c2330356065c3f385908157027434b88d1257a0e7a04ec08f11e218d40bc84a10199024e0d0875f03ad010612d84af00821732047c63d095e033203ac25d0fce0e6a02bc04f070d011e16a848506d50106020848500e900ce0118033071e015c1c980df020900ce00282a30052001401180df0fd61b1c00986830e2a183c93084c3011e00cc07f8233021e34b46ba403384a210ec06b40298046037c0028055045e1284019838d00f60154269802905bd00ce06f8069029900a621d814c8047008c122921f1156198401981188047024c01492ef0cc2024c01483d520da1a24333802302d2011c5708065006a12d2049d1bf0fd6184c301860f0e2900a60d6866100520014049800301ce069404e4093800a198465f8df2808f12ac0234029805218dc3a54029a74206ac5cc80130fd2198404986670cc619f4361850109ae00a2023c4a5008e2e643f4801323ea06ac0818c35237200a2023c0ab0222011c3878119800a0f3a023c61f033a1a0c0ee87eb1936100438a81ad23ea498402381a905f60b1a049c7e90125044608c85dd0222037c99182ca822304642a885db0a8a1294258874b022200743f580050d8e000c353869726a504468df80b302b2030c68280db1642163493281df0c7a05ac3d886410222156c6f441598b6216b415684d30f9e19b421d41198232045a0a6c0fb01fd04660c292510fd21642082c00501ff059400140f182fe1fa469c402da1ae42d485390891e76189c01640bf817e139c2748b04817f274c27289d08067112c01940bd8106160401140af82b2122a04ac2ed02b634da02cc059030e0c9c0c540938d1a1d3201ec5cf24cd003604c800d012602541cf803d072a06040bb818325c6019c0b68037037a19640e14095830205dc0c1800d25c6019c0b6830902ee05b40c0800d00ce03fc3a3403d8fce074432f86bf0df61c0c01e409383020034033809501260d8204ac18102ee060c00692e300ce00dc05f80df03024b64014c8f100dd003605e800d03021842006c029001a180c034923d0595003605e818100ce00dc00681c71aa21692006c16d0302060c9dc817702da00a40e9800d045a1504119815e801b003405e8d2902ee05b401481d3006e4c040c08183015e02ec478817b012902be0e18d2d058502560fc80f1020a13b2006c17702da00a403480bd006e053400086b50e821d0ca018395001a025436a8755059500a605e8177006e088435281190052000435a80af089600a46ab82ca815f0604033816d02ee182c057841080531a940c080670052182c0104029817a00dc6a881190e6a06040e99301030601bc01487610b3617d42bc402980de02f401b8d51030205dc11081d32602060c0b682d1095e072401486df134a073c05d84131a520d12014c0290dbe0f141e640bd806e354405e8d55030200dc1f5893683a703b400e84af008a0b2a0e7c3ff0b36285a0e3c09307ad06f600981f90ed608b402a4197868e065a0ddc27700d1033e34b80ce836306c4108418d8c2606320dac08d00d106be27c8766834f019c0ea4197845217020c9c0050eb9063e66d8814831b180c141418b86220ca478541878a66160c1878058810302042748192814f004c478849124a6053c3018443096a061c3dd8b530b56029c9874187892246ac02681b309e1053e248814f054a18040b08367088a1d4c8df84b280bb017406d417f81be34120a1c601037e050a0bcc53f046505ce1fd800107f105be3348cad04d105ae06d8b210669059e1e9821e810b02140864113867a044c0ff8fbe82cb) (ReplayFast.packedGroup 6 0xd6c34b80bb053200ac9278683094a0b2c0098001267a0f9c0e2837a801700540218049003a004c000804b0c9e4c44005835b0f9e128499e83e70b210056034800100b5002e83786970ad21c7495e8001003a095c0388403002a0292003c4a10c720004003844704ae03ec31a4007800e111425084ab0536004c31c800b0bde04f4267853b148a141432b400ba48e18e400980070cfe0a6c25084d300160004356400b8c9e1e9436d9310800f002c250863920da46fc478804d088a15f40098161024e12ac003802d09de12bc01381390aa60324011400b91e2127c01284ab000e12bc250863920da466c2779227004e02040058138800f12bc25080130c7241b4255803b11e2001c8dc403b895618e483684af0942127c1978376804f1284009863920da15f425584af00b2009c22288f102c205148dc4027894218e42558059095e41b447891b9065e00ec980802680b318e4250857d0956009c02c91bf20da000403d844511e200b4026844f07d2114449c8257011901ee2558639233641b4250807b0382489c18b407b886212ac0008035046e095c31a4059802600ec077816111e1009e0478059004e18e4000924509421f941c387a700f61f3c356408f804e000403784a1003a042c0b48d33131501660008023004e01643a58c2880b3009c43d4025804a00fe250867d003a000401180270c7200fc1c386970f4e134c92781bf018e469c05c827105c6491c12985b0804b12840138639016615f40128289000a042c0014025804e1f94257863909de25c2011c023003a0004038809c8047000401184af095602540138025011e016425085470a2e06443f281d710a10256441805909b200cc55d4059804a12bc013879100b1023e0478025004e18e422380430f22128400984ab095e00043fb86b5130e10f44f78b8116f22dec2de80c4811f0094257802700b31f9419f4025895e18e4012844701b5009601380250e02262a012c0c3095e04fc25584af00020092013c001012a016404d80270f2212bc255808f004b008c012408f8026000404a8059011e026c01387910fee128431c83710afa050c4788630813b0004330408f80de023c04ac0011aae0014089408f8002026c0138059011e025204dc30b01a20cac18a8fc0812b000402c87910a521c22047c4c30002151c664808f0f22165422280dd1391023e2408468811b04c411b863480ff30d492640778796024c0d14075835e207a039c79d01260c82035c679177d018e2cf904d0d6216ec58f405784aa41bc2474025804a100a028c0e90da1013e12b8d3880970004127404789ca000a022c22b0509010e0008256807f1d2c39d8095185100b605380808053162c2bc401f8cf60432004c40319ad001e05c832f016a032a000c009095e00a401680010956012c0238c9b00861a0c00e8007127200fc9e6801f034d00fe014801d005a002400084ab095e001c49c80471936010c0c8801f8066013a004c02d0052326c0258e8f003e0114025803f0052326c021802d0002007400986970012133c927800d0136138c3b58173157604ac17f82510312188200fc0450096011c014803f098600b4341867d003a004c1cc801f031e0e2a00fc11f025a15cc8e48fc71612007c3fd4045808e0114014404b800a012a027c0391575012e25082a2808f00a488688d1000a012c1788046809700a4886800511a2141a023c0470052074401f801d096a09440038938808f00a401f8c9b000e011a021c02900864d6401f801d00961a5488692bd0d723252025c04326b200fc0148c9b001e19f4041892b003a116c64a8047139e0862021c0290d3200fc95e91850086152c8e94043805200fc8c28699257a010c2a58424808700a40168007007e461434c92bd0d0600741cc88430552080499e81b9042e138a015c4a124d219a4495400980521a5c886803f257a00241f18398801300a400e8009000e24e411740178cd20b92004c029007e1a5c363910d257a005c0049359073200ac1284017805200fc12886970d8e443495e8007019e005c9ac839900570d24111813e800f00fc015800704a2082c1038053009e0e2a015c02b008600a4019804a808700a401f824b0cfa00b4341802b009200740098001071a01446a0854305f605cc0a9402b808600a401f824b023a01240078007005a000464d84c30a864d642908033009e350409182fb079a00aa027c0290c7219f400e801300660e643f380a0808f46143f38391065900b60148685005a011c20181d7000a0bba025c1cd0fce0e62023c029007e00b41c980458fd604bc288402d807e011412884a1000a00b43fb87cf091d0116019813a805b0014014867d094212bc01f8c9b04a200b4327906f0c421a5c269892b257a0f64091813e805b00a400184a1098600743d38387005a00ec42a81090af500b602380028053012c2508029005a00fc2c4804504a100b602584a1005a001403d8054809700a4016801309b200141658055000616243f28791027a038c91f8140808b00b400280550052185c09e86d70f9d00a60028003009e00b4478802909520114995808300c501160278005007e092c7244029805a1f9402788f1008a00a400284d300e601ac02b80a9063a08fc02540738cd24d6c74484b5013e1cba035c02d009e011401f82510036018e21084770325)))) (q (q (ReplayFast.packedGroup 5 0x1f443b6808700de00b401584e5016223dc01784911769002600e8d2b0fa21db400c8087006601bc06f8005005a25942728b971bf201ac6688585176a00245c6404181be00ca01fc06f002e051a01dc033000201d41cf40338066005c12b403580c62ee43588bb48067005c02d402f80d60a845df402d89ca2c6a015c06f003a17e2014c017248d009e23c806e804b005c9b5402380de0074131401981b6005e00280170002037c0018023034a0064590858d0e52100c0cc4019800a005c00181a50162008c00c806900be018406f822f182a128c048809909a2202c40b840300ce13ea011c22f002e006406f93d7182a1c044014019800a005c00180010046006425684a3004a158c06c4025802e008c00c809901be04ea00cc0050006092400b8001200e005c034824b000a000c0d2932b0356008c98380190571008e011802700d2018406a80d30132171a011c01700020014404800300d2086c125802f0046009c06a80d3036a024405481f1004a20740f58a7701c20f041d080f50a4e028c0fd80512109009e00280170002000c0118025002e000425b8005000601a4125808326560692012c2b5004a11dc85b402588ee09f482240239f7611dc7d74017800a000c00b8c35034a04d4012866d02d2125400b85010162386c034802300c2007432781670bb24f5c3b185d2804b06940b48495002e04d428080b12356386c011806900c2001410f866d0bb207042f18ecf1f7209ec82580c302b9008e00b806900c2001406a80d30122000c66783c1034a0494012802327be19b2012c0050006069403f8016804702c499280eb016d005e11780170046001400e86eb008e33b200bc1df002e00141248002802f005c0348ccf0cda12bc0118035003a009c0148213056a388c1048024805312bc00290dd00d2333c00180d301aa136c0da8091095a128c87e860b0782435c8618f3b01ea434c29280ae804f005c33680050006034c257846b004e1aac85f81b50122128c83788f70235005e00280031a0a06943d98016804f00746768022804b034c06a806900f2011469d4023800a040484c4017894605a2005c07703ad001e0058006802b15e401480c0802703b4005c013001604cc3d34013802a01bc341801d000a00042618cc926a61a9c14d80330026022c064800b0716015c2238553007d004e0f788ca8017007400085b100164c44025400b8002008c1c083e3002e002c00e8013008247248e880ad0dc600941d48667249e06cc9668306804b000434b86c70fc6130c09483e3002e326c43c819d003a18dc12b933d020e4ddc1dd402380020074009804b0c9e014c988906f27be) (ReplayFast.packedGroup 4 0x5e0008054802b000400d401180022252005c00100d900260328001804a000400b80330012008400c804108061e0400880910bd609440e58e61010900060058033002e0024010800103be47ec9d8838d242617ac12885950cdd002e0198017001200840cd822e80030064019801700120084000822f095a00543a1800b007d00560198017007208bc0198019002e002412885eb1386019c010814b073203f410384288017075c049879c801300cc020839f002e00140208009002a002c0eb83a68017007400a80170bd60104037803b022e002c01185ca801700cc00081a10016004478c401d802a005c4e1803300820e5416c8001003e075c049800b003a090200fc0050012005c1d3401d8cf61bca00ac04107f2100c00c80090076005404880970fc21d7c01983950e46005c4e18573003e00742038232803b00cc00e82af05d61dca00fc033005a08c4044400981e200ac00c80330122000400b80b10012129c25688f70756009c1dc4009805e005c4e180090066000408b8395073e03dc16c87230fc201cc00f83ae805f00ec004402d802e17ac5c5400980120074695806f09ca2efa004c0f10eda00241e180350b6a11040158033000200740a78443007900260198001002e00240ef805c801300244b2876d0836006403c801d1a56)) (q (ReplayFast.packedGroup 2 0xc0008013002e1204008800b0241005e63a848500f9004e0018013026e0042009cd5700361d2c21e804e8023004c00c400d8026005a005c00d006e0044005862a801f003c86e84871ca5003e86e800f00521592007d0dd08f642da003c00f0179000600282a300060004003401b800201c200cc001017d) (q (ReplayFast.packedGroup 1 0x3400386a301f1002e002800a801f00140058015000700040798c750006121c03e4003800a003c0148c750006004414a8b60802311ac764400b9c92) (ReplayFast.packedGroup 0 0x4001800f0c56002c01880050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32448 : (runProg 6 (evenMask 217) (s32448,get4 s32448 0) p32448).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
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
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h86 h88 h90 h100 h102 h104 h112 h116
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32448 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R Z7263 u82 82),(R u1 Z5 1)⟩,⟨Z948,Z4783,Z948,Z948⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5525 u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2524 49),Z6722,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3639,(R Z7489 u88 88),(R u65 Z237 65)⟩,⟨(R u22 Z1085 22),(R Z4929 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5840,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2790,(R Z6878 u116 116),Z2790,Z2790⟩⟩,⟨⟨Z471,Z4002,Z7632,Z471⟩,⟨(R Z1282 u90 90),(R Z5049 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2115,(R Z6160 u116 116),Z2115,Z2115⟩,⟨Z3003,(R Z7020 u104 104),Z3003,Z3003⟩⟩,⟨⟨Z714,Z4466,Z714,Z714⟩,⟨Z1409,(R Z5234 u90 90),Z1409,Z1409⟩,⟨(R u44 Z2248 44),(R Z6364 u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3210,(R Z7171 u116 116),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3493,(R Z7309 u88 88),(R u1 Z37 1)⟩,⟨Z973,Z4827,Z973,Z973⟩,⟨Z1644,(R (R Z5573 u90 90) u112 112),Z1644,Z1644⟩,⟨Z2541,(R Z6754 u82 82),Z2541,Z2541⟩⟩,⟨⟨(R u15 Z308 15),Z3746,(R Z7513 u88 88),(R u15 Z308 15)⟩,⟨(R u22 Z1102 22),(R (R Z4962 u76 76) u112 112),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u102 Z1956 102),(R Z5869 u112 112),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2850 127),(R Z6913 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4094 u76 76),Z7688,(R u15 Z518 15)⟩,⟨Z1300,(R Z5088 u90 90),Z1300,Z1300⟩,⟨Z2141,(R Z6200 u82 82),Z2141,Z2141⟩,⟨(R u127 Z3050 127),(R Z7054 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4638,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1447,(R Z5288 u112 112),Z1447,Z1447⟩,⟨Z2300,Z6446,Z2300,Z2300⟩,⟨Z3229,(R Z7198 u82 82),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3545,(R Z7399 u88 88),(R u1 Z104 1)⟩,⟨Z989,(R Z4885 u112 112),Z989,Z989⟩,⟨(R Z1737 u38 38),(R Z5659 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2597 49),(R Z6790 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z356,Z3829,(R (R Z7539 u88 88) u104 104),Z356⟩,⟨(R Z1179 u88 88),(R Z4984 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z1978,Z6030,Z1978,Z1978⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6946 u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z630 15),Z4142,(R Z7730 u116 116),(R u15 Z630 15)⟩,⟨Z1362,(R Z5144 u112 112),Z1362,Z1362⟩,⟨Z2167,Z6246,Z2167,Z2167⟩,⟨Z3101,Z7095,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4737 u76 76) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1494,Z5310,Z1494,Z1494⟩,⟨Z2358,Z6546,Z2358,Z2358⟩,⟨(R u127 Z3257 127),(R Z7215 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z179,Z3589,(R Z7437 u104 104),Z179⟩,⟨Z1063,(R Z4904 u76 76),Z1063,Z1063⟩,⟨(R u36 Z1819 36),Z5751,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2719 49),Z6829,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3875,(R Z7566 u88 88),(R (R Z405 u88 88) u104 104)⟩,⟨(R u22 Z1196 22),(R (R Z5032 u76 76) u112 112),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2039,(R Z6104 u82 82),Z2039,Z2039⟩,⟨(R u113 Z2956 113),Z6980,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z692,Z4250,(R Z7780 u104 104),Z692⟩,⟨Z1393,Z5191,Z1393,Z1393⟩,⟨(R u44 Z2191 44),(R Z6294 u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3162 127),Z7127,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4761,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1513,Z5461,Z1513,Z1513⟩,⟨(R u102 Z2394 102),(R Z6620 u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3291 127),(R Z7239 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,(R (R Z7276 u82 82) u104 104),(R u65 Z20 65)⟩,⟨Z952,Z4802,Z952,Z952⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5538 u90 90) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),Z6730,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u22 Z259 22),Z3670,(R (R Z7498 u88 88) u116 116),(R u22 Z259 22)⟩,⟨(R u22 Z1089 22),(R (R Z4933 u76 76) u112 112),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z1871,(R Z5848 u112 112),Z1871,Z1871⟩,⟨(R Z2801 u86 86),(R Z6894 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z481,Z4038,Z7642,Z481⟩,⟨Z1287,(R (R Z5053 u76 76) u112 112),Z1287,Z1287⟩,⟨Z2122,(R Z6170 u82 82),Z2122,Z2122⟩,⟨(R Z3014 u90 90),(R (R Z7039 u82 82) u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z718,Z4494,Z718,Z718⟩,⟨Z1413,Z5244,Z1413,Z1413⟩,⟨(R u44 Z2252 44),(R (R Z6390 u88 88) u116 116),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3216,(R Z7176 u82 82),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,(R Z7319 u88 88),(R u1 Z42 1)⟩,⟨Z977,Z4847,Z977,Z977⟩,⟨Z1655,(R (R Z5582 u90 90) u112 112),Z1655,Z1655⟩,⟨(R u49 Z2545 49),(R (R Z6761 u82 82) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3761,(R Z7520 u88 88),(R u15 Z320 15)⟩,⟨Z1142,(R (R Z4966 u76 76) u90 90),Z1142,Z1142⟩,⟨(R u102 Z1960 102),Z5960,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2860,(R Z6929 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z555 79),(R Z4100 u76 76),(R Z7698 u104 104),(R u79 Z555 79)⟩,⟨Z1304,(R Z5103 u90 90),Z1304,Z1304⟩,⟨Z2145,(R Z6210 u82 82),Z2145,Z2145⟩,⟨(R u127 Z3061 127),Z7081,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4698,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1467,Z5295,Z1467,Z1467⟩,⟨Z2339,(R Z6482 u116 116),Z2339,Z2339⟩,⟨(R u63 Z3238 63),(R (R Z7202 u82 82) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3560,(R (R Z7404 u88 88) u104 104),(R u65 Z118 65)⟩,⟨Z996,(R Z4890 u112 112),Z996,Z996⟩,⟨(R u36 Z1770 36),Z5706,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2633 113),(R Z6796 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z369,Z3842,(R (R Z7548 u88 88) u104 104),Z369⟩,⟨(R u22 Z1184 22),(R Z4995 u76 76),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2015,Z6042,Z2015,Z2015⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6950 u88 88),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4174 u112 112),(R Z7738 u116 116),(R u79 Z647 79)⟩,⟨Z1369,(R Z5168 u112 112),Z1369,Z1369⟩,⟨Z2171,Z6256,Z2171,Z2171⟩,⟨(R Z3120 u108 108),(R Z7100 u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4743 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1499,(R Z5420 u90 90),Z1499,Z1499⟩,⟨Z2367,Z6562,Z2367,Z2367⟩,⟨(R u127 Z3261 127),(R (R Z7220 u82 82) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3595,Z7443,(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1071 u86 86),(R Z4913 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5821,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2733 113),(R Z6836 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3879,(R Z7581 u104 104),(R u1 Z426 1)⟩,⟨Z1200,(R Z5036 u76 76),Z1200,Z1200⟩,⟨(R u36 Z2049 36),(R Z6116 u88 88),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2977,(R Z6985 u104 104),Z2977,Z2977⟩⟩,⟨⟨Z696,(R Z4374 u90 90),(R Z7795 u116 116),Z696⟩,⟨Z1397,Z5215,Z1397,Z1397⟩,⟨Z2229,Z6312,Z2229,Z2229⟩,⟨(R u127 Z3166 127),Z7135,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4766,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u22 Z1517 22),Z5489,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6664 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3297 127),(R (R Z7245 u82 82) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,(R Z7288 u82 82),(R u65 Z25 65)⟩,⟨Z964,Z4812,Z964,Z964⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5562 u90 90) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2532 113),Z6746,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3688,(R Z7502 u88 88),(R u102 Z277 102)⟩,⟨(R u22 Z1093 22),(R (R Z4952 u76 76) u90 90),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u102 Z1899 102),Z5855,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2826 63),(R Z6901 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z492,(R Z4050 u76 76),(R Z7653 u104 104),Z492⟩,⟨Z1292,Z5058,Z1292,Z1292⟩,⟨Z2133,(R (R Z6178 u82 82) u88 88),Z2133,Z2133⟩,⟨Z3018,(R Z7043 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z722,Z4510,Z722,Z722⟩,⟨Z1429,Z5260,Z1429,Z1429⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z6398 u88 88),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3221,(R (R Z7185 u82 82) u116 116),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,Z7349,(R u65 Z62 65)⟩,⟨Z981,Z4856,Z981,Z981⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5600,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),(R Z6772 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3765,(R Z7525 u88 88),(R u79 Z335 79)⟩,⟨Z1154,(R (R Z4972 u76 76) u90 90),Z1154,Z1154⟩,⟨(R u102 Z1970 102),Z5994,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2878,Z6935,Z2878,Z2878⟩⟩,⟨⟨Z579,(R Z4114 u76 76),Z7710,Z579⟩,⟨Z1308,(R (R Z5111 u90 90) u112 112),Z1308,Z1308⟩,⟨(R u44 Z2149 44),(R (R Z6222 u82 82) u116 116),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3071,(R Z7085 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z747 79),(R Z4716 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1471,Z5300,Z1471,Z1471⟩,⟨Z2345,(R Z6524 u116 116),Z2345,Z2345⟩,⟨(R u127 Z3249 127),(R (R Z7206 u82 82) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3566,(R Z7410 u88 88),(R u65 Z129 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z4896,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z1809,Z5732,Z1809,Z1809⟩,⟨(R Z2645 u116 116),(R (R Z6803 u88 88) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z378,Z3854,(R Z7553 u88 88),Z378⟩,⟨Z1188,(R Z5005 u76 76),Z1188,Z1188⟩,⟨(R Z2025 u104 104),Z6058,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2932 49),(R (R Z6956 u88 88) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4198 u90 90),(R Z7752 u104 104),(R u79 Z658 79)⟩,⟨Z1376,Z5175,Z1376,Z1376⟩,⟨Z2181,Z6270,Z2181,Z2181⟩,⟨Z3124,Z7107,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4747 u76 76) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1504,(R Z5428 u90 90),Z1504,Z1504⟩,⟨Z2380,(R Z6574 u104 104),Z2380,Z2380⟩,⟨(R u63 Z3266 63),(R Z7227 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3615,Z7451,(R u1 Z201 1)⟩,⟨(R u22 Z1077 22),(R (R Z4917 u76 76) u112 112),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5826,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2744 113),(R Z6845 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3884,Z7596,(R u65 Z441 65)⟩,⟨Z1235,(R Z5040 u76 76),Z1235,Z1235⟩,⟨Z2095,Z6130,Z2095,Z2095⟩,⟨Z2984,Z6992,Z2984,Z2984⟩⟩,⟨⟨Z704,(R (R Z4406 u90 90) u112 112),(R (R Z7827 u104 104) u116 116),Z704⟩,⟨Z1401,Z5221,Z1401,Z1401⟩,⟨(R Z2238 u108 108),Z6342,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3194,Z7144,Z3194,Z3194⟩⟩,⟨⟨Z888,Z4772,Z888,Z888⟩,⟨Z1529,(R Z5504 u112 112),Z1529,Z1529⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6704 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3325,(R (R Z7250 u82 82) u104 104),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3464,(R Z7292 u82 82),(R u65 Z29 65)⟩,⟨Z969,(R Z4819 u90 90),Z969,Z969⟩,⟨Z1627,(R (R Z5568 u90 90) u112 112),Z1627,Z1627⟩,⟨(R u113 Z2536 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3733,(R (R Z7509 u88 88) u116 116),(R u102 Z288 102)⟩,⟨(R u22 Z1097 22),(R Z4958 u76 76),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u102 Z1906 102),(R Z5863 u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2841 127),(R Z6906 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4066 u76 76) u90 90),(R Z7671 u104 104),(R (R Z509 u76 76) u90 90)⟩,⟨Z1296,Z5068,Z1296,Z1296⟩,⟨(R u44 Z2137 44),(R Z6192 u82 82),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3036 63),(R Z7049 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4538 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5265,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6416,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3225,(R Z7191 u82 82),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3538,(R (R Z7380 u104 104) u116 116),(R u65 Z68 65)⟩,⟨Z985,Z4880,Z985,Z985⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5629,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2573 113),Z6782,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3823,(R Z7530 u88 88),(R u79 Z344 79)⟩,⟨Z1171,(R (R Z4976 u76 76) u90 90),Z1171,Z1171⟩,⟨(R (R u102 Z1974 102) u104 104),Z6008,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2883,Z6942,Z2883,Z2883⟩⟩,⟨⟨Z586,(R Z4119 u76 76),(R Z7716 u104 104),Z586⟩,⟨Z1341,(R Z5134 u112 112),Z1341,Z1341⟩,⟨Z2153,(R Z6230 u82 82),Z2153,Z2153⟩,⟨Z3086,(R Z7091 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z751 79),Z4730,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1481,Z5306,Z1481,Z1481⟩,⟨Z2351,Z6538,Z2351,Z2351⟩,⟨(R u127 Z3253 127),(R (R Z7211 u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3575,Z7432,(R u36 Z159 36)⟩,⟨Z1023,(R Z4900 u112 112),Z1023,Z1023⟩,⟨(R Z1813 u100 100),(R Z5739 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2669,Z6818,Z2669,Z2669⟩⟩,⟨⟨(R Z401 u104 104),Z3866,(R Z7562 u88 88),(R Z401 u104 104)⟩,⟨Z1192,(R Z5010 u76 76),Z1192,Z1192⟩,⟨(R u36 Z2035 36),(R Z6092 u116 116),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2947 113),Z6971,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z688,(R Z4238 u112 112),Z7765,Z688⟩,⟨Z1388,Z5184,Z1388,Z1388⟩,⟨(R Z2185 u108 108),(R Z6284 u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3151 127),Z7118,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4751,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u22 Z1508 22),Z5447,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2384,(R Z6592 u116 116),Z2384,Z2384⟩,⟨(R u63 Z3270 63),(R (R Z7235 u82 82) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3619,(R (R Z7471 u104 104) u116 116),(R u65 Z226 65)⟩,⟨(R u22 Z1081 22),(R Z4922 u76 76),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u36 Z1831 36),(R Z5834 u112 112),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u22 Z2768 22),Z6854,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3976 u76 76),(R Z7617 u104 104),(R u65 Z450 65)⟩,⟨Z1273,(R Z5045 u76 76),Z1273,Z1273⟩,⟨Z2108,(R Z6144 u104 104),Z2108,Z2108⟩,⟨Z2992,(R Z7006 u116 116),Z2992,Z2992⟩⟩,⟨⟨Z709,Z4426,Z7838,Z709⟩,⟨Z1405,(R Z5228 u90 90),Z1405,Z1405⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6354 u88 88),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3201,(R Z7157 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z926,Z4778,Z926,Z926⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5514 u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2509 49),Z6716,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,(R Z7255 u82 82),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3418,(R Z7264 u82 82),(R u1 Z12 1)⟩,⟨Z949,(R Z4799 u90 90),Z949,Z949⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5531 u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2525 113),(R Z6724 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3641,(R Z7490 u88 88),(R u65 Z239 65)⟩,⟨(R u22 Z1086 22),(R Z4930 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z5843 u112 112),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u102 Z2791 102),(R Z6884 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z472,Z4006,(R Z7636 u104 104),Z472⟩,⟨(R Z1283 u90 90),(R Z5050 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2116,Z6162,Z2116,Z2116⟩,⟨Z3005,(R Z7034 u116 116),Z3005,Z3005⟩⟩,⟨⟨Z715,Z4470,Z715,Z715⟩,⟨Z1410,Z5236,Z1410,Z1410⟩,⟨(R u44 Z2249 44),(R Z6368 u88 88),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3211,Z7172,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,(R Z7310 u88 88),(R u1 Z38 1)⟩,⟨Z974,Z4835,Z974,Z974⟩,⟨Z1645,(R (R Z5577 u90 90) u112 112),Z1645,Z1645⟩,⟨(R u49 Z2542 49),(R Z6755 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3756,(R (R Z7515 u88 88) u104 104),(R u15 Z309 15)⟩,⟨Z1129,(R Z4963 u76 76),Z1129,Z1129⟩,⟨(R u102 Z1957 102),(R Z5870 u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2852 127),(R (R Z6914 u82 82) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4095 u76 76),(R Z7694 u116 116),(R u15 Z531 15)⟩,⟨Z1301,Z5091,Z1301,Z1301⟩,⟨Z2142,(R Z6202 u82 82),Z2142,Z2142⟩,⟨(R u127 Z3051 127),Z7057,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4680 u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1452,Z5289,Z1452,Z1452⟩,⟨Z2319,Z6454,Z2319,Z2319⟩,⟨(R u63 Z3232 63),(R (R Z7199 u82 82) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3550,(R Z7400 u88 88),(R u65 Z115 65)⟩,⟨Z990,Z4886,Z990,Z990⟩,⟨(R u102 Z1755 102),Z5660,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2598 49),Z6791,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z359,Z3830,(R (R Z7543 u88 88) u116 116),Z359⟩,⟨(R Z1180 u88 88),(R (R Z4987 u76 76) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z1998,(R Z6034 u82 82),Z1998,Z1998⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6947 u88 88),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z634 15),Z4146,(R Z7731 u116 116),(R u15 Z634 15)⟩,⟨Z1363,Z5145,Z1363,Z1363⟩,⟨Z2168,Z6248,Z2168,Z2168⟩,⟨Z3110,Z7096,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z757 79),(R Z4738 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1495,Z5311,Z1495,Z1495⟩,⟨Z2360,Z6548,Z2360,Z2360⟩,⟨(R u127 Z3258 127),(R Z7216 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3591,Z7440,(R Z188 u76 76)⟩,⟨Z1064,(R Z4906 u76 76),Z1064,Z1064⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5817,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2727 113),Z6830,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z406,Z3876,Z7567,Z406⟩,⟨(R u22 Z1197 22),(R Z5033 u76 76),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2040,Z6106,Z2040,Z2040⟩,⟨(R u113 Z2958 113),Z6981,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z693,(R Z4354 u112 112),(R Z7781 u104 104),Z693⟩,⟨Z1394,(R Z5208 u90 90),Z1394,Z1394⟩,⟨(R u44 Z2192 44),Z6298,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3163 127),(R Z7130 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4763,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u22 Z1514 22),Z5462,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R Z2397 u112 112),Z6622,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3292 127),(R Z7240 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R (R Z7277 u82 82) u104 104),(R u65 Z21 65)⟩,⟨Z953,(R Z4809 u112 112),Z953,Z953⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5539 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6731 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3680,(R Z7499 u88 88),(R u22 Z261 22)⟩,⟨(R u22 Z1090 22),(R Z4934 u76 76),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R Z1892 u38 38),(R Z5849 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2806,(R Z6898 u116 116),Z2806,Z2806⟩⟩,⟨⟨Z483,Z4042,Z7643,Z483⟩,⟨Z1289,(R Z5054 u76 76),Z1289,Z1289⟩,⟨Z2125,(R Z6172 u82 82),Z2125,Z2125⟩,⟨(R Z3015 u90 90),(R Z7040 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z719,(R Z4498 u112 112),Z719,Z719⟩,⟨Z1414,Z5245,Z1414,Z1414⟩,⟨(R u44 (R u36 Z2253 36) 44),(R (R Z6392 u88 88) u116 116),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3217,(R Z7177 u82 82),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3508,Z7332,(R u1 Z43 1)⟩,⟨Z978,Z4851,Z978,Z978⟩,⟨(R Z1656 u88 88),(R (R Z5583 u90 90) u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2546 49),(R Z6762 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3762,(R Z7521 u88 88),(R u79 Z328 79)⟩,⟨Z1150,(R (R Z4967 u76 76) u90 90),Z1150,Z1150⟩,⟨(R u102 Z1967 102),(R Z5962 u82 82),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2871,Z6930,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4106 u76 76) u112 112),(R Z7702 u116 116),(R u79 Z556 79)⟩,⟨Z1305,(R Z5104 u90 90),Z1305,Z1305⟩,⟨Z2146,(R Z6212 u82 82),Z2146,Z2146⟩,⟨(R u127 Z3062 127),(R Z7082 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4706,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1468,Z5296,Z1468,Z1468⟩,⟨Z2342,(R Z6484 u116 116),Z2342,Z2342⟩,⟨(R u63 Z3241 63),(R (R Z7203 u82 82) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3561,(R Z7407 u88 88),(R u65 Z126 65)⟩,⟨Z1004,Z4891,Z1004,Z1004⟩,⟨(R u36 Z1771 36),(R Z5728 u112 112),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2634 113),(R Z6797 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z372,Z3847,(R (R (R Z7549 u88 88) u104 104) u116 116),Z372⟩,⟨(R u22 Z1185 22),(R (R Z4998 u76 76) u112 112),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2016,(R Z6046 u88 88),Z2016,Z2016⟩,⟨Z2912,(R Z6951 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z648 79),Z4178,Z7739,(R u79 Z648 79)⟩,⟨Z1370,Z5169,Z1370,Z1370⟩,⟨Z2172,Z6260,Z2172,Z2172⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7104 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4744 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1500,(R Z5423 u90 90),Z1500,Z1500⟩,⟨(R Z2373 u38 38),Z6566,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3262 127),(R Z7223 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3596,Z7444,(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1072 u86 86),(R Z4914 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u36 Z1824 36),Z5823,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2738 113),Z6837,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3880,Z7584,(R u65 Z434 65)⟩,⟨Z1201,(R Z5037 u76 76),Z1201,Z1201⟩,⟨Z2050,Z6118,Z2050,Z2050⟩,⟨Z2978,Z6988,Z2978,Z2978⟩⟩,⟨⟨Z697,(R Z4378 u90 90),Z7796,Z697⟩,⟨Z1398,(R Z5218 u112 112),Z1398,Z1398⟩,⟨Z2235,Z6316,Z2235,Z2235⟩,⟨Z3175,Z7136,Z3175,Z3175⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4767,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u22 Z1518 22),(R Z5490 u112 112),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6670,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3299 127),(R Z7246 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3460,(R Z7289 u82 82),(R u65 Z26 65)⟩,⟨Z965,(R Z4813 u90 90),Z965,Z965⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5563 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2533 113),Z6747,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3697,(R Z7503 u88 88),(R u102 Z282 102)⟩,⟨(R u22 Z1094 22),(R Z4953 u76 76),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u102 Z1900 102),(R Z5857 u112 112),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2834 127),(R Z6902 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z503,(R Z4054 u76 76),(R Z7657 u116 116),Z503⟩,⟨Z1293,(R Z5059 u90 90),Z1293,Z1293⟩,⟨Z2134,(R (R Z6180 u82 82) u88 88),Z2134,Z2134⟩,⟨(R u63 Z3024 63),(R Z7044 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z723,Z4522,Z723,Z723⟩,⟨Z1438,Z5261,Z1438,Z1438⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6406,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3222,(R Z7186 u82 82),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3530,Z7351,(R u65 Z63 65)⟩,⟨Z982,Z4857,Z982,Z982⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5605,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),(R Z6776 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3773,(R Z7527 u88 88),(R u79 Z340 79)⟩,⟨Z1155,(R (R Z4973 u76 76) u90 90),Z1155,Z1155⟩,⟨(R (R u102 Z1971 102) u104 104),Z5996,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2880,Z6936,Z2880,Z2880⟩⟩,⟨⟨(R u44 Z580 44),(R Z4116 u76 76),(R Z7712 u104 104),(R u44 Z580 44)⟩,⟨Z1309,(R Z5112 u90 90),Z1309,Z1309⟩,⟨(R u44 Z2150 44),(R (R Z6224 u82 82) u116 116),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3075,(R Z7087 u88 88),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z748 79),(R Z4718 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1478,Z5301,Z1478,Z1478⟩,⟨Z2347,Z6526,Z2347,Z2347⟩,⟨(R u127 Z3250 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3569,Z7412,(R u65 Z130 65)⟩,⟨(R (R Z1020 u82 82) u116 116),Z4897,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z1810,(R Z5734 u112 112),Z1810,Z1810⟩,⟨(R u36 Z2664 36),(R Z6804 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z380,Z3858,(R (R Z7554 u88 88) u116 116),Z380⟩,⟨Z1189,(R Z5006 u76 76),Z1189,Z1189⟩,⟨(R Z2027 u104 104),Z6062,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2940 113),(R Z6957 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z659 79),Z4202,(R Z7753 u104 104),(R u79 Z659 79)⟩,⟨Z1377,Z5177,Z1377,Z1377⟩,⟨Z2182,Z6272,Z2182,Z2182⟩,⟨(R u63 Z3127 63),(R Z7111 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4748 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u22 Z1505 22),(R Z5430 u90 90),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2381,(R Z6576 u104 104),Z2381,Z2381⟩,⟨(R u63 Z3267 63),(R Z7228 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3616,(R Z7454 u104 104),(R u1 Z213 1)⟩,⟨(R u22 Z1078 22),(R Z4918 u76 76),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R u36 Z1828 36),(R Z5828 u112 112),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2745 113),Z6846,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3885,Z7603,(R u65 Z446 65)⟩,⟨Z1236,(R Z5041 u76 76),Z1236,Z1236⟩,⟨Z2096,Z6136,Z2096,Z2096⟩,⟨Z2989,(R Z6994 u104 104),Z2989,Z2989⟩⟩,⟨⟨Z705,(R Z4410 u90 90),(R Z7829 u104 104),Z705⟩,⟨Z1402,(R Z5222 u90 90),Z1402,Z1402⟩,⟨(R Z2240 u108 108),Z6344,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3197,(R Z7154 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z917,Z4773,Z917,Z917⟩,⟨Z1530,Z5506,Z1530,Z1530⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6706 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3375,(R Z7251 u82 82),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3465,Z7296,(R u65 Z31 65)⟩,⟨Z970,(R (R Z4822 u90 90) u112 112),Z970,Z970⟩,⟨Z1629,(R Z5569 u90 90),Z1629,Z1629⟩,⟨(R u113 Z2537 113),(R Z6751 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3739,(R Z7510 u88 88),(R u102 Z291 102)⟩,⟨(R u22 Z1098 22),(R Z4959 u76 76),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1913,(R Z5864 u112 112),Z1913,Z1913⟩,⟨(R u127 Z2846 127),(R Z6907 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4070 u76 76),(R Z7672 u104 104),(R Z510 u90 90)⟩,⟨Z1297,(R Z5069 u112 112),Z1297,Z1297⟩,⟨(R u44 Z2138 44),(R Z6194 u82 82),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3037 63),(R (R Z7050 u82 82) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4542,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5266,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u44 Z2261 44),(R Z6438 u116 116),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3226,(R Z7192 u82 82),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3539,(R Z7381 u104 104),(R u65 Z70 65)⟩,⟨Z986,Z4881,Z986,Z986⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5647 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),Z6783,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3826,(R (R Z7532 u88 88) u104 104),(R u79 Z346 79)⟩,⟨Z1174,(R (R Z4977 u76 76) u90 90),Z1174,Z1174⟩,⟨(R u102 Z1975 102),Z6016,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2884,(R Z6943 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z618,Z4122,(R Z7717 u104 104),Z618⟩,⟨Z1343,Z5135,Z1343,Z1343⟩,⟨Z2154,(R Z6238 u88 88),Z2154,Z2154⟩,⟨(R u44 Z3087 44),(R (R Z7092 u88 88) u116 116),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4733 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1482,(R Z5307 u112 112),Z1482,Z1482⟩,⟨Z2352,Z6540,Z2352,Z2352⟩,⟨(R u127 Z3254 127),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3577,Z7434,(R u36 Z160 36)⟩,⟨(R u22 Z1025 22),Z4901,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z1814 u100 100),(R Z5747 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2700,(R Z6822 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3868,(R Z7563 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨(R u22 Z1193 22),(R Z5011 u76 76),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u36 Z2036 36),Z6094,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2952 113),Z6972,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z689,Z4242,(R Z7766 u116 116),Z689⟩,⟨Z1389,Z5186,Z1389,Z1389⟩,⟨(R Z2186 u108 108),Z6286,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3152 127),(R Z7121 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4753,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u22 Z1509 22),Z5451,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u102 Z2391 102),Z6596,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3272 63),(R Z7236 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3620,(R Z7472 u104 104),(R u65 Z227 65)⟩,⟨(R u22 Z1082 22),(R (R Z4923 u76 76) u90 90),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5835,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z2781,(R Z6865 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z452 65),Z3978,Z7629,(R u65 Z452 65)⟩,⟨Z1274,(R Z5046 u76 76),Z1274,Z1274⟩,⟨Z2110,Z6148,Z2110,Z2110⟩,⟨Z2994,Z7007,Z2994,Z2994⟩⟩,⟨⟨Z710,Z4446,Z7839,Z710⟩,⟨Z1406,(R Z5230 u90 90),Z1406,Z1406⟩,⟨(R u44 Z2245 44),(R Z6358 u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3202,Z7159,Z3202,Z3202⟩⟩,⟨⟨Z934,(R Z4780 u112 112),Z934,Z934⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5518 u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2511 49),(R Z6717 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3399,(R Z7256 u82 82),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3434,(R Z7270 u82 82),(R u1 Z18 1)⟩,⟨Z950,Z4800,Z950,Z950⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5534 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),Z6727,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z244,Z3661,(R Z7491 u88 88),Z244⟩,⟨(R u22 Z1087 22),(R Z4931 u76 76),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R u36 Z1837 36),Z5846,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u102 Z2793 102),Z6886,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z475,Z4018,(R Z7640 u116 116),Z475⟩,⟨(R Z1285 u90 90),(R (R Z5051 u76 76) u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2119,Z6164,Z2119,Z2119⟩,⟨Z3008,Z7036,Z3008,Z3008⟩⟩,⟨⟨Z716,Z4482,Z716,Z716⟩,⟨Z1411,Z5239,Z1411,Z1411⟩,⟨(R u44 (R u36 Z2250 36) 44),(R (R Z6374 u88 88) u104 104),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3212,(R Z7173 u82 82),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,(R (R Z7313 u88 88) u104 104),(R u1 Z40 1)⟩,⟨Z975,Z4836,Z975,Z975⟩,⟨(R Z1653 u88 88),(R Z5578 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2543 49),(R (R Z6757 u82 82) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3758,(R Z7518 u88 88),(R u15 Z315 15)⟩,⟨Z1130,(R Z4964 u76 76),Z1130,Z1130⟩,⟨(R u102 Z1958 102),Z5872,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2855,(R Z6915 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z550 79),(R Z4096 u76 76),Z7695,(R u79 Z550 79)⟩,⟨Z1302,Z5095,Z1302,Z1302⟩,⟨Z2143,(R Z6204 u82 82),Z2143,Z2143⟩,⟨(R u127 Z3056 127),(R Z7068 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4686,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1464,Z5292,Z1464,Z1464⟩,⟨Z2326,Z6458,Z2326,Z2326⟩,⟨(R u63 Z3234 63),(R Z7200 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3553,(R Z7401 u88 88),(R u65 Z116 65)⟩,⟨Z991,Z4887,Z991,Z991⟩,⟨(R u102 Z1756 102),Z5662,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2610 49),(R Z6794 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z365,Z3831,(R Z7544 u88 88),Z365⟩,⟨Z1181,(R Z4988 u76 76),Z1181,Z1181⟩,⟨Z2001,Z6038,Z2001,Z2001⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6948 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z645 79),Z4158,Z7732,(R u79 Z645 79)⟩,⟨Z1364,Z5146,Z1364,Z1364⟩,⟨Z2169,Z6250,Z2169,Z2169⟩,⟨(R (R Z3118 u108 108) u116 116),Z7097,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z758,(R Z4739 u76 76),Z758,Z758⟩,⟨Z1496,(R Z5418 u90 90),Z1496,Z1496⟩,⟨Z2361,Z6554,Z2361,Z2361⟩,⟨(R u127 Z3259 127),(R Z7217 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3593,(R Z7441 u116 116),(R (R Z189 u76 76) u100 100)⟩,⟨Z1069,(R (R Z4907 u76 76) u90 90),Z1069,Z1069⟩,⟨(R u36 Z1821 36),(R Z5819 u112 112),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2731 113),(R Z6832 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3877,(R Z7571 u104 104),(R u1 Z414 1)⟩,⟨(R u22 Z1198 22),(R Z5034 u76 76),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R u36 Z2047 36),Z6110,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2961,Z6982,Z2961,Z2961⟩⟩,⟨⟨Z694,Z4362,Z7785,Z694⟩,⟨Z1395,Z5211,Z1395,Z1395⟩,⟨(R u44 Z2193 44),Z6306,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3164 127),Z7131,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4764 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u22 Z1515 22),Z5463,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2401,(R (R Z6642 u104 104) u116 116),Z2401,Z2401⟩,⟨(R u127 Z3294 127),(R (R Z7241 u82 82) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,(R Z7279 u82 82),(R u65 Z22 65)⟩,⟨Z960,Z4810,Z960,Z960⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5540 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2530 113),(R Z6734 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3684,(R Z7500 u88 88),(R Z269 u38 38)⟩,⟨(R u22 Z1091 22),(R Z4935 u76 76),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R Z1894 u38 38),(R Z5853 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2814 63),Z6899,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z484,Z4044,(R Z7645 u104 104),Z484⟩,⟨Z1290,(R Z5055 u76 76),Z1290,Z1290⟩,⟨Z2130,(R Z6174 u82 82),Z2130,Z2130⟩,⟨(R Z3016 u90 90),(R Z7041 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z720,Z4502,Z720,Z720⟩,⟨Z1425,(R Z5254 u112 112),Z1425,Z1425⟩,⟨(R u44 Z2254 44),(R Z6394 u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3218,(R Z7178 u82 82),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3510,(R Z7336 u104 104),(R u1 Z44 1)⟩,⟨Z979,Z4852,Z979,Z979⟩,⟨(R Z1657 u88 88),(R Z5585 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2547 49),(R Z6763 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3763,(R Z7522 u88 88),(R u79 Z331 79)⟩,⟨Z1151,(R (R Z4968 u76 76) u90 90),Z1151,Z1151⟩,⟨(R u102 Z1968 102),Z5968,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2872,(R Z6932 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4108 u76 76) u112 112),Z7703,(R u79 Z557 79)⟩,⟨Z1306,(R Z5107 u90 90),Z1306,Z1306⟩,⟨(R u44 Z2147 44),(R Z6218 u82 82),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3063 127),(R Z7083 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4710 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1469,Z5297,Z1469,Z1469⟩,⟨Z2343,Z6494,Z2343,Z2343⟩,⟨(R u63 Z3247 63),(R (R Z7204 u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3563,(R (R Z7408 u88 88) u116 116),(R u65 Z127 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4892,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u36 Z1772 36),Z5729,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2635 113),(R (R Z6799 u88 88) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z374,Z3848,(R (R Z7550 u88 88) u104 104),Z374⟩,⟨(R u22 Z1186 22),(R Z5000 u76 76),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2019,Z6050,Z2019,Z2019⟩,⟨(R u49 Z2920 49),(R (R Z6952 u88 88) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z656 79),Z4182,Z7740,(R u79 Z656 79)⟩,⟨Z1371,Z5173,Z1371,Z1371⟩,⟨Z2179,Z6264,Z2179,Z2179⟩,⟨(R (R Z3122 u108 108) u116 116),Z7105,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4745 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u22 Z1502 22),(R Z5424 u90 90),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R Z2374 u38 38),Z6568,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3263 127),(R (R Z7224 u82 82) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3613,(R Z7446 u104 104),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1074 u86 86),(R Z4915 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u36 Z1825 36),(R Z5824 u112 112),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2739 113),Z6839,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3881,(R Z7585 u116 116),(R u65 Z437 65)⟩,⟨Z1202,(R (R Z5038 u76 76) u112 112),Z1202,Z1202⟩,⟨Z2083,Z6126,Z2083,Z2083⟩,⟨Z2981,(R Z6989 u116 116),Z2981,Z2981⟩⟩,⟨⟨Z702,(R Z4394 u90 90),(R Z7819 u104 104),Z702⟩,⟨Z1399,Z5219,Z1399,Z1399⟩,⟨(R Z2236 u108 108),(R Z6338 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3177,(R Z7138 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4769,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1519,Z5492,Z1519,Z1519⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6672,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3316 u112 112),(R Z7247 u82 82),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3462,(R (R Z7290 u82 82) u116 116),(R u65 Z27 65)⟩,⟨Z966,(R Z4815 u90 90),Z966,Z966⟩,⟨Z1606,(R Z5566 u90 90),Z1606,Z1606⟩,⟨(R u113 Z2534 113),(R Z6748 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z284,Z3701,(R (R Z7505 u88 88) u104 104),Z284⟩,⟨(R u22 Z1095 22),(R Z4954 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u102 Z1901 102),(R Z5858 u112 112),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2837 127),(R (R Z6903 u82 82) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4062 u76 76),(R Z7669 u104 104),(R (R Z506 u76 76) u90 90)⟩,⟨Z1294,Z5062,Z1294,Z1294⟩,⟨Z2135,(R Z6184 u82 82),Z2135,Z2135⟩,⟨(R u63 Z3025 63),(R (R Z7046 u82 82) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4530,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5262,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u44 Z2258 44),Z6410,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3223,(R (R Z7188 u82 82) u88 88),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3531,(R Z7359 u116 116),(R u65 Z65 65)⟩,⟨Z983,Z4876,Z983,Z983⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5606,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),Z6777,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3774,(R (R Z7528 u88 88) u116 116),(R u79 Z341 79)⟩,⟨Z1167,(R (R Z4974 u76 76) u90 90),Z1167,Z1167⟩,⟨(R (R u102 Z1972 102) u104 104),Z6000,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2881,Z6937,Z2881,Z2881⟩⟩,⟨⟨(R u44 Z581 44),(R Z4117 u76 76),(R Z7714 u104 104),(R u44 Z581 44)⟩,⟨Z1310,(R Z5114 u90 90),Z1310,Z1310⟩,⟨(R u44 Z2151 44),(R Z6226 u82 82),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3080,(R (R Z7088 u88 88) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z749 79),Z4722,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1479,(R Z5303 u112 112),Z1479,Z1479⟩,⟨Z2348,Z6534,Z2348,Z2348⟩,⟨(R u127 Z3251 127),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z139,Z3572,(R Z7416 u104 104),Z139⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4898 u112 112),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z1811,Z5735,Z1811,Z1811⟩,⟨(R u36 Z2666 36),(R Z6805 u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z390,Z3860,(R Z7556 u88 88),Z390⟩,⟨Z1190,(R (R Z5008 u76 76) u112 112),Z1190,Z1190⟩,⟨(R Z2028 u104 104),Z6068,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2943 113),(R Z6958 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z660 79),Z4206,Z7755,(R u79 Z660 79)⟩,⟨Z1381,(R Z5179 u112 112),Z1381,Z1381⟩,⟨(R Z2183 u108 108),Z6280,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3128 63),(R Z7115 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4749 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1506,Z5436,Z1506,Z1506⟩,⟨(R u102 Z2382 102),Z6580,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3268 63),(R (R Z7231 u82 82) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3617,(R Z7458 u116 116),(R u65 Z221 65)⟩,⟨(R u22 Z1079 22),(R Z4919 u76 76),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5832 u112 112),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2750,(R Z6849 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z447 65),Z3886,Z7604,(R u65 Z447 65)⟩,⟨Z1259,(R (R Z5043 u76 76) u112 112),Z1259,Z1259⟩,⟨Z2105,Z6140,Z2105,Z2105⟩,⟨Z2990,(R Z6998 u116 116),Z2990,Z2990⟩⟩,⟨⟨Z707,(R Z4418 u90 90),(R (R Z7830 u104 104) u116 116),Z707⟩,⟨Z1403,(R Z5224 u90 90),Z1403,Z1403⟩,⟨Z2241,Z6346,Z2241,Z2241⟩,⟨Z3199,(R (R Z7155 u104 104) u116 116),Z3199,Z3199⟩⟩,⟨⟨Z922,Z4776,Z922,Z922⟩,⟨Z1536,Z5507,Z1536,Z1536⟩,⟨(R u44 Z2465 44),(R Z6708 u116 116),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3392,(R Z7253 u82 82),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3488,Z7305,(R u65 Z32 65)⟩,⟨Z971,(R Z4823 u90 90),Z971,Z971⟩,⟨Z1630,(R Z5571 u90 90),Z1630,Z1630⟩,⟨(R u113 Z2538 113),(R Z6752 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3741,(R Z7511 u88 88),(R Z294 u86 86)⟩,⟨(R u22 Z1100 22),(R Z4960 u76 76),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1923,(R Z5865 u112 112),Z1923,Z1923⟩,⟨(R u127 Z2847 127),(R Z6908 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4074 u76 76),(R Z7682 u116 116),(R (R Z511 u76 76) u90 90)⟩,⟨Z1298,Z5070,Z1298,Z1298⟩,⟨(R u44 Z2139 44),(R Z6196 u82 82),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3045 127),(R Z7051 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4550,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1445 u76 76),Z5267,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z6440 u116 116),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3227,(R Z7193 u82 82),Z3227,Z3227⟩⟩⟩,⟨⟨⟨Z88,Z3540,(R Z7395 u116 116),Z88⟩,⟨Z987,Z4882,Z987,Z987⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5648 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6784,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩⟩,⟨⟨Z349,Z3827,(R (R Z7536 u88 88) u116 116),Z349⟩,⟨(R Z1176 u88 88),(R (R Z4978 u76 76) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6018 u116 116),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2885,Z6944,Z2885,Z2885⟩⟩,⟨⟨(R u15 Z621 15),(R Z4134 u90 90),(R Z7727 u116 116),(R u15 Z621 15)⟩,⟨Z1355,Z5137,Z1355,Z1355⟩,⟨Z2155,Z6242,Z2155,Z2155⟩,⟨(R u44 Z3091 44),(R Z7093 u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4734 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1490,(R Z5308 u112 112),Z1490,Z1490⟩,⟨Z2354,(R Z6542 u104 104),Z2354,Z2354⟩,⟨(R u127 Z3255 127),(R (R Z7213 u82 82) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3578,Z7435,(R u36 Z161 36)⟩,⟨(R u22 Z1031 22),Z4902,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R Z1815 u100 100),(R Z5748 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2706 49),Z6825,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3873,(R (R Z7564 u88 88) u116 116),(R (R Z403 u88 88) u104 104)⟩,⟨(R u22 Z1194 22),(R Z5029 u76 76),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R u36 Z2037 36),Z6098,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2953 113),(R Z6975 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z690,Z4246,(R Z7767 u116 116),Z690⟩,⟨Z1390,(R Z5187 u112 112),Z1390,Z1390⟩,⟨Z2187,Z6290,Z2187,Z2187⟩,⟨(R u127 Z3153 127),(R Z7125 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4754 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1510,Z5456,Z1510,Z1510⟩,⟨(R u102 Z2392 102),Z6598,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3273 63),(R Z7237 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3632,(R Z7486 u116 116),(R u65 Z232 65)⟩,⟨(R u22 Z1083 22),(R Z4924 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5836,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u102 Z2782 102),(R (R Z6866 u104 104) u116 116),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z455,Z3982,(R Z7630 u116 116),Z455⟩,⟨Z1277,(R (R Z5047 u76 76) u112 112),Z1277,Z1277⟩,⟨Z2112,Z6154,Z2112,Z2112⟩,⟨Z2997,(R Z7018 u104 104),Z2997,Z2997⟩⟩,⟨⟨Z711,(R Z4454 u112 112),Z711,Z711⟩,⟨Z1407,(R (R Z5231 u90 90) u112 112),Z1407,Z1407⟩,⟨(R u44 Z2246 44),(R Z6359 u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3203,Z7169,Z3203,Z3203⟩⟩,⟨⟨Z939,Z4781,Z939,Z939⟩,⟨(R Z1549 u90 90),(R Z5519 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2515 49),Z6718,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3412,(R (R Z7258 u82 82) u104 104),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3437,(R (R (R Z7275 u82 82) u104 104) u116 116),(R u65 Z19 65)⟩,⟨Z951,Z4801,Z951,Z951⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5535 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),Z6729,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z247,Z3665,(R (R Z7494 u88 88) u104 104),Z247⟩,⟨(R u22 Z1088 22),(R Z4932 u76 76),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5847 u112 112),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u102 Z2796 102),(R Z6887 u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z478,(R Z4034 u112 112),Z7641,Z478⟩,⟨(R Z1286 u90 90),(R (R Z5052 u76 76) u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2121,Z6166,Z2121,Z2121⟩,⟨(R Z3013 u90 90),(R Z7038 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z717,Z4486,Z717,Z717⟩,⟨Z1412,(R Z5243 u112 112),Z1412,Z1412⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6380 u88 88),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3214,(R (R Z7174 u82 82) u88 88),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,(R (R Z7317 u88 88) u116 116),(R u1 Z41 1)⟩,⟨Z976,Z4846,Z976,Z976⟩,⟨(R Z1654 u88 88),(R (R Z5581 u90 90) u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2544 49),(R Z6760 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3759,(R (R Z7519 u88 88) u116 116),(R u15 Z318 15)⟩,⟨Z1141,(R Z4965 u76 76),Z1141,Z1141⟩,⟨(R u102 Z1959 102),(R Z5942 u116 116),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2859,(R Z6916 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z551 79),(R Z4098 u76 76),Z7696,(R u79 Z551 79)⟩,⟨Z1303,Z5099,Z1303,Z1303⟩,⟨Z2144,(R (R Z6206 u82 82) u104 104),Z2144,Z2144⟩,⟨(R u127 Z3057 127),Z7080,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4694 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1465,(R Z5294 u112 112),Z1465,Z1465⟩,⟨Z2338,Z6460,Z2338,Z2338⟩,⟨(R u63 Z3237 63),(R Z7201 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3555,(R Z7402 u88 88),(R u65 Z117 65)⟩,⟨Z992,Z4888,Z992,Z992⟩,⟨(R Z1762 u100 100),Z5688,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2632 113),(R Z6795 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z366,Z3832,(R (R Z7546 u88 88) u104 104),Z366⟩,⟨(R u22 Z1183 22),(R Z4989 u76 76),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2002,Z6040,Z2002,Z2002⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6949 u88 88),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z646 79),Z4170,(R Z7734 u104 104),(R u79 Z646 79)⟩,⟨Z1366,Z5147,Z1366,Z1366⟩,⟨Z2170,Z6254,Z2170,Z2170⟩,⟨(R Z3119 u116 116),Z7098,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4740 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1497,(R Z5419 u90 90),Z1497,Z1497⟩,⟨Z2364,(R Z6560 u116 116),Z2364,Z2364⟩,⟨(R u127 Z3260 127),(R Z7218 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3594,Z7442,(R Z190 u100 100)⟩,⟨(R Z1070 u86 86),(R Z4910 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u36 Z1822 36),Z5820,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2732 113),Z6835,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3878,Z7577,(R u1 Z415 1)⟩,⟨Z1199,(R Z5035 u76 76),Z1199,Z1199⟩,⟨(R u36 Z2048 36),(R Z6114 u88 88),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2965,Z6983,Z2965,Z2965⟩⟩,⟨⟨Z695,Z4364,(R Z7794 u116 116),Z695⟩,⟨Z1396,Z5214,Z1396,Z1396⟩,⟨(R u44 Z2197 44),Z6310,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3165 127),Z7133,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4765,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1516,Z5485,Z1516,Z1516⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6644 u104 104) u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3295 127),(R Z7244 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,(R (R Z7287 u82 82) u116 116),(R u65 Z24 65)⟩,⟨Z961,Z4811,Z961,Z961⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5541 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2531 113),Z6735,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z275,Z3686,(R Z7501 u88 88),Z275⟩,⟨(R u22 Z1092 22),(R Z4936 u76 76),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R Z1896 u38 38),Z5854,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2815 63),Z6900,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z485,Z4046,(R Z7649 u116 116),Z485⟩,⟨Z1291,(R Z5056 u76 76),Z1291,Z1291⟩,⟨Z2131,(R Z6176 u82 82),Z2131,Z2131⟩,⟨(R Z3017 u90 90),(R Z7042 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z721,Z4506,Z721,Z721⟩,⟨Z1427,Z5255,Z1427,Z1427⟩,⟨(R u44 Z2255 44),(R Z6396 u88 88),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3220,(R (R Z7181 u82 82) u104 104),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3527,(R Z7340 u116 116),(R u1 Z45 1)⟩,⟨Z980,(R Z4855 u112 112),Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5591,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2548 49),(R Z6765 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3764,(R (R Z7524 u88 88) u104 104),(R u79 Z334 79)⟩,⟨Z1153,(R (R Z4971 u76 76) u90 90),Z1153,Z1153⟩,⟨(R u102 Z1969 102),(R Z5974 u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2875,Z6934,Z2875,Z2875⟩⟩,⟨⟨(R Z562 u76 76),(R Z4110 u76 76),(R Z7705 u104 104),(R Z562 u76 76)⟩,⟨Z1307,(R Z5110 u90 90),Z1307,Z1307⟩,⟨(R u44 Z2148 44),(R Z6220 u82 82),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3068,(R Z7084 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z746 79),(R Z4714 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1470,(R Z5299 u112 112),Z1470,Z1470⟩,⟨Z2344,Z6500,Z2344,Z2344⟩,⟨(R u127 Z3248 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3564,(R Z7409 u88 88),(R u65 Z128 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z4894 u112 112),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z1808,Z5730,Z1808,Z1808⟩,⟨(R u113 Z2636 113),(R Z6802 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z377,Z3849,(R (R Z7551 u88 88) u104 104),Z377⟩,⟨Z1187,(R Z5004 u76 76),Z1187,Z1187⟩,⟨(R Z2024 u104 104),Z6054,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6955 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z657 79),Z4186,(R (R Z7751 u104 104) u116 116),(R u79 Z657 79)⟩,⟨Z1375,(R Z5174 u112 112),Z1375,Z1375⟩,⟨Z2180,(R Z6266 u104 104),Z2180,Z2180⟩,⟨(R (R Z3123 u108 108) u116 116),Z7106,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4746 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1503,(R (R Z5427 u90 90) u112 112),Z1503,Z1503⟩,⟨(R u102 Z2379 102),Z6572,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3265 63),(R Z7226 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z194,Z3614,(R Z7450 u116 116),Z194⟩,⟨Z1075,(R Z4916 u76 76),Z1075,Z1075⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5825,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2743 113),(R Z6841 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3882,Z7587,(R u65 Z440 65)⟩,⟨Z1207,(R Z5039 u76 76),Z1207,Z1207⟩,⟨Z2084,Z6128,Z2084,Z2084⟩,⟨Z2983,Z6990,Z2983,Z2983⟩⟩,⟨⟨Z703,(R Z4402 u90 90),(R Z7822 u104 104),Z703⟩,⟨Z1400,Z5220,Z1400,Z1400⟩,⟨(R Z2237 u108 108),(R Z6340 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3185,Z7143,Z3185,Z3185⟩⟩,⟨⟨(R u22 Z875 22),(R Z4770 u90 90),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u22 Z1520 22),(R Z5503 u112 112),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6692 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,(R Z7248 u82 82),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3463,(R (R Z7291 u82 82) u116 116),(R u65 Z28 65)⟩,⟨Z967,(R Z4818 u90 90),Z967,Z967⟩,⟨Z1617,(R Z5567 u90 90),Z1617,Z1617⟩,⟨(R u113 Z2535 113),(R Z6749 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3704,(R Z7508 u88 88),(R u102 Z286 102)⟩,⟨(R u22 Z1096 22),(R Z4955 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u102 Z1905 102),(R Z5859 u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2840 127),(R Z6905 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4064 u76 76),(R (R Z7670 u104 104) u116 116),(R (R Z508 u76 76) u90 90)⟩,⟨Z1295,Z5066,Z1295,Z1295⟩,⟨Z2136,(R Z6190 u82 82),Z2136,Z2136⟩,⟨(R u63 Z3031 63),(R Z7047 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4534,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1442 u90 90),(R Z5264 u112 112),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6414,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3224,(R Z7190 u82 82),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,Z7360,(R u65 Z66 65)⟩,⟨Z984,(R Z4879 u112 112),Z984,Z984⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5628 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2572 113),(R Z6779 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3793,(R Z7529 u88 88),(R u79 Z343 79)⟩,⟨Z1168,(R (R (R Z4975 u76 76) u90 90) u112 112),Z1168,Z1168⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6004 u104 104),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2882,(R Z6939 u104 104),Z2882,Z2882⟩⟩,⟨⟨(R u44 Z585 44),(R Z4118 u76 76),(R (R Z7715 u104 104) u116 116),(R u44 Z585 44)⟩,⟨Z1311,Z5127,Z1311,Z1311⟩,⟨(R u44 Z2152 44),(R Z6228 u82 82),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u44 Z3085 44),(R Z7089 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z750 79),Z4726,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1480,Z5304,Z1480,Z1480⟩,⟨Z2349,Z6536,Z2349,Z2349⟩,⟨(R u127 Z3252 127),(R (R Z7209 u82 82) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z141,Z3574,Z7423,Z141⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z4899 u112 112),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R Z1812 u100 100),Z5736,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2667 36),Z6817,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R Z400 u88 88),Z3861,(R (R Z7561 u88 88) u116 116),(R Z400 u88 88)⟩,⟨Z1191,(R Z5009 u76 76),Z1191,Z1191⟩,⟨Z2029,Z6078,Z2029,Z2029⟩,⟨(R u113 Z2946 113),Z6969,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z671,Z4230,Z7758,Z671⟩,⟨Z1382,(R Z5183 u112 112),Z1382,Z1382⟩,⟨(R Z2184 u108 108),(R Z6282 u116 116),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3140 63),Z7117,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4750 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1507,Z5440,Z1507,Z1507⟩,⟨(R u102 Z2383 102),Z6588,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3269 63),(R Z7234 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3618,Z7459,(R u65 Z225 65)⟩,⟨(R u22 Z1080 22),(R Z4920 u76 76),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u36 Z1830 36),(R Z5833 u112 112),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2753,(R Z6853 u116 116),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z449 65),(R Z3974 u76 76),(R Z7616 u104 104),(R u65 Z449 65)⟩,⟨Z1260,(R Z5044 u76 76),Z1260,Z1260⟩,⟨Z2107,(R Z6142 u104 104),Z2107,Z2107⟩,⟨Z2991,Z6999,Z2991,Z2991⟩⟩,⟨⟨Z708,Z4422,(R (R Z7831 u104 104) u116 116),Z708⟩,⟨Z1404,(R Z5227 u90 90),Z1404,Z1404⟩,⟨(R u44 Z2243 44),(R Z6350 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3200,(R Z7156 u104 104),Z3200,Z3200⟩⟩,⟨⟨Z925,Z4777,Z925,Z925⟩,⟨Z1542,(R Z5510 u90 90),Z1542,Z1542⟩,⟨Z2478,(R Z6714 u82 82),Z2478,Z2478⟩,⟨Z3395,(R (R Z7254 u82 82) u116 116),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3491,(R Z7308 u88 88),(R u65 Z34 65)⟩,⟨Z972,(R Z4825 u90 90),Z972,Z972⟩,⟨Z1631,(R Z5572 u90 90),Z1631,Z1631⟩,⟨(R u113 Z2540 113),(R Z6753 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z300,Z3745,(R Z7512 u88 88),Z300⟩,⟨(R u22 Z1101 22),(R Z4961 u76 76),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u102 Z1955 102),Z5867,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2849 127),(R (R Z6910 u82 82) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z512,(R Z4078 u76 76),(R Z7685 u116 116),Z512⟩,⟨Z1299,Z5072,Z1299,Z1299⟩,⟨(R u44 Z2140 44),(R Z6198 u82 82),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3049 127),(R Z7052 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4634 u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5285,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2295,Z6442,Z2295,Z2295⟩,⟨Z3228,(R (R Z7195 u82 82) u104 104),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3542,(R Z7398 u88 88),(R u1 Z91 1)⟩,⟨Z988,Z4884,Z988,Z988⟩,⟨Z1712,Z5650,Z1712,Z1712⟩,⟨Z2594,(R Z6786 u104 104),Z2594,Z2594⟩⟩,⟨⟨Z353,Z3828,(R Z7537 u88 88),Z353⟩,⟨(R Z1177 u88 88),(R Z4980 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z1977,(R Z6020 u116 116),Z1977,Z1977⟩,⟨(R (R Z2906 u104 104) u116 116),Z6945,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z622 15),Z4138,Z7729,(R u15 Z622 15)⟩,⟨Z1356,Z5141,Z1356,Z1356⟩,⟨Z2156,Z6244,Z2156,Z2156⟩,⟨Z3093,(R Z7094 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z754 79),(R Z4736 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1492,(R Z5309 u112 112),Z1492,Z1492⟩,⟨Z2355,(R Z6544 u104 104),Z2355,Z2355⟩,⟨(R u127 Z3256 127),(R (R Z7214 u82 82) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z173,Z3579,Z7436,Z173⟩,⟨(R u22 Z1032 22),Z4903,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1817,Z5750,Z1817,Z1817⟩,⟨(R u49 Z2707 49),(R Z6826 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3874,(R (R Z7565 u88 88) u116 116),(R (R Z404 u88 88) u104 104)⟩,⟨(R u22 Z1195 22),(R Z5030 u76 76),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2038,(R Z6102 u82 82),Z2038,Z2038⟩,⟨(R u113 Z2955 113),(R Z6979 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z691,Z4248,(R (R Z7779 u104 104) u116 116),Z691⟩,⟨Z1392,(R Z5189 u112 112),Z1392,Z1392⟩,⟨(R Z2188 u108 108),Z6292,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3154 127),Z7126,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4760,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u22 Z1511 22),(R Z5460 u112 112),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2393,Z6600,Z2393,Z2393⟩,⟨(R u63 Z3274 63),(R Z7238 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3637,Z7488,(R u65 Z233 65)⟩,⟨(R u22 Z1084 22),(R Z4926 u76 76),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u36 Z1834 36),(R Z5839 u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u102 Z2787 102),(R Z6867 u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z459,(R Z3994 u90 90),(R Z7631 u116 116),Z459⟩,⟨Z1280,(R Z5048 u76 76),Z1280,Z1280⟩,⟨Z2113,Z6156,Z2113,Z2113⟩,⟨Z3002,(R (R Z7019 u104 104) u116 116),Z3002,Z3002⟩⟩,⟨⟨Z713,Z4458,Z713,Z713⟩,⟨Z1408,(R Z5232 u90 90),Z1408,Z1408⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z6362 u88 88),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3208,(R Z7170 u116 116),Z3208,Z3208⟩⟩,⟨⟨Z940,Z4782,Z940,Z940⟩,⟨(R Z1550 u86 86),(R Z5521 u90 90),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2518 49),Z6720,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3415,(R (R Z7262 u82 82) u116 116),Z3415,Z3415⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32448 ok32448)
