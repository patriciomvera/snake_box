import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s24319 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080971122617221136) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 7600923351756606799930) (lf 1368227) (lf 1368227)) (node (lf 133605361344659) (lf 936823494652559368) (lf 133605361344659) (lf 133605361344659)) (node (lf 2023607) (lf 118760409858116) (lf 2023607) (lf 2023607))) (node (node (lf 756683911430455428) (lf 14227767363) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384971431) (lf 9298240000213807661152) (lf 131403384971431) (lf 131403384971431)) (node (lf 67626206978123) (lf 91262015537164) (lf 67626206978123) (lf 67626206978123)) (lf 8658067521)) (node (node (lf 15944596496403) (lf 9298239956233342550032) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362575901) (lf 1004418175557320724) (lf 4362575901) (lf 4362575901)) (node (lf 1925283) (lf 115458653700116) (lf 1925283) (lf 1925283)) (lf 3326247)) (node (node (lf 33537050976269) (lf 7822347314543632957468) (lf 33537050976269) (lf 33537050976269)) (node (lf 12175328519691862294538) (lf 1044932977064927282) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177963) (lf 97867675353126) (lf 16175177963) (lf 16175177963)) (lf 3539291))) (node (node (node (lf 1597575) (lf 963877533110681628) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 8043708263219759530048) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 64327672078421) (lf 747672307484622856) (lf 64327672078421) (lf 64327672078421)) (node (lf 8389615675) (lf 13556940874) (lf 8389615675) (lf 8389615675))) (node (node (lf 9887580933094851559428) (lf 981897981551394894) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8929061901273685835922) (lf 909801897895477256) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398294557) (lf 801734195516096524) (lf 51133398294557) (lf 51133398294557)) (lf 3219847)) (node (node (lf 1677910023) (lf 927837185984806936) (lf 1677910023) (lf 1677910023)) (node (lf 516155) (lf 122608834625572) (lf 516155) (lf 516155)) (node (lf 15638241477) (lf 8560226080294565445652) (lf 15638241477) (lf 15638241477)) (lf 3350935)) (node (node (lf 103364630364308) (lf 8264961092519480180776) (lf 103364630364308) (lf 103364630364308)) (node (lf 129756332376260) (lf 909834883244310596) (lf 129756332376260) (lf 129756332376260)) (node (lf 16040943791) (lf 7748515307749944885286) (lf 16040943791) (lf 16040943791)) (lf 3309923))) (node (node (node (lf 4630683653) (lf 927848737299611694) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402121) (lf 119860995244116) (lf 128104447402121) (lf 128104447402121)) (node (lf 117112082825364) (lf 6567806576947399835656) (lf 117112082825364) (lf 117112082825364)) (node (lf 114852675792889672121417788) (lf 15838576732) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 44531361898509) (lf 1080987066810892384) (lf 44531361898509) (lf 44531361898509)) (node (lf 1107989974220161190) (lf 778252) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827035) (lf 6174474252) (lf 1827035) (lf 1827035)) (lf 3408145)) (node (node (lf 48929945329673) (lf 16107044888) (lf 48929945329673) (lf 48929945329673)) (node (lf 1597507) (lf 1004418176765280294) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 12616957988) (lf 15503777959) (lf 15503777959)) (lf 3227975)) (node (node (lf 1269911) (lf 131952670539816) (lf 1269911) (lf 1269911)) (node (lf 8781650092566125265038) (lf 1004417079669555274) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419347177) (lf 1044928579018391594) (lf 141303419347177) (lf 141303419347177)) (lf 3309941))) (node (node (node (lf 11208417415) (lf 927843788759089210) (lf 11208417415) (lf 11208417415)) (node (lf 1053944578863022218) (lf 8043744299713359953998) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9076798002144061571222) (lf 9127755784) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105591) (lf 945866980207509578) (lf 2105591) (lf 2105591))) (node (node (lf 1543675923) (lf 100065222246416) (lf 1543675923) (lf 1543675923)) (node (lf 103916399648923) (lf 129757338238988) (lf 103916399648923) (lf 103916399648923)) (node (lf 942181) (lf 945837291111481364) (lf 942181) (lf 942181)) (lf 3391773)) (node (node (lf 3959644171) (lf 7822257242551085383708) (lf 3959644171) (lf 3959644171)) (node (lf 1026937276495052932) (lf 13959299135) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742795) (lf 945864778902454308) (lf 7315742795) (lf 7315742795)) (lf 3260753)) (node (node (lf 6509830169) (lf 138550143057966) (lf 6509830169) (lf 6509830169)) (node (lf 15101206673) (lf 122609640308818) (lf 15101206673) (lf 15101206673)) (node (lf 16577880275) (lf 15570108472) (lf 16577880275) (lf 16577880275)) (lf 734172510832263184)))) (node (node (node (node (lf 155655) (lf 1597464) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 9298023806540972556346) (lf 1368103) (lf 1368103)) (node (lf 8929206034056095482002) (lf 74774575415304) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 13154287684) (lf 16577781943) (lf 16577781943))) (node (node (lf 1138699) (lf 14631329882) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260750) (lf 1004384089891045384) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 104576584825608357357895706) (lf 107756703219724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105597)) (node (node (lf 10182981046450943836164) (lf 954848888546885656) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953559227) (lf 1044916484390510612) (lf 12953559227) (lf 12953559227)) (node (lf 1876069) (lf 129752305074196) (lf 1876069) (lf 1876069)) (lf 3440943)) (node (node (lf 85835946946058649289785356) (lf 8043735265026314502172) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13893197963) (lf 122608700391480) (lf 13893197963) (lf 13893197963)) (node (lf 16980517101) (lf 108862791794726) (lf 16980517101) (lf 16980517101)) (lf 3293533))) (node (node (node (lf 1335443) (lf 1080953531236483100) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 8265096213702441074752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327403610133) (lf 882780298319003656) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980599003) (lf 127557308317776) (lf 16980599003) (lf 16980599003))) (node (node (lf 5301985295) (lf 1080977173353726030) (lf 5301985295) (lf 5301985295)) (node (lf 12617924756) (lf 972852292678778888) (lf 12617924756) (lf 12617924756)) (node (lf 68725987057693) (lf 12616957964) (lf 68725987057693) (lf 68725987057693)) (lf 3318163)) (node (node (lf 12282159251) (lf 1008906378532012056) (lf 12282159251) (lf 12282159251)) (node (lf 1564859) (lf 122609640030244) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 8707836061681529323540) (lf 7047274567) (lf 7047274567)) (lf 3473729)) (node (node (lf 270351) (lf 8855274917277769089064) (lf 270351) (lf 270351)) (node (lf 1695823) (lf 972885278027612228) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 103365502009386) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3260781))) (node (node (node (lf 13221666949) (lf 1135014320159031342) (lf 13221666949) (lf 13221666949)) (node (lf 127554691580040) (lf 119861129461846) (lf 127554691580040) (lf 127554691580040)) (node (lf 48934106587159) (lf 97865662087176) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153060609606910140) (lf 945863679390810168) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10035389081661512728588) (lf 702640708586242064) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 35737953558569) (lf 107758515421196) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555800657) (lf 111058459639820) (lf 53332555800657) (lf 53332555800657)) (lf 3522833)) (node (node (lf 84626873552489231146975240) (lf 1135023662652096536) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 680003) (lf 93464864456746) (lf 680003) (lf 680003)) (node (lf 13282160193960349040680) (lf 13959299108) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3162443)) (node (node (lf 1237135) (lf 8265096200508301541416) (lf 1237135) (lf 1237135)) (node (lf 53331750412305) (lf 111057050501194) (lf 53331750412305) (lf 53331750412305)) (node (lf 9445818464107210014928) (lf 115460666966066) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3187075))) (node (node (node (lf 1122313) (lf 1135009371618508858) (lf 1122313) (lf 1122313)) (node (lf 7315218469) (lf 8043744303011894837332) (lf 7315218469) (lf 7315218469)) (node (lf 53332287348821) (lf 7748542312855034740744) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056439) (lf 945870278742392912) (lf 2056439) (lf 2056439))) (node (node (lf 5570256915) (lf 8265006115321614434320) (lf 5570256915) (lf 5570256915)) (node (lf 138001260109995) (lf 1004396185324437524) (lf 138001260109995) (lf 138001260109995)) (node (lf 106994141370981130044981282) (lf 91269397528596) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522845)) (node (node (lf 12550643867) (lf 7600923335263932383260) (lf 12550643867) (lf 12550643867)) (node (lf 12027736546106338197510) (lf 14497079384) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846266603) (lf 1044946171204288548) (lf 16846266603) (lf 16846266603)) (lf 3195219)) (node (node (lf 10805813393) (lf 7822284278442500816950) (lf 10805813393) (lf 10805813393)) (node (lf 50033618231379) (lf 122610042962008) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 108864268189756) (lf 16309182643) (lf 16309182643)) (lf 837759150552727568)))) (node (node (node (node (lf 1106053) (lf 123156241842200) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 138550948364346) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 64327403610195) (lf 7231790284410349322248) (lf 64327403610195) (lf 64327403610195)) (node (lf 140753999036632) (lf 13288308806) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 11476787339) (lf 16107462768) (lf 11476787339) (lf 11476787339)) (node (lf 11289920815357025861650) (lf 9127583752) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 999919527894007962) (lf 6174310412) (lf 999919527894007962) (lf 999919527894007962)) (lf 2105585)) (node (node (lf 14295408787) (lf 1134992876326060056) (lf 14295408787) (lf 14295408787)) (node (lf 16980091067) (lf 122606955348004) (lf 16980091067) (lf 16980091067)) (node (lf 7047258149) (lf 81371645542420) (lf 7047258149) (lf 7047258149)) (lf 3162419)) (node (node (lf 85837127663780156267462668) (lf 8265123215508996046876) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 129207314800843) (lf 122609640030264) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 11140825126) (lf 7584211023) (lf 7584211023)) (lf 3440993))) (node (node (node (lf 872488965) (lf 11275624488) (lf 872488965) (lf 872488965)) (node (lf 57727112241189) (lf 9298167925027583557696) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327135043605) (lf 945830694041714696) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250203) (lf 14093615186) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892722831) (lf 1135023667417153620) (lf 13892722831) (lf 13892722831)) (node (lf 65424633258007) (lf 122604674252808) (lf 65424633258007) (lf 65424633258007)) (node (lf 12839492372788973043740) (lf 13959299084) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3211529)) (node (node (lf 14429905047) (lf 963875879145439256) (lf 14429905047) (lf 14429905047)) (node (lf 11806208975238779568160) (lf 129749620613156) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040927463) (lf 945847186716147748) (lf 16040927463) (lf 16040927463)) (lf 3178821)) (node (node (lf 188431) (lf 8265006128515753967656) (lf 188431) (lf 188431)) (node (lf 100949364644900102929432590) (lf 909835982755938374) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991999184976) (lf 118758665027626) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3441009))) (node (node (node (lf 4764803079) (lf 927841589735833654) (lf 4764803079) (lf 4764803079)) (node (lf 3959808043) (lf 123159932829786) (lf 3959808043) (lf 3959808043)) (node (lf 103367511432038939215151126) (lf 108860778528776) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1056891) (lf 7785381944) (lf 1056891) (lf 1056891))) (node (node (lf 114909770817673) (lf 1008885487810838544) (lf 114909770817673) (lf 114909770817673)) (node (lf 1405158271937331240) (lf 114355585286156) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 106390194929471083827036192) (lf 127550328897548) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3293461)) (node (node (lf 84628054252200188107210760) (lf 1135026961187029016) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1728707) (lf 1564728) (lf 1728707) (lf 1728707)) (node (lf 16175145191) (lf 15570108452) (lf 16175145191) (lf 16175145191)) (lf 3293515)) (node (node (lf 8191210140627507527822) (lf 8855419032465845207080) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1513262256791076880) (lf 945870277333106768) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1153054011731804368) (lf 12616958008) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3539325))) (node (node (node (lf 22541666230281) (lf 954868685058244672) (lf 22541666230281) (lf 22541666230281)) (node (lf 7315365925) (lf 8855446078252865290324) (lf 7315365925) (lf 7315365925)) (node (lf 1549291054346977364) (lf 945830696323792904) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2023647) (lf 115456506298450) (lf 2023647) (lf 2023647))) (node (node (lf 12013707411) (lf 123154966773776) (lf 12013707411) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 882786897200971796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876163) (lf 747678909788897300) (lf 1876163) (lf 1876163)) (lf 3178789)) (node (node (lf 12550627467) (lf 8855301932278463594524) (lf 12550627467) (lf 12550627467)) (node (lf 1035945575865442498) (lf 15570108511) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943787) (lf 115454895603748) (lf 16040943787) (lf 16040943787)) (lf 3424599)) (node (node (lf 15100813457) (lf 117659958689846) (lf 15100813457) (lf 15100813457)) (node (lf 120410953392339) (lf 74769206706184) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675403390463279188) (lf 118759872987196) (lf 1675403390463279188) (lf 1675403390463279188)) (lf 927831143100301328)))) (node (node (node (node (lf 1597573) (lf 864780749122306076) (lf 1597573) (lf 1597573)) (node (lf 100616656707719) (lf 117660629778496) (lf 100616656707719) (lf 100616656707719)) (node (lf 64327135158341) (lf 7748299118475156291592) (lf 64327135158341) (lf 64327135158341)) (node (lf 140753999036632) (lf 115462277578826) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 15944059559947) (lf 16913031292) (lf 15944059559947) (lf 15944059559947)) (node (lf 12550824083) (lf 882780300131205128) (lf 12550824083) (lf 12550824083)) (node (lf 53332555817045) (lf 11140382732) (lf 53332555817045) (lf 53332555817045)) (lf 17248952513)) (node (node (lf 14295408773) (lf 963862685005709336) (lf 14295408773) (lf 14295408773)) (node (lf 139101174472861) (lf 122607492284452) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852564549) (lf 7453376399873705295892) (lf 7852564549) (lf 7852564549)) (lf 3359035)) (node (node (lf 846764701413228692) (lf 9298167905236374257692) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15906513099) (lf 1044938474623066172) (lf 15906513099) (lf 15906513099)) (node (lf 16175194343) (lf 909818389160460326) (lf 16175194343) (lf 16175194343)) (lf 3539297))) (node (node (node (lf 1409392645) (lf 878301994572759086) (lf 1409392645) (lf 1409392645)) (node (lf 31338833158153) (lf 123159127523406) (lf 31338833158153) (lf 31338833158153)) (node (lf 119311307415701) (lf 74774575611912) (lf 119311307415701) (lf 119311307415701)) (node (lf 2072701) (lf 127557845188696) (lf 2072701) (lf 2072701))) (node (node (lf 13892706439) (lf 1008926176385433690) (lf 13892706439) (lf 13892706439)) (node (lf 100617327796375) (lf 14965571596) (lf 100617327796375) (lf 100617327796375)) (node (lf 778331) (lf 15570108428) (lf 778331) (lf 778331)) (lf 3260685)) (node (node (lf 48929945346069) (lf 13825064984) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115624304800) (lf 14966636582) (lf 106115624304800) (lf 106115624304800)) (node (lf 16040911047) (lf 11408850980) (lf 16040911047) (lf 16040911047)) (lf 3293509)) (node (node (lf 1319063) (lf 116559507521576) (lf 1319063) (lf 1319063)) (node (lf 113813078204559) (lf 1044943972181205062) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323209296) (lf 11409457194) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3539313))) (node (node (node (lf 11208302727) (lf 1008913531129298998) (lf 11208302727) (lf 11208302727)) (node (lf 129204361715851) (lf 138553498501216) (lf 129204361715851) (lf 129204361715851)) (node (lf 119311441748119) (lf 118756383326216) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007727) (lf 1044942873474957380) (lf 1007727) (lf 1007727))) (node (node (lf 114359947894926) (lf 7822122127965194256400) (lf 114359947894926) (lf 114359947894926)) (node (lf 32439015923739) (lf 118753631862796) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564909216) (lf 9932406804) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3424537)) (node (node (lf 3959660571) (lf 7822239228152575868956) (lf 3959660571) (lf 3959660571)) (node (lf 11953940565910645915652) (lf 14966882372) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241449) (lf 1044942872669356068) (lf 15638241449) (lf 15638241449)) (lf 3539279)) (node (node (lf 4362346525) (lf 105564793733166) (lf 4362346525) (lf 4362346525)) (node (lf 16174948559) (lf 972892974609006674) (lf 16174948559) (lf 16174948559)) (node (lf 8255348851) (lf 13959299128) (lf 8255348851) (lf 8255348851)) (lf 3506559))) (node (node (node (lf 92918464454791) (lf 1135012670153392192) (lf 92918464454791) (lf 92918464454791)) (node (lf 25841409253391) (lf 9298167937122211463254) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101272277) (lf 909808493555515404) (lf 15101272277) (lf 15101272277)) (lf 9445859000902036996286)) (node (node (lf 12013756563) (lf 9298086833846011674640) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311931) (lf 1004413777510744084) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892547) (lf 107762072190996) (lf 1892547) (lf 1892547)) (lf 3326245)) (node (node (lf 1286173) (lf 119857237147676) (lf 1286173) (lf 1286173)) (node (lf 1663051) (lf 15838576735) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 7785381924) (lf 1941613) (lf 1941613)) (lf 3277145)) (node (node (lf 303139) (lf 8265096208204882935862) (lf 303139) (lf 303139)) (node (lf 120410819158163) (lf 74770548883464) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986667575) (lf 12617416764) (lf 7986667575) (lf 7986667575)) (lf 981874338628845584))))) (node (node (node (node (node (lf 90117) (lf 1134996725959720976) (lf 90117) (lf 90117)) (node (lf 1400995) (lf 7822284280641524072506) (lf 1400995) (lf 1400995)) (node (lf 8043744303020015894674) (lf 945830694041518088) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880279) (lf 13154091076) (lf 16577880279) (lf 16577880279))) (node (node (lf 92368171745412) (lf 14228676692) (lf 92368171745412) (lf 92368171745412)) (node (lf 131403384971407) (lf 1564767) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133398212635) (lf 294924) (lf 51133398212635) (lf 51133398212635)) (lf 8657969249)) (node (node (lf 46731190542357) (lf 756690501989793816) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389140541) (lf 972858889748545556) (lf 8389140541) (lf 8389140541)) (node (lf 1990851) (lf 118757188632596) (lf 1990851) (lf 1990851)) (lf 3162411)) (node (node (lf 51129237020685) (lf 8043708243428550230044) (lf 51129237020685) (lf 51129237020685)) (node (lf 99740291233317385788735498) (lf 1062947375842844722) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484331) (lf 11140530214) (lf 16980484331) (lf 16980484331)) (lf 3178845))) (node (node (node (lf 1204363) (lf 981874339434151964) (lf 1204363) (lf 1204363)) (node (lf 8486322024707362447522) (lf 9298086860234290741312) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51133264076821) (lf 9127100424) (lf 51133264076821) (lf 51133264076821)) (node (lf 8255135803) (lf 115462680232016) (lf 8255135803) (lf 8255135803))) (node (node (lf 1171471) (lf 1008919577168183374) (lf 1171471) (lf 1171471)) (node (lf 12685041813) (lf 1004413776705437704) (lf 12685041813) (lf 12685041813)) (node (lf 68725718605853) (lf 936842186350477324) (lf 68725718605853) (lf 68725718605853)) (lf 3227907)) (node (node (lf 3691192343) (lf 12214255640) (lf 3691192343) (lf 3691192343)) (node (lf 516151) (lf 122609103093796) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 7969939277134040809492) (lf 15906676933) (lf 15906676933)) (lf 3375425)) (node (node (lf 103364831715476) (lf 8855256902879259574312) (lf 103364831715476) (lf 103364831715476)) (node (lf 15839396042) (lf 936856481008582724) (lf 15839396042) (lf 15839396042)) (node (lf 16040911055) (lf 882796794214907942) (lf 16040911055) (lf 16040911055)) (lf 3178857))) (node (node (node (lf 4630814725) (lf 981891932828155950) (lf 4630814725) (lf 4630814725)) (node (lf 11342758024) (lf 123159530176596) (lf 11342758024) (lf 11342758024)) (node (lf 118761551593620) (lf 7453250292487068925960) (lf 118761551593620) (lf 118761551593620)) (node (lf 139105067180221) (lf 950364) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 44531361882121) (lf 1135030262339436640) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974220161174) (lf 97862910623756) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827031) (lf 7785086988) (lf 1827031) (lf 1827031)) (lf 3440913)) (node (node (lf 48932092846101) (lf 16912449560) (lf 48932092846101) (lf 48932092846101)) (node (lf 565315) (lf 122606687518758) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 13153894436) (lf 1908841) (lf 1908841)) (lf 3260743)) (node (node (lf 1269903) (lf 138549740404776) (lf 1269903) (lf 1269903)) (node (lf 8781650092016033906830) (lf 945866978798223434) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057856721) (lf 11945836594) (lf 132507057856721) (lf 132507057856721)) (lf 3342709))) (node (node (node (lf 13355901063) (lf 1008908582051905594) (lf 13355901063) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 8265123242996786741326) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9076798002144061472918) (lf 1062924286098341896) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105583) (lf 111058459787338) (lf 2105583) (lf 2105583))) (node (node (lf 1812111379) (lf 7822239221555506102288) (lf 1812111379) (lf 1812111379)) (node (lf 138001394393267) (lf 14966226956) (lf 138001394393267) (lf 138001394393267)) (node (lf 876647) (lf 81370034765844) (lf 876647) (lf 876647)) (lf 3440925)) (node (node (lf 6107389979) (lf 8264979100320919928860) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 13959422032) (lf 1630279) (lf 1630279)) (node (lf 7449960523) (lf 108857825738788) (lf 7449960523) (lf 7449960523)) (lf 3293521)) (node (node (lf 4362346513) (lf 8265123225404600696878) (lf 4362346513) (lf 4362346513)) (node (lf 16174948497) (lf 118753631895640) (lf 16174948497) (lf 16174948497)) (node (lf 16577880243) (lf 15838576696) (lf 16577880243) (lf 16577880243)) (lf 878287698908119056)))) (node (node (node (node (lf 155659) (lf 113260637044760) (lf 155659) (lf 155659)) (node (lf 30239724216359) (lf 116560715481146) (lf 30239724216359) (lf 30239724216359)) (node (lf 1744981) (lf 666607514057605128) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 114362497499206) (lf 16577650871) (lf 16577650871))) (node (node (lf 2885787659) (lf 15033720928) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664227982) (lf 74773166325768) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003407855819) (lf 111055640756236) (lf 138003407855819) (lf 138003407855819)) (lf 17249050865)) (node (node (lf 10182981046451145187332) (lf 981870486713761816) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 106115557187741) (lf 1062930883168428052) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315726437) (lf 9933062164) (lf 7315726437) (lf 7315726437)) (lf 3457327)) (node (node (lf 85837127537679366701088780) (lf 8265096193911231774748) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15772377291) (lf 122608834625592) (lf 15772377291) (lf 15772377291)) (node (lf 16980484325) (lf 114360350015526) (lf 16980484325) (lf 16980484325)) (lf 3318163))) (node (node (node (lf 1597587) (lf 1134996726765027356) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 9298113881832055013440) (lf 1384489) (lf 1384489)) (node (lf 64327672045637) (lf 891787497707962376) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980598971) (lf 129756331606096) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731956875) (lf 1135020366734786638) (lf 9731956875) (lf 9731956875)) (node (lf 1540244) (lf 74773166784520) (lf 1540244) (lf 1540244)) (node (lf 68725718556701) (lf 13153894412) (lf 68725718556701) (lf 68725718556701)) (lf 3326211)) (node (node (lf 14429642899) (lf 1135007169977434136) (lf 14429642899) (lf 14429642899)) (node (lf 1564855) (lf 118753631862820) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 1044916484390486036) (lf 7047274535) (lf 7047274535)) (lf 3506497)) (node (node (lf 778273) (lf 105564391079976) (lf 778273) (lf 778273)) (node (lf 44535523139655) (lf 107758515617860) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 107763548586026) (lf 1974385) (lf 1974385)) (lf 3285391))) (node (node (node (lf 107762072748165) (lf 878304194132918326) (lf 107762072748165) (lf 107762072748165)) (node (lf 127554691580040) (lf 123159664394326) (lf 127554691580040) (lf 127554691580040)) (node (lf 65426915254343) (lf 9127264264) (lf 65426915254343) (lf 65426915254343)) (node (lf 140754468946108) (lf 107759924707384) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 10035389081661512728584) (lf 864770297587499024) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 35737953558553) (lf 122608700391436) (lf 35737953558553) (lf 35737953558553)) (node (lf 106389051217826615441096736) (lf 115454895603724) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3178773)) (node (node (lf 84628054144109948558278664) (lf 1135024762163740696) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1614019) (lf 1044928579018416170) (lf 1614019) (lf 1614019)) (node (lf 1621353597059760168) (lf 14093533220) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3195211)) (node (node (lf 1826967) (lf 8855392010868080934952) (lf 1826967) (lf 1826967)) (node (lf 62127843434513) (lf 1044946171204460618) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011731837160) (lf 11946131506) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3219847))) (node (node (node (lf 13745036271623) (lf 12886237248) (lf 13745036271623) (lf 13745036271623)) (node (lf 4093992973) (lf 9298122900026426048596) (lf 4093992973) (lf 4093992973)) (node (lf 48934106603545) (lf 909801897694150664) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056431) (lf 1044949469739319376) (lf 2056431) (lf 2056431))) (node (node (lf 5570453523) (lf 113259361976336) (lf 5570453523) (lf 5570453523)) (node (lf 7010609527555859234970) (lf 12819005460) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892581) (lf 747678905762365460) (lf 1892581) (lf 1892581)) (lf 3359007)) (node (node (lf 14698127515) (lf 7822284264148849655836) (lf 14698127515) (lf 14698127515)) (node (lf 12027736550504384708614) (lf 14496292952) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726091) (lf 111058459639844) (lf 15906726091) (lf 15906726091)) (lf 3227987)) (node (node (lf 12953329821) (lf 8265006136212335362102) (lf 12953329821) (lf 12953329821)) (node (lf 102158438020456222141603906) (lf 1062977062656868447) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1126035163082014898) (lf 111063291478076) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 864780748316999696)))) (node (node (node (node (lf 1138821) (lf 131952334995480) (lf 1138821) (lf 1138821)) (node (lf 100617059377319) (lf 8855419042361449857082) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132995625029) (lf 7305577260705321746440) (lf 51132995625029) (lf 51132995625029)) (node (lf 17181884648) (lf 129755660517446) (lf 17181884648) (lf 17181884648))) (node (node (lf 11476885643) (lf 16107044931) (lf 11476885643) (lf 11476885643)) (node (lf 12550856883) (lf 14966390792) (lf 12550856883) (lf 12550856883)) (node (lf 1126021967331868826) (lf 127550328438796) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 2105569)) (node (node (lf 10537312389) (lf 864783491727163416) (lf 10537312389) (lf 10537312389)) (node (lf 139100906021021) (lf 1564708) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852630117) (lf 7748515297854340235284) (lf 7852630117) (lf 7852630117)) (lf 3424567)) (node (node (lf 85837127663781805736230924) (lf 8855419025868775440412) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 129206509461643) (lf 129757338239032) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584210991) (lf 127554489745446) (lf 7584210991) (lf 7584210991)) (lf 3473761))) (node (node (node (lf 1409359877) (lf 13087604776) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 116562057658446) (lf 31338833174537) (lf 31338833174537)) (node (lf 119311307530437) (lf 74772964999176) (lf 119311307530437) (lf 119311307530437)) (node (lf 16846250171) (lf 129756465823826) (lf 16846250171) (lf 16846250171))) (node (node (lf 11745222795) (lf 981902379597906006) (lf 11745222795) (lf 11745222795)) (node (lf 65424633159703) (lf 81370235961356) (lf 65424633159703) (lf 65424633159703)) (node (lf 12839492374438441811996) (lf 14093533196) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3293449)) (node (node (lf 963870385950048390) (lf 1008911876090232856) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 96718788228421268288241696) (lf 129757338239012) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577798375) (lf 91265639432228) (lf 16577798375) (lf 16577798375)) (lf 3195205)) (node (node (lf 778255) (lf 8855301938875533361192) (lf 778255) (lf 778255)) (node (lf 131405666967751) (lf 945864779774967878) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577380161132323242088) (lf 11409260586) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3457393))) (node (node (node (lf 4765048839) (lf 927848737836482614) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532267569981440010) (lf 131956025983066) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 103367511432038939215052822) (lf 111059801817096) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1056887) (lf 7969939303522319876164) (lf 1056887) (lf 1056887))) (node (node (lf 87970662170760) (lf 7084252365015470014480) (lf 87970662170760) (lf 87970662170760)) (node (lf 1405154423445192728) (lf 122609505796108) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 123709622460577) (lf 7785381900) (lf 123709622460577) (lf 123709622460577)) (lf 3326229)) (node (node (lf 84628054252200188107194376) (lf 1135030259721961496) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1459221260487139394) (lf 1826872) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 132506789404841) (lf 15838576676) (lf 132506789404841) (lf 132506789404841)) (lf 3342667)) (node (node (lf 1318945) (lf 8855446054063609479208) (lf 1318945) (lf 1318945)) (node (lf 1513271052884099088) (lf 1004418179583852624) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1153054011597586640) (lf 13153894456) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3359103))) (node (node (node (lf 79790579942186610048679940) (lf 981890282822516800) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7315169293) (lf 9298167936022699835476) (lf 7315169293) (lf 7315169293)) (node (lf 123709622509781) (lf 8707836055084459556872) (lf 123709622509781) (lf 123709622509781)) (node (lf 2023615) (lf 1044950570056351826) (lf 2023615) (lf 2023615))) (node (node (lf 14161191059) (lf 131951059927056) (lf 14161191059) (lf 14161191059)) (node (lf 1548349) (lf 1004410478975811604) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 93468420816916) (lf 1876131) (lf 1876131)) (lf 3195173)) (node (node (lf 14698111115) (lf 113260167282716) (lf 14698111115) (lf 14698111115)) (node (lf 963883583311200390) (lf 15571083368) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846250187) (lf 1044950569250865188) (lf 16846250187) (lf 16846250187)) (lf 3178841)) (node (node (lf 15101075617) (lf 123157516910646) (lf 15101075617) (lf 15101075617)) (node (lf 133605092925651) (lf 747672307484426248) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936101522781798484) (lf 12617220156) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 927848735286345744)))) (node (node (node (node (lf 1138823) (lf 10940022812) (lf 1138823) (lf 1138823)) (node (lf 127005875314855) (lf 123158187999296) (lf 127005875314855) (lf 127005875314855)) (node (lf 46734814781461) (lf 666607517815701512) (lf 46734814781461) (lf 46734814781461)) (node (lf 17181769944) (lf 118760812511306) (lf 17181769944) (lf 17181769944))) (node (node (lf 1140957195) (lf 954876383787122766) (lf 1140957195) (lf 1140957195)) (node (lf 16308986035) (lf 1004410478170505224) (lf 16308986035) (lf 16308986035)) (node (lf 68725987057755) (lf 91263223513100) (lf 68725987057755) (lf 68725987057755)) (lf 17248821441)) (node (node (lf 954848892909928580) (lf 1008898681950502936) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16980091037) (lf 107758515421220) (lf 16980091037) (lf 16980091037)) (node (lf 7852564517) (lf 8560181044298291658772) (lf 7852564517) (lf 7852564517)) (lf 3391803)) (node (node (lf 87971467575444) (lf 9298239962830412316700) (lf 87971467575444) (lf 87971467575444)) (node (lf 15906463941) (lf 1062952873400983612) (lf 15906463941) (lf 15906463941)) (node (lf 16175194319) (lf 945847186716295206) (lf 16175194319) (lf 16175194319)) (lf 3162467))) (node (node (node (lf 2483134469) (lf 878304193596047406) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999397) (lf 131955220676686) (lf 57728185999397) (lf 57728185999397)) (node (lf 118761551708356) (lf 91268592222216) (lf 118761551708356) (lf 118761551708356)) (node (lf 70926889558109) (lf 129756868477016) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 13892968591) (lf 1080983768276009050) (lf 13892968591) (lf 13892968591)) (node (lf 135801968418983) (lf 93464864047116) (lf 135801968418983) (lf 135801968418983)) (node (lf 778327) (lf 15838576652) (lf 778327) (lf 778327)) (lf 3293453)) (node (node (lf 31337759301641) (lf 14227767320) (lf 31337759301641) (lf 31337759301641)) (node (lf 140750441922748) (lf 882796792805621798) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040911015) (lf 936842186350477348) (lf 16040911015) (lf 16040911015)) (lf 3342661)) (node (node (lf 1319055) (lf 117659019165736) (lf 1319055) (lf 1319055)) (node (lf 8781650092566125297862) (lf 1062958370959122502) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577380161132188991568) (lf 7305793452179133595690) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3178869))) (node (node (node (lf 13355786375) (lf 864793393975787578) (lf 13355786375) (lf 13355786375)) (node (lf 837765199679471754) (lf 138554572243056) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 119311441649815) (lf 9127559176) (lf 119311441649815) (lf 119311441649815)) (node (lf 909407) (lf 7748542346939895201862) (lf 909407) (lf 909407))) (node (node (lf 936836693155233928) (lf 8264843985735028801552) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 94905178124558541550665754) (lf 6376095756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564843680) (lf 891794094777729044) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3473689)) (node (node (lf 6107144219) (lf 7084387479601361141788) (lf 6107144219) (lf 6107144219)) (node (lf 11953940565910645915652) (lf 13288333382) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145129) (lf 1062957271447273508) (lf 16175145129) (lf 16175145129)) (lf 3178833)) (node (node (lf 6509830173) (lf 116559910174766) (lf 6509830173) (lf 6509830173)) (node (lf 14027448465) (lf 115455097012306) (lf 14027448465) (lf 14027448465)) (node (lf 7852679251) (lf 14093533240) (lf 7852679251) (lf 7852679251)) (lf 3539327))) (node (node (node (lf 92918464454789) (lf 13825761358) (lf 92918464454789) (lf 92918464454789)) (node (lf 11142328850567594852390) (lf 8855446081551400173658) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 123159866687700) (lf 945837291111350284) (lf 123159866687700) (lf 123159866687700)) (lf 2105473)) (node (node (lf 14161240211) (lf 8265096187314162008080) (lf 14161240211) (lf 14161240211)) (node (lf 4094124061) (lf 936830092729516052) (lf 4094124061) (lf 4094124061)) (node (lf 1892515) (lf 108861583835156) (lf 1892515) (lf 1892515)) (lf 3162407)) (node (node (lf 15944730714125) (lf 123155772080156) (lf 15944730714125) (lf 15944730714125)) (node (lf 12175328519692063694914) (lf 950367) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8389533805) (lf 1062977062656868388) (lf 8389533805) (lf 8389533805)) (lf 3391835)) (node (node (lf 319523) (lf 9298113876334496874550) (lf 319523) (lf 319523)) (node (lf 133604958691475) (lf 882780298318807048) (lf 133604958691475) (lf 133604958691475)) (node (lf 2023667) (lf 108864805060676) (lf 2023667) (lf 2023667)) (lf 981891930814890000))))) (node (node (node (node (node (lf 155653) (lf 1135014318145765392) (lf 155653) (lf 155653)) (node (lf 1466531) (lf 8265006138411358617658) (lf 1466531) (lf 1466531)) (node (lf 8929188018558074372242) (lf 74772964802568) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880247) (lf 127556503011396) (lf 16577880247) (lf 16577880247))) (node (node (lf 92368641532038) (lf 14362894422) (lf 92368641532038) (lf 92368641532038)) (node (lf 855780147877691534) (lf 122604673400840) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104576584825608357357961290) (lf 97859890610188) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 8657969217)) (node (node (lf 10182981046451145187346) (lf 864776894657298456) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 68723839311901) (lf 1004421474092253204) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990819) (lf 9932865556) (lf 1990819) (lf 1990819)) (lf 3359023)) (node (node (lf 51131384569877) (lf 8265069172313467502620) (lf 51131384569877) (lf 51131384569877)) (node (lf 14698537163) (lf 122607492825138) (lf 14698537163) (lf 14698537163)) (node (lf 139104396091621) (lf 103365233573926) (lf 139104396091621) (lf 139104396091621)) (lf 3244381))) (node (node (node (lf 1335435) (lf 1008895937198424092) (lf 1335435) (lf 1335435)) (node (lf 8486285992611741450374) (lf 7896161332227578953792) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 64327403610181) (lf 801715503818375176) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980599027) (lf 118761215164496) (lf 16980599027) (lf 16980599027))) (node (node (lf 3154255887) (lf 1008919579315667022) (lf 3154255887) (lf 3154255887)) (node (lf 1540274) (lf 1004417075240370184) (lf 1540274) (lf 1540274)) (node (lf 68725987057749) (lf 93466273333260) (lf 68725987057749) (lf 68725987057749)) (lf 3285391)) (node (node (lf 5838675991) (lf 954863182198259736) (lf 5838675991) (lf 5838675991)) (node (lf 516143) (lf 115454224359460) (lf 516143) (lf 516143)) (node (lf 129757943210180) (lf 945837291782946836) (lf 129757943210180) (lf 129757943210180)) (lf 3408193)) (node (node (lf 270363) (lf 9297978760649094119464) (lf 270363) (lf 270363)) (node (lf 15839346884) (lf 945863680263340100) (lf 15839346884) (lf 15839346884)) (node (lf 16040911023) (lf 945847188998209574) (lf 16040911023) (lf 16040911023)) (lf 3211625))) (node (node (node (lf 10000343173) (lf 1008913530592428078) (lf 10000343173) (lf 10000343173)) (node (lf 15570641062) (lf 131955623329876) (lf 15570641062) (lf 15570641062)) (node (lf 1761367) (lf 7748398197666958622728) (lf 1761367) (lf 1761367)) (node (lf 141304224653501) (lf 129757942218856) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10035172900632860393480) (lf 1135030264486920288) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1107989974220062870) (lf 14965735436) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827023) (lf 945866977925742604) (lf 1827023) (lf 1827023)) (lf 3457297)) (node (node (lf 31338296188937) (lf 981901273039798296) (lf 31338296188937) (lf 31338296188937)) (node (lf 581699) (lf 12819185706) (lf 581699) (lf 581699)) (node (lf 1621357445551800420) (lf 13288128548) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3293511)) (node (node (lf 1564827) (lf 8265069178910537269288) (lf 1564827) (lf 1564827)) (node (lf 1712209) (lf 1004418179181199434) (lf 1712209) (lf 1712209)) (node (lf 141303419347153) (lf 107764085456946) (lf 141303419347153) (lf 141303419347153)) (lf 3252619))) (node (node (node (lf 13356032135) (lf 1008913531397734458) (lf 13356032135) (lf 13356032135)) (node (lf 4093992997) (lf 9298167932724164952142) (lf 4093992997) (lf 4093992997)) (node (lf 9076798001593970114710) (lf 7748515291257270468616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105567) (lf 1044946172009840714) (lf 2105567) (lf 2105567))) (node (node (lf 3422724115) (lf 105562780467216) (lf 3422724115) (lf 3422724115)) (node (lf 103916399583387) (lf 81370236092436) (lf 103916399583387) (lf 103916399583387)) (node (lf 942183) (lf 1044916484390027284) (lf 942183) (lf 942183)) (lf 3473693)) (node (node (lf 10537361555) (lf 8855274910680699322396) (lf 10537361555) (lf 10537361555)) (node (lf 12027736550504854511682) (lf 14966980688) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7181262891) (lf 945866977925742628) (lf 7181262891) (lf 7181262891)) (lf 3342673)) (node (node (lf 6509830161) (lf 102266795671606) (lf 6509830161) (lf 6509830161)) (node (lf 1080987069898670224) (lf 1044953867785855064) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16846315731) (lf 950328) (lf 16846315731) (lf 16846315731)) (lf 878297594512916496)))) (node (node (node (node (lf 286739) (lf 117658683621400) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 123157785346106) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51133264076883) (lf 6272559592575707807752) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577798361) (lf 115462009143366) (lf 16577798361) (lf 16577798361))) (node (node (lf 5033271307) (lf 15033983072) (lf 5033271307) (lf 5033271307)) (node (lf 1466419) (lf 1004396184519131144) (lf 1466419) (lf 1466419)) (node (lf 138003407855771) (lf 114354578292748) (lf 138003407855771) (lf 138003407855771)) (lf 17249050849)) (node (node (lf 10537312403) (lf 1008892084880637976) (lf 10537312403) (lf 10537312403)) (node (lf 139101174472891) (lf 1062972117538930708) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852597349) (lf 882786895388934164) (lf 7852597349) (lf 7852597349)) (lf 3506479)) (node (node (lf 85837127663781805736280084) (lf 8855392004271011168284) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14698504331) (lf 122609103093816) (lf 14698504331) (lf 14698504331)) (node (lf 1135039063399416036) (lf 115459861659686) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3375457))) (node (node (node (lf 7158066364012550996100) (lf 878297596123529256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 8265105220901695832128) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132995510293) (lf 909801896485879816) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315739) (lf 13959594064) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731956871) (lf 1135020368882270286) (lf 9731956871) (lf 9731956871)) (node (lf 1499191) (lf 1062924286098661384) (lf 1499191) (lf 1499191)) (node (lf 12839492374438441861204) (lf 13288128524) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3350935)) (node (node (lf 12282159239) (lf 12482723864) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 6376095780) (lf 1564847) (lf 1564847)) (node (lf 7986798663) (lf 11140382756) (lf 7986798663) (lf 7986798663)) (lf 3522881)) (node (node (lf 221207) (lf 7600923341861002149928) (lf 221207) (lf 221207)) (node (lf 44535523139599) (lf 1044942872669577284) (lf 44535523139599) (lf 44535523139599)) (node (lf 62129856913489) (lf 111062083518506) (lf 62129856913489) (lf 62129856913489)) (lf 3375473))) (node (node (node (lf 1105927) (lf 12215148598) (lf 1105927) (lf 1105927)) (node (lf 15570641032) (lf 131955757547606) (lf 15570641032) (lf 15570641032)) (node (lf 48934106488855) (lf 103363220307976) (lf 48934106488855) (lf 48934106488855)) (node (lf 139105000063164) (lf 114355383959608) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 10035389081661512712200) (lf 9663873040) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 31339772715033) (lf 111057050353676) (lf 31339772715033) (lf 31339772715033)) (node (lf 106390194929471084095537184) (lf 1044950569250865164) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3227925)) (node (node (lf 84628054252200188107210772) (lf 1008926169741606936) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1630403) (lf 1062942977796333610) (lf 1630403) (lf 1630403)) (node (lf 1621357445551800360) (lf 14496235556) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 3244363)) (node (node (lf 1564815) (lf 8265105207707556298792) (lf 1564815) (lf 1564815)) (node (lf 62128917192721) (lf 1062960569982378058) (lf 62128917192721) (lf 62128917192721)) (node (lf 1085498367919587536) (lf 129754318340146) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3391869))) (node (node (node (lf 22541129293831) (lf 13087801408) (lf 22541129293831) (lf 22541129293831)) (node (lf 7315218445) (lf 8265123246295321624660) (lf 7315218445) (lf 7315218445)) (node (lf 53332287348761) (lf 936823495458422792) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056415) (lf 114356994670672) (lf 2056415) (lf 2056415))) (node (node (lf 10134659219) (lf 116557896908816) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029098) (lf 9932890132) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925349) (lf 7231871355800711905300) (lf 1925349) (lf 1925349)) (lf 3473695)) (node (node (lf 12550627475) (lf 8043645193033766928412) (lf 12550627475) (lf 12550627475)) (node (lf 127008023109831) (lf 778332) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726059) (lf 945870276460675108) (lf 15906726059) (lf 15906726059)) (lf 3277139)) (node (node (lf 15100813469) (lf 9298023804341949300790) (lf 15100813469) (lf 15100813469)) (node (lf 102158438002440724053245970) (lf 129757338304620) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1675407238955417700) (lf 114361826410556) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 10939924496)))) (node (node (node (node (lf 1204357) (lf 878297595318222876) (lf 1204357) (lf 1204357)) (node (lf 96218610196615) (lf 113262583201856) (lf 96218610196615) (lf 96218610196615)) (node (lf 64327672045651) (lf 7453151213295266594824) (lf 64327672045651) (lf 64327672045651)) (node (lf 17181884632) (lf 13288505414) (lf 17181884632) (lf 17181884632))) (node (node (lf 13624500363) (lf 16107724912) (lf 13624500363) (lf 13624500363)) (node (lf 12282388627) (lf 1004400582565707784) (lf 12282388627) (lf 12282388627)) (node (lf 1126021967331803290) (lf 7784923148) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 2105537)) (node (node (lf 117108525670533) (lf 11274616856) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559197) (lf 778276) (lf 12953559197) (lf 12953559197)) (node (lf 7315693637) (lf 7969876226739257507860) (lf 7315693637) (lf 7315693637)) (lf 3211577)) (node (node (lf 103914386186389) (lf 9298140883638609985564) (lf 103914386186389) (lf 103914386186389)) (node (lf 8634058124478159274122) (lf 14966227000) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 129753513033766) (lf 7449731119) (lf 7449731119)) (lf 3490145))) (node (node (node (lf 2483101701) (lf 927848736896958504) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999399) (lf 117661569302606) (lf 57728185999399) (lf 57728185999399)) (node (lf 119311307530389) (lf 1044909887320260616) (lf 119311307530389) (lf 119311307530389)) (node (lf 16846119099) (lf 14093811794) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892706443) (lf 1008923977362178134) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 122605478772748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826911) (lf 14496235532) (lf 1826911) (lf 1826911)) (lf 3326217)) (node (node (lf 13745439023113) (lf 1080969471201902616) (lf 13745439023113) (lf 13745439023113)) (node (lf 11806492703664705601568) (lf 14966226980) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638257863) (lf 1062940778772611108) (lf 15638257863) (lf 15638257863)) (lf 3227973)) (node (node (lf 86441664369572614215221262) (lf 9298023796645367906344) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 114912858267791) (lf 1004418178912763974) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992464) (lf 127554758180906) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3482023))) (node (node (node (lf 9597689991) (lf 963870386754863158) (lf 9597689991) (lf 9597689991)) (node (lf 102816082649227) (lf 138553095848026) (lf 102816082649227) (lf 102816082649227)) (node (lf 119311441748167) (lf 114358336749576) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056879) (lf 1044942872669552708) (lf 1056879) (lf 1056879))) (node (node (lf 936836693155233928) (lf 85771570872336) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1405158271937216536) (lf 115455096930316) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1153045214564909264) (lf 127551134302220) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3375385)) (node (node (lf 1269787) (lf 1135039055815114776) (lf 1269787) (lf 1269787)) (node (lf 1459212463387459588) (lf 12819333180) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15638257833) (lf 950308) (lf 15638257833) (lf 15638257833)) (lf 3359055)) (node (node (lf 2214830105) (lf 9298239969427482083368) (lf 2214830105) (lf 2214830105)) (node (lf 1513271053890756624) (lf 972891875097378896) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1990771) (lf 13288128568) (lf 1990771) (lf 1990771)) (lf 3383707))) (node (node (node (lf 9740061023700435124228) (lf 1008911880586788928) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7315365901) (lf 8265123247394833252438) (lf 7315365901) (lf 7315365901)) (node (lf 14564384981) (lf 81366276538380) (lf 14564384981) (lf 14564384981)) (node (lf 1958111) (lf 127551134302300) (lf 1958111) (lf 1958111))) (node (node (lf 12013723795) (lf 138548129792016) (lf 12013723795) (lf 12013723795)) (node (lf 4362575931) (lf 1004411578487455764) (lf 4362575931) (lf 4362575931)) (node (lf 1925351) (lf 9932570644) (lf 1925351) (lf 1925351)) (lf 3260709)) (node (node (lf 14698373275) (lf 116558702215196) (lf 14698373275) (lf 14698373275)) (node (lf 1035941177349128326) (lf 15838576703) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250155) (lf 115456506216484) (lf 16846250155) (lf 16846250155)) (lf 3211609)) (node (node (lf 1008911880453062800) (lf 131953610063926) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 118211795902611) (lf 9126903816) (lf 118211795902611) (lf 118211795902611)) (node (lf 1675407238955302996) (lf 127555966140476) (lf 1675407238955302996) (lf 1675407238955302996)) (lf 954852740864573456)))) (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 131954281152576) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327135158293) (lf 8707529810309797806088) (lf 64327135158293) (lf 64327135158293)) (node (lf 2056315) (lf 13556744266) (lf 2056315) (lf 2056315))) (node (node (lf 15944059559941) (lf 963883580894396494) (lf 15944059559941) (lf 15944059559941)) (node (lf 16308920467) (lf 891787499385962504) (lf 16308920467) (lf 16308920467)) (node (lf 53332555816989) (lf 91267250044940) (lf 53332555816989) (lf 53332555816989)) (lf 3162371)) (node (node (lf 1237015) (lf 1080956277062172696) (lf 1237015) (lf 1237015)) (node (lf 1135012671898730652) (lf 122608700391460) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6778560549) (lf 8560199058696801173524) (lf 6778560549) (lf 6778560549)) (lf 3473723)) (node (node (lf 846764701413228692) (lf 100066832859176) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15906513093) (lf 891820484734795844) (lf 15906513093) (lf 15906513093)) (node (lf 16175194287) (lf 91265639579686) (lf 16175194287) (lf 16175194287)) (lf 3228003))) (node (node (node (lf 4630618117) (lf 11678277678) (lf 4630618117) (lf 4630618117)) (node (lf 57727112224777) (lf 138552290541646) (lf 57727112224777) (lf 57727112224777)) (node (lf 118761551708308) (lf 8707610875103090622472) (lf 118761551708308) (lf 118761551708308)) (node (lf 68727329366109) (lf 14496464984) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1187857) (lf 1135026963804553306) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 122606955347980) (lf 135801968320663) (lf 135801968320663)) (node (lf 778319) (lf 950284) (lf 778319) (lf 778319)) (lf 3326221)) (node (node (lf 31338296188949) (lf 14362001432) (lf 31338296188949) (lf 31338296188949)) (node (lf 1153027620231151776) (lf 1004410480183771174) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577781959) (lf 11945787428) (lf 16577781959) (lf 16577781959)) (lf 3162439)) (node (node (lf 1564833) (lf 119858042454056) (lf 1564833) (lf 1564833)) (node (lf 8191291231262545068174) (lf 122608835002438) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192107241) (lf 7748524317148222898218) (lf 132507192107241) (lf 132507192107241)) (lf 3195253))) (node (node (node (lf 11208351879) (lf 12483584058) (lf 11208351879) (lf 11208351879)) (node (lf 1053944579064422562) (lf 8265096221399022469198) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 9076798002144061571270) (lf 127552476479496) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457138689183988937637950) (lf 945866978596896842) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 114359947894920) (lf 8855139796094808195088) (lf 114359947894920) (lf 114359947894920)) (node (lf 94905178124558541550600218) (lf 127550328922124) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9445746397715736690848) (lf 909808493555646484) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3490073)) (node (node (lf 3959644179) (lf 102265050841116) (lf 3959644179) (lf 3959644179)) (node (lf 15369674949) (lf 13556768842) (lf 15369674949) (lf 15369674949)) (node (lf 1080992019110461608) (lf 107759924707364) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3211601)) (node (node (lf 2214797329) (lf 123156980039726) (lf 2214797329) (lf 2214797329)) (node (lf 123709085573265) (lf 1062964968028889170) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852679219) (lf 14496235576) (lf 7852679219) (lf 7852679219)) (lf 1597475))) (node (node (node (lf 756683911430455428) (lf 13826023502) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11142328850567594852366) (lf 9298167939321234718810) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1794139) (lf 81370034634764) (lf 1794139) (lf 1794139)) (lf 8658067569)) (node (node (lf 14161436819) (lf 8855391997673941401616) (lf 14161436819) (lf 14161436819)) (node (lf 8389107771) (lf 1004417076045676564) (lf 8389107771) (lf 8389107771)) (node (lf 1990891) (lf 111060607123476) (lf 1990891) (lf 1990891)) (lf 3260711)) (node (node (lf 51129237069845) (lf 131951865233436) (lf 51129237069845) (lf 51129237069845)) (node (lf 12175256455500754599946) (lf 122607492333618) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314408036) (lf 127551134302244) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473755)) (node (node (lf 352291) (lf 8855419040162426601526) (lf 352291) (lf 352291)) (node (lf 133605361377491) (lf 891787497707765768) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023655) (lf 114362363281476) (lf 2023655) (lf 2023655)) (lf 1008895936393117712))))) (node (node (node (node (node (lf 286725) (lf 105564055535640) (lf 286725) (lf 286725)) (node (lf 10773348921001831055364) (lf 8855301948771138011194) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8929206032956583854226) (lf 1044909887320064008) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577781975) (lf 129755526299716) (lf 16577781975) (lf 16577781975))) (node (node (lf 92368641532036) (lf 14631067738) (lf 92368641532036) (lf 92368641532036)) (node (lf 1071961176664260774) (lf 666607518017028104) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104576584825608357357961242) (lf 3758391308) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8657838145)) (node (node (lf 10182981044251920580612) (lf 10469212184) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8389107741) (lf 81370236551188) (lf 8389107741) (lf 8389107741)) (node (lf 8929278100447367282850) (lf 127553281785876) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408175)) (node (node (lf 51131384569869) (lf 8855364982673246896156) (lf 51131384569869) (lf 51131384569869)) (node (lf 15772278987) (lf 107758515421240) (lf 15772278987) (lf 15772278987)) (node (lf 16175177957) (lf 107763280150566) (lf 16175177957) (lf 16175177957)) (lf 3277149))) (node (node (node (lf 1597579) (lf 1008913529384468508) (lf 1597579) (lf 1597579)) (node (lf 8486322021408760414342) (lf 8043735284817523802176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933972254741) (lf 74770549080072) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980599019) (lf 13959397456) (lf 16980599019) (lf 16980599019))) (node (node (lf 5301739535) (lf 1080977171206242382) (lf 5301739535) (lf 5301739535)) (node (lf 1458324) (lf 1004418174752014344) (lf 1458324) (lf 1458324)) (node (lf 53332555767837) (lf 458764) (lf 53332555767837) (lf 53332555767837)) (lf 3293443)) (node (node (lf 5838921751) (lf 963870381587218456) (lf 5838921751) (lf 5838921751)) (node (lf 1581247) (lf 115455096930340) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 8560235087493820203028) (lf 1892455) (lf 1892455)) (lf 3440961)) (node (node (lf 270359) (lf 102265856147496) (lf 270359) (lf 270359)) (node (lf 15839396036) (lf 1004418178778546244) (lf 15839396036) (lf 15839396036)) (node (lf 16040714415) (lf 11408965674) (lf 16040714415) (lf 16040714415)) (lf 3309929))) (node (node (node (lf 13221568645) (lf 1080971124630487086) (lf 13221568645) (lf 13221568645)) (node (lf 127554691580040) (lf 138552693194836) (lf 127554691580040) (lf 127554691580040)) (node (lf 48934106587207) (lf 765686709618032648) (lf 48934106587207) (lf 48934106587207)) (node (lf 140754468946156) (lf 15838642284) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 10035389073414974177288) (lf 1135039058432458864) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653868811560468630) (lf 103360468844556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 111056849027084) (lf 1843297) (lf 1843297)) (lf 3490065)) (node (node (lf 48932092846089) (lf 1008922871206674456) (lf 48932092846089) (lf 48932092846089)) (node (lf 614467) (lf 122606955462698) (lf 614467) (lf 614467)) (node (lf 13282160193960349040680) (lf 13556596772) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3342663)) (node (node (lf 1826971) (lf 7896161319033439420456) (lf 1826971) (lf 1826971)) (node (lf 62128917192783) (lf 972888576562495562) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419314385) (lf 114361155321906) (lf 141303419314385) (lf 141303419314385)) (lf 3449251))) (node (node (node (lf 7305658333200028598407) (lf 1080966176089964602) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 2885984269) (lf 9298239990318203011150) (lf 2885984269) (lf 2885984269)) (node (lf 1777753) (lf 882780301540491272) (lf 1777753) (lf 1777753)) (node (lf 2105535) (lf 945870277131780176) (lf 2105535) (lf 2105535))) (node (node (lf 5570207763) (lf 7822284257551779889168) (lf 5570207763) (lf 5570207763)) (node (lf 138001394393259) (lf 122605478903828) (lf 138001394393259) (lf 138001394393259)) (node (lf 942187) (lf 81371645378580) (lf 942187) (lf 942187)) (lf 3490077)) (node (node (lf 10537361547) (lf 105563585773596) (lf 10537361547) (lf 10537361547)) (node (lf 12027664488512300269574) (lf 14093639762) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040960235) (lf 111056849027108) (lf 16040960235) (lf 16040960235)) (lf 3162451)) (node (node (lf 6510092321) (lf 105565330604086) (lf 6510092321) (lf 6510092321)) (node (lf 1728595) (lf 1062972122102333528) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 107764756545596) (lf 16846315699) (lf 16846315699)) (lf 878301992559493136)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117660831105048) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 131953878499386) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933972369477) (lf 81372987424776) (lf 48933972369477) (lf 48933972369477)) (node (lf 17248887001) (lf 118760544075846) (lf 17248887001) (lf 17248887001))) (node (node (lf 5033517067) (lf 16107044899) (lf 5033517067) (lf 5033517067)) (node (lf 11289920813158002606098) (lf 9127321608) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1126021967331868874) (lf 115454224138252) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 17249050817)) (node (node (lf 117108525670547) (lf 1080949679992307736) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685107357) (lf 122605479559188) (lf 12685107357) (lf 12685107357)) (node (lf 7047258181) (lf 945837291111645204) (lf 7047258181) (lf 7047258181)) (lf 3522863)) (node (node (lf 85837127663781805736280076) (lf 9298113862040845713436) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15772246155) (lf 122609505796152) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 118758396592166) (lf 1957999) (lf 1957999)) (lf 3408225))) (node (node (node (lf 1089541) (lf 864783498371137576) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 8265123235300205346880) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327672045589) (lf 936823494652755976) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315707) (lf 118761349382226) (lf 16846315707) (lf 16846315707))) (node (node (lf 11745239183) (lf 963886881576763476) (lf 11745239183) (lf 11745239183)) (node (lf 31339772796967) (lf 1062972116733624328) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839366271999406669852) (lf 13556596748) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3178761)) (node (node (lf 14429642887) (lf 12885426200) (lf 14429642887) (lf 14429642887)) (node (lf 1581121) (lf 127550328922148) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 909818389160312868) (lf 6912794663) (lf 6912794663)) (lf 3547567)) (node (node (lf 221199) (lf 7822284270745919422504) (lf 221199) (lf 221199)) (node (lf 100949364644900102929465358) (lf 122608700784708) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695761) (lf 114360618450986) (lf 62129722695761) (lf 62129722695761)) (lf 3408241))) (node (node (node (lf 2617319431) (lf 13087719478) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 138552827412566) (lf 1400875) (lf 1400875)) (node (lf 103366625961301253300994070) (lf 107761266884616) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140754468831420) (lf 115456506216504) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 114908697059465) (lf 954842291477086224) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737953443865) (lf 122609103093772) (lf 35737953443865) (lf 35737953443865)) (node (lf 106390194929471084095471648) (lf 115456506216460) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3277077)) (node (node (lf 84628054252196339615170568) (lf 1080983764853276696) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1663171) (lf 1062972119015325738) (lf 1663171) (lf 1663171)) (node (lf 1621357445551783976) (lf 753700) (lf 1621357445551783976) (lf 1621357445551783976)) (lf 3260747)) (node (node (lf 1826959) (lf 8855401018067335692328) (lf 1826959) (lf 1826959)) (node (lf 1513271053890756686) (lf 1062972121162809418) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1153054011731837136) (lf 11946328114) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3416479))) (node (node (node (lf 13745036271621) (lf 927847087293972544) (lf 13745036271621) (lf 13745036271621)) (node (lf 4093943821) (lf 9298140914424935563348) (lf 4093943821) (lf 4093943821)) (node (lf 53332287332377) (lf 945830694713180168) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023663) (lf 1044950569250947154) (lf 2023663) (lf 2023663))) (node (node (lf 10403094675) (lf 119856431841296) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029082) (lf 1004400583371014164) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990885) (lf 7748380189865518874644) (lf 1990885) (lf 1990885)) (lf 3490079)) (node (node (lf 14698111123) (lf 8265006121918684200988) (lf 14698111123) (lf 14698111123)) (node (lf 118211393151111) (lf 1826908) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943819) (lf 114355383959588) (lf 16040943819) (lf 16040943819)) (lf 3293523)) (node (node (lf 12953329809) (lf 113261912113206) (lf 12953329809) (lf 12953329809)) (node (lf 102158438020455122562727954) (lf 666607512983797768) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1675407238955417684) (lf 115461338054716) (lf 1675407238955417684) (lf 1675407238955417684)) (lf 13087408144)))) (node (node (node (node (lf 1335429) (lf 837759151358033948) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 116561118134336) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132995624981) (lf 7674512142180183867400) (lf 51132995624981) (lf 51132995624981)) (node (lf 16510681304) (lf 114362765934666) (lf 16510681304) (lf 16510681304))) (node (node (lf 909820593553129611) (lf 16912769148) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 16308953267) (lf 105012487716872) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956382669815962) (lf 765703198936973324) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17248952545)) (node (node (lf 14295474325) (lf 954855485616750616) (lf 14295474325) (lf 14295474325)) (node (lf 16980123837) (lf 1826852) (lf 16980123837) (lf 16980123837)) (node (lf 7315693605) (lf 882786896999645204) (lf 7315693605) (lf 7315693605)) (lf 3277113)) (node (node (lf 103914654638229) (lf 8855446047466539712540) (lf 103914654638229) (lf 103914654638229)) (node (lf 14027415749) (lf 1004410481660166204) (lf 14027415749) (lf 14027415749)) (node (lf 16175194347) (lf 11141021734) (lf 16175194347) (lf 16175194347)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 1008898686447255592) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 119860592590926) (lf 57727112241161) (lf 57727112241161)) (node (lf 117112149942421) (lf 1062924286098178056) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298289549712696230074) (lf 14496268376) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11745222791) (lf 1008926174237950042) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730988573316399126) (lf 6375637004) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 794719) (lf 753676) (lf 794719) (lf 794719)) (lf 3244301)) (node (node (lf 31337759301653) (lf 1135012667535654936) (lf 31337759301653) (lf 31337759301653)) (node (lf 11806492703664705568800) (lf 12819152934) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257831) (lf 91267250044964) (lf 15638257831) (lf 15638257831)) (lf 3260741)) (node (node (lf 1319067) (lf 113260972589096) (lf 1319067) (lf 1319067)) (node (lf 131405532717255) (lf 108858027245638) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323242064) (lf 129753781469226) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3506545))) (node (node (node (lf 10134560903) (lf 981891933365026870) (lf 10134560903) (lf 10134560903)) (node (lf 129205167055019) (lf 131956428636256) (lf 129205167055019) (lf 129205167055019)) (node (lf 135804250415315) (lf 115457848393736) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056863) (lf 8707908145663846449220) (lf 1056863) (lf 1056863))) (node (node (lf 114358941237384) (lf 7600761199080276983824) (lf 114358941237384) (lf 114358941237384)) (node (lf 1531963) (lf 122609640030220) (lf 1531963) (lf 1531963)) (node (lf 1013431976446263456) (lf 765693303332306964) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3408153)) (node (node (lf 1946378259) (lf 92369446043676) (lf 1946378259) (lf 1946378259)) (node (lf 1459221259480481796) (lf 13154115652) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175145189) (lf 129749620293668) (lf 16175145189) (lf 16175145189)) (lf 3490127)) (node (node (lf 2214830097) (lf 7600878309163263246382) (lf 2214830097) (lf 2214830097)) (node (lf 15101206735) (lf 114355585384528) (lf 15101206735) (lf 15101206735)) (node (lf 7986913395) (lf 13556596792) (lf 7986913395) (lf 7986913395)) (lf 3473791))) (node (node (node (lf 9740061028098481635332) (lf 1080969474624847936) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1433647) (lf 8855419057754612645974) (lf 1433647) (lf 1433647)) (node (lf 15101272279) (lf 9932275724) (lf 15101272279) (lf 15101272279)) (lf 1958079)) (node (node (lf 14161207443) (lf 7822347307946563190800) (lf 14161207443) (lf 14161207443)) (node (lf 35738222026781) (lf 909808494965243924) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990887) (lf 103364025614356) (lf 1990887) (lf 1990887)) (lf 3309861)) (node (node (lf 8043618171440365453450) (lf 117658213859356) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035945575395639430) (lf 15839256684) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772246187) (lf 127550328897572) (lf 15772246187) (lf 15772246187)) (lf 3227993)) (node (node (lf 1335331) (lf 138550679928886) (lf 1335331) (lf 1335331)) (node (lf 133605361361107) (lf 801715503818178568) (lf 133605361361107) (lf 133605361361107)) (node (lf 2023543) (lf 129754989428796) (lf 2023543) (lf 2023543)) (lf 963859940119330832)))) (node (node (node (node (lf 1335431) (lf 927831143905607708) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 138551351017536) (lf 127005875364007) (lf 127005875364007)) (node (lf 51133264076869) (lf 666607519426314248) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389615707) (lf 129755928952906) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946296333) (lf 963883583041880142) (lf 1946296333) (lf 1946296333)) (node (lf 133603213598867) (lf 1004411577682149384) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725718605909) (lf 11408850956) (lf 68725718605909) (lf 68725718605909)) (lf 3187075)) (node (node (lf 1677910035) (lf 1134999473395925016) (lf 1677910035) (lf 1677910035)) (node (lf 532543) (lf 108858027065380) (lf 532543) (lf 532543)) (node (lf 15906709733) (lf 936830092528189460) (lf 15906709733) (lf 15906709733)) (lf 3506491)) (node (node (lf 103364831715482) (lf 7822239234749645635624) (lf 103364831715482) (lf 103364831715482)) (node (lf 13960298692) (lf 1004411581708681284) (lf 13960298692) (lf 13960298692)) (node (lf 16040943823) (lf 1062940778772758566) (lf 16040943823) (lf 16040943823)) (lf 3260771))) (node (node (node (lf 2483200005) (lf 13087653934) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999369) (lf 117661971955796) (lf 57728185999369) (lf 57728185999369)) (node (lf 972894631594852500) (lf 93467615510536) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 68726792364093) (lf 15570108508) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 9346855575561) (lf 1135026965952036954) (lf 9346855575561) (lf 9346855575561)) (node (lf 855784546461073558) (lf 1564684) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1843423) (lf 115454224302092) (lf 1843423) (lf 1843423)) (lf 3375377)) (node (node (lf 31337759285257) (lf 15033171992) (lf 31337759285257) (lf 31337759285257)) (node (lf 140750441922720) (lf 1004411579695415334) (lf 140750441922720) (lf 140750441922720)) (node (lf 16577781927) (lf 458788) (lf 16577781927) (lf 16577781927)) (lf 3211591)) (node (node (lf 1826977) (lf 123156577386536) (lf 1826977) (lf 1826977)) (node (lf 8781650092566125297806) (lf 936859779543466058) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192074449) (lf 891806192492920874) (lf 132507192074449) (lf 132507192074449)) (lf 3277173))) (node (node (node (lf 13355835527) (lf 13087752250) (lf 13355835527) (lf 13355835527)) (node (lf 1053937981793255562) (lf 8855392031758801862734) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8191327264458147414166) (lf 129751499767816) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105595) (lf 8560235117180634153034) (lf 2105595) (lf 2105595))) (node (node (lf 1204243) (lf 92368640737296) (lf 1204243) (lf 1204243)) (node (lf 103916399648939) (lf 129749620613132) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 936830091722522644) (lf 843877) (lf 843877)) (lf 3375389)) (node (node (lf 6107127827) (lf 7600896313666168111132) (lf 6107127827) (lf 6107127827)) (node (lf 14295801989) (lf 14966931530) (lf 14295801989) (lf 14295801989)) (node (lf 1925227) (lf 909835981346619428) (lf 1925227) (lf 1925227)) (lf 3244369)) (node (node (lf 4362346521) (lf 131953073193006) (lf 4362346521) (lf 4362346521)) (node (lf 16175079633) (lf 1062972121699680338) (lf 16175079633) (lf 16175079633)) (node (lf 7718199347) (lf 753720) (lf 7718199347) (lf 7718199347)) (lf 89619861536784))) (node (node (node (lf 79174032212100) (lf 14227767331) (lf 79174032212100) (lf 79174032212100)) (node (lf 11142328850567594819598) (lf 9298239996915272777818) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133398278219) (lf 1044916484389896204) (lf 51133398278219) (lf 51133398278219)) (lf 8658067553)) (node (node (lf 1220629) (lf 9298167898639304491024) (lf 1220629) (lf 1220629)) (node (lf 68723570860061) (lf 945837291984273428) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925315) (lf 114359142055956) (lf 1925315) (lf 1925315)) (lf 3309863)) (node (node (lf 51129237069837) (lf 138548935098396) (lf 51129237069837) (lf 51129237069837)) (node (lf 12175328513094792527882) (lf 1004410480989077554) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091627) (lf 93469628776486) (lf 139104396091627) (lf 139104396091627)) (lf 3490139)) (node (node (lf 417827) (lf 105565599039546) (lf 417827) (lf 417827)) (node (lf 133605092909203) (lf 909801896485683208) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023639) (lf 115461874925636) (lf 2023639) (lf 2023639)) (lf 1080953530431176720))))))
set_option maxRecDepth 524288 in
private def p24319 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1972274c79f09d11e6e3ce84e88ddf1e6c27446ed8f4213a20dac6ef03691bae37681b48d571bac0da400f8d56003a353c6a7001d1a8e351800e8d3b1a7400742db86420b6a16ec32105b9121e25c848688a312ec228444f8976113a229c4bb08a50ec625e83b086fb0d1c1be4381868e0e021bdc34706f50fbe1a483ee899b12dc26644cb896e132a692c4271a4933be0f38cee85db0ca4176436186960d82043c4c1010d0cfe0f9833e9e5b08047964f3384063cca793c3291e4d3cc61a88f309de707947794ecf8d0e3b3a7a7c1ef1df53bae2f48eea9d730d0c75c4f4d83da1362766c3211d993b0e1a28ec29da713047694ea9865a3aa27a5c5211d410a1e1968286878713141e1425b8406096a12fc20304bd0976101825c891f13042474395869e0e521dec4c507790eee26283ba878313141e042c186560b02162c32b05890b1e19582c685e30ca417842eb86520baa113c201044d088e100822284530804114426184060982204c3510811100e1a88402844308041104377869a0dda232c4c308c9118e261846288c3130c23042bf86560afa161c32b05850a8610282a084c7080c1314375869a0dd21b8c34d06e10dce1a68372880f0d44203445d8986117222fc4c308bd0cee193833a86730c9c19c4e8d8b363a3224bc4c1092d124e26084928923130424844958982125226bc4bf09ad135625f84d489b712fc26d4f1984063c6277cc1eb1df13ace2618eb29d770cac75d4f49829a1e4436cc7c70db10a2611082270a760a22781cf0306b11c4e3e387129e8f16742e54f4580e2312a7a1c5f106b233c639c87c099db33b46784f418da21f0279fc05d1a46089229fc53f0a6e184a729c2050c5618941504d23816e02cc016435986860d6268ac4f900420892677c4b70d0e1332208ccef082210a42128d1299df33bc20e84191a2933be69184311ca5248e6778923122a0b2c4ce4923859e248a6d0c6290c9533be49789e7059a26aa202c351080933b66768cef08623682676c41d083233b279ec301094e3cd279dc15903193ce60b980ab03a11ba639786e89e6b079c79a42ed8c560bb2268c4b709a10d8602383608b3316642cb85069b4b12dc0ed84a70999368e33086690c8d10162f4840499e333c46d2841b1b453cde7048d0b083638d2202c0fd08093cd625b8687099a3b447454f33869e15dc28342ef86520bba798c0f3080d3cbe7958f2d80b2089a795c53f0a7619e2147c1ff051d09d613a8c829e530d4407984049e4f18ac1774ecb8d163b2a792c3510809248e49182c9125d1ace3c586b29e4701140414f21858a04b40414f1f869a14d41ba4ea3840214dc11147059d461c1278ec0a504fd3c6e0b4819e9e3315dc04a82609e2f07a406c428b865a0a2a78ac32703d60ce2789c1fb009e0842788c50f0a953c3e1438f0d8b4a1684283435586860d5219fc69b067d3c2e334865f0c310d6e28a835a8e731e2c39c46d18f161b42784c7670f923c1e3dd85f09e0b0d0c0c18eb91d8e3c0e39d86d38e421b4a747c5411d1d3c0628f85371db93bfe34d81f306793bf62c98325014a09f23d7c7cd0f9e1eba77dc0af01b13be618c8ef78d1e0cf219ac67f063e079c18183349deb164c2bd85b69de712dc34183cd099d3bc60f7833c9ddf0d0c28a83568e233b74344867881bb1f2438840d781ba06ec06b4eed81620352775c0fd08110ad619182b48d631ac43994ecf863e3b3a774c03706ad3b9e2618e97005a05940e84ee58e463b8e3ea87049dc306f40e680d4831712dc267818b1dbf1e3c370c7cf0dc13b7631386250a0d3b6e6a48d8b045e3152112c20104493a3e1008e8e9db30c9c34a833e9daf0c9c19f4ed5835e03221dfc4c501760efa769c62d07ee124a768c72b0f2b1e5c3ca4ecf83ce0cda766c62302c60b6a765c5970cf1136625f84d89d9307cc19f41a3815e07bc06941a1834206dc0d14ec7886203940844ec58a22081a761c52f00a60daa760c0751d7f1bcc358c7cb0d61186e2ce85ce8c2f186c33086168afb15f427385f29d7b02f403f4ebb8c1604c416147498e921f243984eb98a320104218835a9d6f17042de86789d6b107407381089d67182c09884609d63076c0da84cd0dd61f543c64eaf82123ab637a86cf8f561b3a755c3d90b36173a754c59d0515021e3148492810b021c008808489bb12fc26e45d38c1a183c33c45cd8b9a198c2e940ed81de03b40e84ea78e221f243dd43bf8b4e0efa752c32d0511193e26285a707851936326865f0c9d1c0626283be8d5b1ab438047458f161d12751c7d50f591cf63e487488d3f1a7c39e47038f921c0a3b6c73f0e951a96352876c8f4b14a41b447518a961a8635087a48e7f1a8439f4285865a0a12354c6a90ea13a8621c8e9e8df71f2437d4e9f86960d8274ec52b0a953a6e3c986c58f6a1b1274cc1e903353a5e095812f00593a56096812900590cf6193833c9d2702940654e918b9e147c2e84e8f80ca089a746c4c107b20e141df4e8b863e0cd2744c07900f600b2743c09f018936de64f82731b6d3a166418d5304da34e2741c27319793a060dc81c1033d39fe0dd81c3033d39f6333865f02d20bba73dc05d00c20742692c40f083e349273cc343084e0d5273bce771cf200c401a8c749cf339dc605803b17dd39de0198039007e2fc2199c1e70665) (q (ReplayFast.packedGroup 6 0x742829c047010541460cf8f1b02ce0982827c1ef1dad4136009801b0105284e310861f1425412e34c8ed68eb30c5c3ac5049865205a40e8504782d60e2c24a504586be0e9a748c65f0c5e18cc7488506a08712942378f34a0833eb480f802c8c831a0c2bd861f093619027b8c1e70e463dc281fc5a701760f0281ec26716253dfe05a8f7e9b53350465482671b510ad609382b4a0770bd47c7c2511f1d40e60cb80eca06f0b748198e8aa06b094417a862302c63dc416e90338e361c927f6cfed06ad40c62b6825e9dcb3b94129502f83ce3dc2816c09f19053ffe3118ffe8eab1e743aa4ed583ae1b1c3738ed4a057029c0eb83c920533f0474d80c8a04f0fc423050138b4e404a812c57504c1408e30f8640a00340040c65021808a01fa80fc165021e066a80ec13108c5406e2048440a03308542d04f218cfe3c8280bcd23051540561a8834f0921404e05d828a9fff094477e8fff05b940461288efc833b05a40ce42b58bf20ad2807c3bf1e323d42806c38d201705cc24a5007870a401a36bc6d70311402633e81d70af6027c77a50078cbe198c802c4952007070c38046e98dd2063a800c6e70e3d3ffe38d87069ffb1a6c26d4ffb838612527fbc213050e0a143378ff69ff3084c1458ff783920b12759c3f11d653fd62a0806506ed3d4605d8f509fe71af439d4ff18cb219027f7c52b1fdb152c7f5c6a10e653fa60228f0100593f9e1c2839e9fcb14f41bb4f818c523e027b4c1e71ed13f8e05580d88fa3097c12d85770fa1113e236812509a2113c7f0c7710f213f7e745818f1fbb1b9c3954fdb814e03227ecc68d1f0d3f5e34c8ef09f9f05940b38e889def05940b3802c8eb307bc77b47558f5a16da364c593014a1d643aa86c90e1e1eb47e74fd58b2602943c687931dc61b143d98fcf9dfa3f3c0644fd38c0619e21d7c595075d178e2f1867883d707ac34c833c9fa316541294fcf84da16da7e6c54b1f971a843794fc98e561e542684fc780b601fa7e2c3050d023a2a7e1c0a501913f06254867f099d3efe0ac862105b93ef62b6825c9f771a5c7c34fb98d023ede74586410f7e1c927dac25105b93ece7468385017202d424883f900593ec63148faf82d63e027adcf5b0b6d3eb608a819a9f43027c7d04fab8d1a3d722d0c2850516168413046c38db21b0a7d4c51d1f4f010c1a98fa5840e1be439d4fa39d3613427d0c0a504a2032477e8f9f9dc61afa7cec0a907613e6e2548ef29edb18d424b4ef383b60f3404f8ef31eda1e4c0d786c501913e661e68f689f2f1a5c7ae4f678b223d9a7cac0a51f273a2c7ba80c89f23164c7bc8f5f0b6d1f460ba84948dd31ba43e84ca384e6328a7c7c1630c460b727c6c25f05e13c8679084ce9dab3b540c74f8b8a6e08927c4c12502a13e1e0f684da9f0b05ac24a4f8383860352244c15b0946187c2444f81870a12527b6c1db1ed93dfe1c480969efb0e141df4f598c421f3c2c982510f5a3b8c38c8f5904a53dee1c285bb82ea18d424a45b58b7619542da4f7983b23dde3428e8a9eeb1b1c3954f73815e3a927b8c6871d153dbe2c586469edb3bcc76f818e9ed7056c0c74f698d0e3a2c76884ce9ecf029c1d74f658f6616e2678ccf106a53d8e67885f49ec319447454f5f8e5a1ee27aec1f107c2136a36bc6e10dad3d6e7aa84d08dbb1b743954f59835e0b727abc4cf1eab1e543db4f538b3a3a927a8c5a71d493cfe2ca827e8823104479b4ee981963ba42dc46e58d8a1b9279cc6a50e6d3cbe30f84868f5f1ebc3204f218c821efc3c74f1d9d36032a11bc2371aa10cfe193833e9e1f04940a64f0583d63b5a780c05500ae074277ac0c90b6e3ba636487b89d9714647a14ec9814e032a763cd430a323552762c67f09521332758c41919f13a4e2ce82869d0f1c6416d4e7998be145462747db896e3ac2144c20105111f661958f208faf0cb478747d584023cba0c5c1db03151f4e1008f3e8f9f19f477a47cd83ae3a1a3e5c4c11e711f263138eca84eb09c413a47c7864a3c721adc2011e010d0e1a1835a8f8b0d0c77447b580823c123d2c6971d911e5e1a287a48f1707e4762477f80823b1a19bc6890c9509f618f833684a70c9413e41fd83fa094a1c1c34707051cbe0f18e92899f12dc2674365868a0d921b5c34506d5083e0fd820e841b07ec106421183f6084213fc32504fd0dfe1a3837e856f0c8c15b427b864a09ea103c1f9040d0a460ff829086670c7c1994331863e0cc21abc34306ad0fb60208e7886a70d0c1a9434986920fb21b3c34506cd0da61a2836887d70d241f54489897212221d7c4bd075d121625c84848e5b1cbc396470f8e5e1c3a364c72f0d9106d63cb81b48dcf1e5c37347578f2e1d5a390c7970efd1b1e3cb86c68dbb1e5c36e400f8e42003a37cc7210df11af639086bc8d6b1c8435a46a78f161a9a3c4c78b0f111d8e3c587628d771e2c35d476f8f161dba3d9c7b50f651c2e3da870a8ee31f1c3b847bf8f9e1f323bdc7cf0ef51c6e3e7871a8f3b1f543ce46ab8faa1aaa3aac7d50ea91c663ea87188f571eac3df47878f561e1a3bcc7ab0ef11c5e3d587168f0b1f143c2475f8f8a1d7a3a6c7c50e991ade3e286b68eeb1f2c3ba475d8f961d7238ac7cb0e291bbe3e486ee8d3b1f2434e47678f921d9a32ec7d70cb91e863ed865c8f3f1f6432e479d8fa6) (ReplayFast.packedGroup 6 0x42743ea517b8a6245ea8acc49d22b1465601f8206a1f7105c87d5193807a0d62866c325219929ce24e8a729f370c1c7cd4f9983ca3e628bbc12d22ed46461808f7897f7010c5fd50918c06424216dc2ff05b53ca621a8f289f8b07647e24fc183b63f023d2c3270f490cce3438332a2cf0f5c8b3518f88f241f28c6c1b7038603624a6c41d1299462e28c8358a3130e2405a83bc9f4b143c0218fa4a03b182c80e51878a6214cc33c4a3794a223bc1e48a36a30b05ac249518383da135a8c0c66f0cd617ac2cc517f80c60dca8bec1c10372066a849c01d0256424a8bdc5670a3e141a8bcc53906e945de10c82c4a0df08fc8375175948e11bc4a1517383d202b40e8517181ca262a8b7c4c501620742407c1df02992036406880f0a0d45b60ec81e303be23228b5c7850ed545a62cf8506a2cf0e148b2d00709b606dc0dd84950cd61c028b1c57b0cfa16da1d8c0a7079616441d8469b83e61a6c26c51618cc619ac323515f8d1218428acc15b22b145760ed818ca2b707941e49076a2b3076c0c751578f321cb4767494d807e25328aac5dd051d454e25f84c114a225e42548a54a1f7039c87d4eaf80b201fa52fca3f08da290a4c5c03f1d5e081a4c4c989131523f652f8a71079223f288cc47f223243c28a8c3ab08fe28da8a7c44708fe29228a6c41d0be1452e7528228a29342941034f4380863d0a869c6650ce2150c3094fa58476081a5e7c23d21a51abe37d86ae959f010c7d24abd957a44d45674a7f979e11fc5ef499b933629fc24e8a80969f09cc1338b4ea2170eac885513da27a1cca8a3c56d04c12cf61578b3ca1bf079c343827d1da233ba7d1d0df0e6d1bb600a8e9e8d530f2405381e51f46032a006c47f068e43c43a786a90d4a1bb400683eea28b01248a1c5231d3d45062b6858c8d6f1adc050513f84761e2a881c47f220544f63508544a277292c1e38a4ca217014c2978368929b176c4a68eb49307130426283ab08fe260a351c6a30e9a442a89cc4ed04c1449621b9124a26f10cc1b0513589821314884c0950aee0e52367c6cf0e6e0d527a0c04122123ae24a9c4bf098611ea4a8c4c309823baa4a6cf410be5086e16182c5052e086c28349119222254c4a684a912a1254e24e84a312a54426884873a9fa302a47e851339dd61102898c58907c944be89484cea25b16242e5512b8eea1cca772c0a90b2a3b927b2cf6504f944a67aa85b89ecb3d94394512780b2020a892c4c3098203cc2014eeb86a23baa891c05b06e53d363468f4c9313263c24d89889f6f1a0430f8fb6a2430f7c7dd511f84020912831c3111e4d3fae83189729223242c488890c8c331a4430c45499fd615227c1c1b71f0544763498f5ca237014c106511989ce0fba35cc1090d9e1ae288bc2df1e314456050837d079212ba889c66b091d172634886110cde1722888c629091d0f4e1d483d2a21f17fc23d510b811a442a886c52900a20da2885c56106fd44263698106a0b3182c82c4bfb807600d45fd506b808641aa883cfc5220b1aac3914fdf83b23f7a881c0eb0bbe0fba880d0cd0f3d43fe28e804306ad43f63d3873906a543ee23f83eea1f31ab439d50878d3a1b2a027c04f045e421a87bc07f048543d6027813f00e543ce229836307812a5e59b822d045e2a5a878c08d08fe0e02877c5290a952cde59b8b12a1930164810479787561e5a59bcb3721922d141338abea1db199c33986149f4b3e941ab50eb8bb617c2358c03706b21ac403a50c986520cac196825d2192096a874c6b321b9439e07882a0a1cb426438287c6a1c708a402c824ca1c31cdc2ee90df8f5617c286cc04321b2081a86ec05100ed436e01f813f0472421a86cc6f30d4242ba86bc73b0df21e2a86ac577012a098a869c0350f153f2e7e585489f9b144411d8fcca1a315941bf50cf8a223f367e6878aa19b12f405481b4a19715040328228a19313d400d82289fbb3f740c650c78a520d92862c4552187016c1bb50c1811e15941c050bf8dea1eac2f650bd81fa17a41504f4b80923d2a85dc70f0f4142e6194832d1f793c1e2ee80e521720a3c06e8f06a1730b3485bc1071e8217c285ac3e301b142ce2908e9ea16314a4028836a9d5b00fc0838ead040d42be2948f109e53115479450ad88aa42ae29a8376a153177c0758348a14f17c4852c7ab0de9428e0248e9ea14317742f8509f8a420d8284ec32b065a426e02c8220a133164c2db5097864218843ce50958d0a3e4e0f18f9291d742544758a39079623c2475c3cd078e23aa84ac8f314760f2452b509389ee0dd4848c3ff08c9178e2f385e2a11f0a7415343af81520eba846c6610cde172a845c1e9033d422601a82390a36421e03b8ebf9d7e081a842c1750c6a124a841c6890c2942063498614a0ff02ac056802ca0fb1a4c7a6507b8d1a136a83ccf7504f90b6e0ac862105b53ff60f98ffca0ef19fc24d84cea0eb1a4c26c4fdb83ca0f247ed4fbf860e09447df50738952063a19cc1ef067141c61f08a58a0df08e46a8506da0d2419a835c51d06b141a66a9823b1c89419e6258de1047a34fa832ce95005a0a541614a73894612845395063878e25f2830c1ef1db1417e65c82731aa1417665382731a7d416e6a68e3b04e632d282cc13108c9244624d8910a0af187c79050559aaa3a0c7234f15862a3c5207dc0fb01ee))) (q (ReplayFast.packedGroup 6 0x2bc09383c50b123eac331904f0cd6034c0e991e10c960bcc331866f0c2a150c2bc858f08ce457450e91d314354576233927114ee295a80cc15b093a4572093c165015e19ac33180d723c2090409380270b420ede188864a824f198c2c491e101ae19bc30a846702ca09048d885430b4e01ec03c80af23f6162c7d5904f0af218e43358f0d2446480c77d81d3076e02541cf864b201a427c7a5843305e611d480c81272123286c93b8a1c824f163c9388a57205e3cd47f5849d024e1c9a80cccb11a92389c7168cff1c46146c0c1894c9183127479a43b78cd619bc786802d203217ac079908e82cb0edc2c481e90636422c907816702ca46ac90992571d110ede2c486630ace19dc3358675076e0f6c913921324ae16a48bd8f2b04890ede2b385890b1619bc928921d04360edc913925722f649921dbd18d243a162492885672346162c7d58663209e15e433b866f24ea3e048b781d3250a150c30a8467076e081415282f310d6163c4609271247a3cd21dbc6630cde18542d1921d0b163eac2b38507076e168c03d807906ee11ec8c483fb053a3a221dbc47506c20e7c1c483b721223a22942d21d0ace1624928858b0cde086c932523d9052127445d51a3a47a468c06b52838cd619bc2f552818d0a09f293fc6850b6d49f64fa83c713dd3ac67588d00a4f7077c0a5527981e2046a460c82510c6230417b9270a4ef0f1c50a527586223c9c93a820522d149d6188829b1e4d3d6e3418f5aa4e7079c53bc68709a23b44817496386020bd44b149fd8d0a16ca093ca7713fa253c1658126a4e31a142d992219ebe3dda10dd20b04353c9e17692211e4d243692681df03b22432243c61f02b6128c243526f87922852107c053041d49b60f68f1aa4d7045c0d0526983721362469c1df03aa234a933c1e709a14996126824500b248fa931c0fd080d49869228464a4770a4c91d82eea4bf06dc26d525d81e610ea92dc1b90589496614b85eaa45f48bc49f51cb82e2472a92bc4fb0a0216a2928c34d24a14956079811aa4a70be44ae5251869e484c927c0b107790fd61fa8460a49b079c0ed81e11209492e24e84a7148128be2508a2ea49307c426e4fc98a720dc2766c1b91f91256e4ad8ecd12d947e67a491f881b706e406d5247926607544b743fb8cd619bc28185eb07f600b2909c4f9242548fe33b866b0cea198c91f4ebf8cee19d414082831d7d491602f8374a48715c412f52418126074291fcf2b045148f6298853b0495418e14990632477070416152398046046a8e1c203040a21cc8e1885aa3a3040c255867f08de474290ec1b92439132e23784a7099548de18b8efea46b047416347db893a056c3ed4edf89523b7c83952338ae20972918c6ad0f8548be1e38938a0331414281829d0536406401652238636488a916c5310ab948ae1008242a45307941e484d0a44f13dc27e85a8a44b0c5477f5223a116059c0b28e89235504b616182c1025a0892910c17104bd487e33586632431036e0e480daa03f035c06c918d203e066c022907ea43b072406c521b87c6035a1f9c3f308c148662c48646a42f0704043521588f24202909c4ff0b5148460f4920f81620f6c06c43f787ee0e14247520d8ace16320b4c169061e0a4c177520b8402081416052098cd6198c32551d183aa13343c8878f0db21b848e8814ca0030b6c17f8159200145a62d19168a40f0fdc8c2520582d2418a901c21323fd4806109911aa3ff0a5c160412f88c2117409783749e930d441a6845c8bf308141a885e90a0d0ad618b833a824f17e4093866b0cde1dc438982b49b4b11bc0f081031e9236928fec6630cde18528fdc203040246c28fcce9708c50ad622882b507ce0a342f551f78122097a8fac0e7131547ce0818152a3e30b7c12e51ef8d8e1c7a265cf49099547b61498ebaa3d704c416341eb862a07aa8f4c069048d3b7e76f84cca3cf0a8415351e580b60ef28f1c1b70925478633786630c25477e0f4916ea3bb0f1c8edc1e123a506b61098244831706b40c551b98d06134236bc1d50dae053275fd1b903a101ce75f8072a3b314a486751d780860d628eaca1d059627d28e9c6830b62134288dc1310589408e02182068ef7007403f46e98a5e446a0d3c77b0e49064e0f883e101b106460ad86e92045054e0c881a50325053e0a981a7029d47460d6818ca1fb0dd405b82849e2343f478851cf85be0c728e6ca1d13ea0b2c4a051cb82da3a228e4c2df054d471e0308226934724744d982cb1345274e023807e939724744e5846f13a5471631c85f2a38705d417851c180ca08928dcc1c323720a128dfc06308b60dda8dec3f108750cce0f38332a35b004c8d646b180a21ac28ddc6630cde156430951b985ca024c2d051b785ca09827e4c1c901a50cce3438fc9066546d623c83e4a367016c78f51b1815e0a122d8c7930f6616c28d7c2810b51421e8438108a35b006c03f51ab836e070c069419983d206628d4c5dd1d95469e02d8374a34b275418189b28523177407282908a9315241ab51a387b616a28d0c3b322f1467e0f480d2a2ab03948aa519d850209727f6c50f1fd9466e23c90749d2319ac74851998a1a17c287ac23321e9465e01e8356a0af126c82b50e58b26439286cc50f21b1417e82f8e44a0e7076c8394f918d0a3e427acc2fd1eb13e560f18f948fab) (q (ReplayFast.packedGroup 6 0x12f425c81ab0366195c2d987b70d8e03143e68267013609bc3bf8b4b06fa2e645c082df1e322f2a598c4191e712cae5988b2e800302f427784bd097612dc97f84250862106497292e707a21d6c3ae869f0e663bbc0008367163e2b945938f2916554b9605e8509097a12dc97d92e506ad4bfe05e85090e693ce61ac8f3925fb12e425d85db07d54bee02192fb1663147c5984735897a12dc1e8873506a54bee01e8adca2d712e425d85db082a4bec8b583eaa5f712e425b863d082a12b297cc1f100fd4bd602184b9096e4bd41a187370f0e2edc97bc63d09594bd62158bb6a18f12f425d90c6a5e708ec8ca52f1811a0df2977c183095d4bb62d783cea5d703cc01652e980a20d9a973c4bd096e43fc972c73507a14b3e25e84b7259d177e2ef828e9fc315841c04453a3723f8422950d5a466435438052e38656180433c52db80ca4b6a970c31b0c994b7e2ab85510a0d4b762ff86129cf739ec11452db8a820dd296cc60708c54b5e1739024a5a34b4414352d592ae01c448345e5803602cc1138ea88bc317942f08678a5a710ac20c8d70a5a302cc13052cfa1fe1cd41e752cd8a6e089a39ac75f0e694b2e1ef85d0a593075c183809f031d0fde31683f6a58f078c962c3031d15186e348861aa587078c17a8e8a9e7f02a479f52c18b2a082c3e352bf8bfa17ec28352bd8b261f1a95dc591079616da95ac1e325693ba60f180a70d0a16441e58ee8a57317fc23a8610a56f078c03892b5a0f2032a36ec6dd25014ac634192b0a5671a2432352b183ca0f3426852af8bfe118a93cce3d1c86107c7044d93a4f2364c11d82351a594ab62b58394a55714dc12152a98bb60032953c3a322860e7a952cff50516169c7e452a387ae40fa950c1e324794a7e1a7834b07494a760f18e8aa17712f41928595217609fa94dc83f10be3d6444c508f8a061414847802ca533017c1dd52978b2248f2922c4f724893bb67768e031c8610c468252958c420692949c4eb09ea1632948c08100aa016c1e0528f8796425293ccde124f234fa02fc37700be1c0220dce031c62106c68250378ad216327bbc5570aa23b720d2c2f504a21a142c981a504a606a40d79036834b1c1c771871b0e460b740d28f76a1a73f441d787570e192dce8698b72a51b156c085c6910ba10416085800502094a2e29a855c92530b3c164892892db129c24c896c94f729ec54084a3132d4a261338db4929b146c4a650f5806643d281ac1e7206932362b88c8c8a2b147428a48d383ba234a1f9c60307e54a1e3148494856b1a3c15a52018c0248027cec5951f3946762b8919ca127180c84952078c5a481a942c6291f09446e305911aa38315048e050478c62411a7d9d0151f654a0e335866322de19224aec95d2371364e6c9822d1aa145be2de916ea4ff295c529849d12f949e61188d82a0bb41746f1527783e2136a742c015003a020a6dbce851ebe36dc1338cbaa4eb016c04152658a6214842ae5263802e007c0415257878e224292ac05b22f1494629885a8944f28a44b5849d144d488e0e08492a35f12b43c28734959f14745674e4b9df6392a8d4c1830212002c050421180a608426bec519008210c46be4f37807a46a2758d2231d623cda7abccb9046232626cfcd9f1be93bb67768d0b085633e2776c42f085a38226cfcd41046236126abc1f107ba3bb229dc53b044527f64fe928093d727ac16689329a771a0c7ab85b69947046402549cd88d627322d8c6830b62133a646c53b235d30f661e8269194530f6646826d1a7528162888051140930de61e8d5724a230da61ecd9f24a208b461e4d9f98c608bc6cf5251847208cc69a4f5f9d0a09a46db44cb83b6040c2654963936e26fc1e389c092b7258c4ad49fd9ebe27f2923c9ab0602255a91ed23d1eed48be9178940a47b3d7c93f50d1811e43427b1c42b1d9535f67b183569a2335c4671841d1af1343e28c8d7c9a1b343468884191a1d30ee11c8c3aa44f0aac93c82a4a42710647654ec78a36391a6bdc2331a59145628a850f1af5395e28885170a3a395a725c53b0449392634f910a98e314ac11890ce98cf10d492a4c659d8e146c28e8e08983f307c218841b1c9d307e725841d1c9130466328c111832106460f4c6598ca10c420d8c7098cb319c20e8c64a0df08dc62e9213184508de83782371a5941be11e822f1b25419e833906f18ba08ec61146b19a8a1ac46a152239e6e10742188dfea42708f41188c3aa41f176c2f95203948a28cc1e38a42a347360c625822f1a7d034e8b0858901a647848b7c53122bb147c2ae512f949611ac49f4ec18d0644ba75fc2812485281601a8ec1040d034e069916092cb17a4931495b92b625ba486cd4904e632c2408c81112ce0bec4ff47b1921a1ec24aec6832251256e17d8a0490230c0417a895c8e3b1c743858fd08f63493492346eb8f661baa201c0fb08051c6618082f512c905961288fd0824f079c0ef881081a719ac3318165015e034c093802723c2192c12083110b41049e093816501a6034403c8069015e0f148fd858b0b123eac331904f0af219ac2c7866f1e1a480c325922305e60c448f086150a8609048d885a11d7e008c806811d026611d422c9283051a119c8ae8a1d0b6a1ec43d686d90e32256c8b7924d03aa24ca8b7d1d3145224cc081814aa2bb24348ae40d382ca) (ReplayFast.packedGroup 6 0x409a543c4bd097628d4541c3fd22ce0ee23d4cbe508522c223b5c16f0059196e3b584250cb51dae3c28ba887fb12f425b8a3907720f3c00084b7078a1dac1a887a907fa222c8b48a8306da18b4283839120092a0e8b483bb07820e440e492d90a0d1dae1dc8385078a1dac1dc4a75870a1c023e2c1b909ad0ee61dc83cf078a2cc23afc5ff21010f3e3af84b9096e0f3c528476987760ef433781c908c90f3e3b483cf078a1ddc3af87c5097612dc22a8a4a8f8b1da41e783c50ed51ea625d84b714951dde1dd83bd0cd63fea3b5c48f092219ac8014769897a12dc3af8a388ecb05d47b647618d26136a3adc68d0eb51d7e23b8aad079e0f148b284770f891d6e92f92868c5b18b431885068e6b430c7c143cf897612f41e78385146a11dc25e84b7079e0e1451c46038d1648622bec0b107810f3e55684b9096e11dc52843b9897212dc52841b3802648e20d5c5330c06141a001c735000606cc2d78b7b097a12dc0d583b9081610cc5ed92fd164e1da21dcc003035606cc000876a835706cc2d78b7b000212f425b83b915be0f3c3b087870356102c2178e9f00922b921dcc00116f60ee4205842f06c22a1a1dccb7b0a1a06cc2d7863d03561e1c3c487a90f8215f2001cb7b03660ee45d58b7b03660ee48b58ba50eb61cd42d784bd096e000c1e784f70eca431437c8a99179e2c6a3adcb7b03660ee42d784bd096e1d6c3af8b9c8eb706cc2d78001097a12dc3bb8361079e1d6c34f90c7153a2b7c58f47778e6a06cc2d78b7b097a12dc2058433165e1d6c1e7475fa18e1d043af83ce8e6b2dec0d983b90b5e000425e84b716d60f3c3b0877915da102c21087350ed70d845558adf16591cd6576865b88422eaa1e8c049086e3a7a1dcc50d0cb61d743998a8a83671dac1e2839f03661dac5bd850d07a21ddc1a987310d3e431c5ad8b7b1582143439a80c3152214341a987310ece4bf45b38a8307711dde3b58b568773016c25c84b5097612dc22a90c5224613dc1c283b914ea102407d801525f10f465ab850d097a12dc215843115b62c1c01e83570e621ccc34f875d218e1ddc1e88bb7008a016c75e478588562f8a3b9c0451f8d06ce5b5876b16f614340d98b568ed700045bd84b9096e1dcc5bc839b0ed62b645f18bc701361d3c3a586a50f0e1d7456a8aa906c2102c25792fd03062f6421b8b028ed700045bd876b08162acc3ad873d15fe026c56d842f0f092bfe2058bc9085e428c57b4ab380021dac205836116f61ddc217878515aa2a1a3c2d0a315651dde56d8ad515551dae0008b7b078a1e141b0877725fa1da43b5875d0e9a2b0456a809b15411dde560836109762bfc04d8bc315422b543ad869f21621ddc5d84aff86c21d3c3a587870eba2b545558361097212dc2578183150f428c5434ad5897a12dc5954785897212dc21c84330f0a1dac97e8ad517b62f0c57f809b1693060c3a78a618f0e12ba3c2c4bd097212ec25b874d0f0a2b341be808f01122aec8189147077e16ec531847314c11e163c2874d097212dc04d8bc925de2bda3bbc455147d1dce5bc8b7b097212dc1cd8b4908162bb43b987770e7a1d9c3c292fd1582026c5e48bc3095e10dc0c18af6969300045bd84bd096e2d242108adb1792026c3a5875d07a2030c1b08aaa9693000425e84b715da1dcc3bb873d0ebe0f44560809b01860d845504b318d261352597c69f0ece431c97e8bb29657030c1e84b278eba0f3a3bac03d01361d241ab476f8eea1ef21c1c76f0f81023e25e84b9011e15941c14adf8b5e12f425b83cf0eca1be45e7400180022c9c56f46118bfe1842593c5210a462cac1e285cd0b5e2c9a595c52316f12c9e25e84b9096e28ec52b916714a52c2e00e811a95db12ec25b847095bf00042908b2f15ba148c1398bea800300045ab4003897a12dc2d7916b079e2e943ad87610d3e1e1c86381ab173a10bc2108af11e522ea2000cb7b0006000232dc4bd096e4bb2001c509097a12e454587310d3e1cf4863865b06f20df41bd80030112023c2738b5b0a122cc40d98b6716d613b422a8aad0b7609847b18b48955b12e425d8a48951743fc1a9842b1659196e5ad850903662d745b58a8b155a4b4c32d8b26955b010c5988b66951712e425d84550f8a0e1452447c5897a12ec51a465ba5fa1a9432bc73706a506ce25d84b7084a0d4c079d12b08e1026e25e84b925e100065bd800116e2147c04d85090f8a2ab454580431ddd026e39b878701362ab4555842b0355026e398869f09de142425e84bb006e2cc404d8425085610c45f18bdb160e3ca49748bb681371cdc3c38b7903562db2000cb7b0136142425e84bb0002013402d80f306a61cc439b869f0f0e0d9c0d58bb681e7000402d804d013612f425d842b01e61cc434f836725ea2c7a079d0ff16590006000902101e62c520d5c4b9096e4bda079c09b259e15ec6be8aec8137000403485090cb612f425c81ab0366195c595804316624b9c87f92cf0e621cec39e86d30d3e2d2c28f8bdd170203cc58585b30f6e1b1c06287cd0136099c137877f06fa2d345cd8b83222e2f32079c4f309e212f425c804501e600b4044837d179a025456f826716992e0625e84bb009a016c1b38bba96972cac87f87310d3e1cec369873d00d212f425d8b4b16122e04026805b06ce2ee25c0c04500fa08ac5674b4b8cb6)))) (q (q (ReplayFast.packedGroup 6 0xbac179902e87d34904167877d0fce0d441a69059049e4904442829321d2082461d811d0c02418c0ef831f06a20d3c3b2840d07d2472432992290f1a3b8c79f88430fb6205418782a48ca718048318c3b023a0d441a78765069a416445988b9118a1f94413830f1fe50fa641f8601242a0a4c8748209187604748318351069e1d9479f87091dc61dc439183e919de4a721f4c40d0ca61a0422888bf07d222c23f9c20904fd1f9e013834d069e30ec14981c1039243a443e87f307851f9618f815b220d093e12792410fc70b2c427478183d23bea127d2410596077c167824f0efb0a4c87482131065093e3f386010efa418c127477d8146009c27f834d069e0294053884118760a4c3be424f8fce18040518805049e1a447b68781015209ec41a47818d2220b413dc55b0c25093e3f380a3004e13fc1a6834f0fc609ec3f288011ef230ec149824f0efb07041e1866b1f1909ee3f388af229220fc127c6810c0206bc1a8834f0eca02a445288a1104230ec1499215038243a444d8209093e0fa4797877d0f021c2c396827b1d16093c17982ea900b009c4248805015230ec14988ad03823afc87447e38fce009c3f18853108e30ec14980a9038243a44548ebf9e3a1fce3358ebf05e11f8e30080a3081a0d341a787e50fc63cd405482f30fe63bbc91d48538fce0d441a7876510a6210c24d8293081a3cd4677c2f30549214e054859306a20d3c3b2840d18760a4c0e090e9041222bc450849b19de3cd43c682f31dc60bac127827a8fcf20e405280a90fce22bc429528f8c020b1292ac67f099949064368309161148e6315868d0626192a406c325101945e61e291589e433c8443e51578cd2192a8a4d157229221028b2c1df250145661a5834f073d3de62c885930fe63de43f251578b2216544235101879a16da85ac0d317053fee18b864a9e93455c9334f3b8fde0f241e6887d1e42225278ec34d069e45e2768c321064a20ea6d3cda71a7e09a46f14adf83ca2b7a692cda71a7e099c6534d1783ca3c72689c67f258e3b4491448b5a3d64a6a0cec30f033922ce25d84b9116522be1a6834f2169227e17f8f3a90430d341a8885320b2227a406c595220110362338f4908190fe62c883f8881b119c8ac9165116a41f42338ffb22ca208427f84f909e2140c406802b069600641a888af0236040c6928d17081a344a8b2c4671ff64592907c55b049147ae1a6834f078a0f1c927887ca3931a1c34088c4a2f302c41e1516b8d0a16e224bc49711714596404846b11053f767ee929ca2b322142368808a293164c454418d83b2056c0c6512984723ea2819d03305b53f7e04f8fdea22f36c41338cb4a1f3071c33c5023a046106485350e98c020b0276fc67f1dbd43566a68c59069643541158e0106a238bc71e84191f5143564198ddd0466363c68a87fb059e202285bc6690cbe1852107c52f041d1ba687c86e88fc712a424d87e29ebf15e47af4f2187b20d341a78f20a16b0f6c92743dd87ba493a834c47b221e1192815c0d31ee51fee3fd9015a0c221b2801c34f06a2217c3b288888dcb1b948ac4899836e0cf23fdc8990fdd1f8e3f18f030ff522664368f15113221b27fdc34b06a210ea44cc81d1ff63de419f889910fa223404f902a9ff70c5c94f8589069e0d2c1cf8f791dfe0f927adc5911eb53d262ff8f489fe70a4c1524fd38bfe11dc7a44fa1869e0d448884f798b4e0d341a780bb07853db61a6834f0b360f0a79cc2511d793c862cd83ba9e0705ac80a4eef8cd60f0a75ecfdb1f3e3f42327c0bb0c9d395e30082c303723b622e5c4eb09ee15442e54d5ba3920aaa687d01322f20a2a686c6790916101a61dc293150d101e2f084068c170b1429e860b2185307e1e389b697d70f6c8d94be58952076c7904be38d12184a5eec53d0bfe430a5edc59b24a92f662b385690cf12f3678685070ada3a92213c4271f512f2e0958bb887eb17fc1fa4393816a0e4a28ace570a2a356c2858d58977707c406c4bb98bfe11825cdc56d17352ede020835697671a2c2e84ba98cc219bc2e84b9ba28e0974048828a87270e4c3804b99a0d22b3a5c1c0af05152e06781810484eb09d46a9826f19752dc630591ea96db155c95f4b6b844e3a8c02e8ea496cf43a437b42f785ee3de20c7c15905fe063a0c8c4a303212d7612d80b521a92d6e2159192969b130c7e94b4b815e2cbe0f490b486770c2419d4b2d8bc60a82595c3df0b9d0fe61e5923c8353176c07390b682df05bc1fc8490819b011497540c7818e06a40664b278d02056c2518fde963f029c9474b098d2a0cea583c69906752c0e12d809124812bfe116822f18952bb661d8d8295cb164c34192b1079a44a256fc68325620f347ea4ad583ae3e82559cc1f1a19177e4b2905881d703ac2ef4aad8aaa15642834aab9fe60282554c39f255a0e9a54ec96505492a2e2878d0e950f180416145cb8b32172a541c6910b9d23460ef81e311a11f1626184c509ad1ea628d9149241d1dae073841d0cb7176c1f744d78a6a0dc21fec1730ed50f3e0f884d687730e1480243918c5a141c1c88494800714d48614001878a0f3c1fe84d500020f141e783b907fa2a1c33087c515062dec25e865b146500061e283cf07720ff454386610f8a2a0c001800116f612f474f80110092135c0dc84631e3e1ea451947c58f8a) (q (ReplayFast.packedGroup 6 0x640664aad80322ab21c8c019072118b600c862c835700640d543fd80320ff257dc0191ded2bb600c8f7695a3006495f4a9780324b7a10dc01904352a2e00c91ca94fb00647e74a77803245a2502c019203d234600c9180918b00648bd48bf803241fa45cc01920c922d600c90409167006478648b180323a42457c0191fd11f4e00c87d28b3300642cc47d780321f5a1adc01906b51c4600c8710915b006477348a980323b72452c0191d29228600c8e9691370064744402d803200b2283c0190a0d22666da82311afd225623a8614911b21ec92b888a911319ac2e84885838a43e2441c205057f080415f487d83b63b7a436c59322d5219601e835490bf18a432347158d261c521fac47507e92166343926690af2a5c58948538a322d6a427c51125e5212e0f388d08727167c1c9400180022bea424c00116c5211e0008ba2908b00045eb484380022b42420c001177d20fe0008bd0907b00045ea483b803209dc36a8d22907300e48d443fb8a0a0fea41ac59123b920ce11e8a04905b080c3294827868234b469f82331845194e3298dae904316246db481d9a7235fc1178081187d20560b18ffe901f02c4380470b993e0994641465d8402364a043c68d0a0a00a426a84db08ee11e40db88871e4a021a158c70d0e1606d4158865c8fe7216c0ac88188f3b12dc36a8325040a0804343902f0e561c8c0da87f30f391c162c986831dfa1c14880480984a22172403c8750fd60f244374805900e12a440248079046126c4124805894622da400c61d0c3e18848e147c78e463b8c3958325014a078c3e382b303691fee340929d1f8a1f82093c12710ea078440347f38bee48d23f7c1d91f711f9e00f8201002e43da19ec1b906791f8e40b809f0fd11f7610282a48fb7081410090e88f33112c3fb477d8d024b1a3b2c0a725691c5623c84d48e130c1c59343f983c60fe236ec2cf256d1b5641e82478402080c8fd8e93003e080400b807f048e1a9e279820109f6090c2ae4247a0de091c41846539962099c6a44635878a0e8a1a5c205054d05d60ba834a85db0814101831105d9140e0f6819a85b7075416d84a90e3e40043ca814324a913fe33486610612226417744f98a6e090479644f188aa3fd20b0c1e7078e16440b044a188ea4aba24bca5912f6128c528440d8a3a2a2a1a8c0190c5e18cc96f434f894212ac2538a7c86970814101863505e10bae0ec81d70fd509ee09f814318b105863428f64804f077c36e880e803300641a580271ba60d446ed822b1bca31940b08d3e849f1ca419840218d0e3d2200cc0210032020c013834b06a2376c6e98c4b1bca00dc2ed9212815309042ae406f8c022f8a015c3c307c9009e404802b004e20cc1679014804f00ac013806f1f2e2252037c02b20c221b40ef82cb004e0bac7e9834f049e217c427888510fa01bc092859105a220fc05490cd0e1a09fc1048242804f1034015824f04f6009c24b81e123d6418443682cb0ca6212a013c02b20c221b41678833069e0934015827b049e418443681df111a150c20691eb23721e4c3d98685004e13fc1308ff714ee16e417a8593107509ee015906109e221b416788330c022254348827a89e313c43f1886c89e341840154497805621641659014869f006401080830056418443682cb049e009c27f826109e213e42818241112a46c441f906110da0d3c1a886a710ca21640d2928f0c3a188c0e084968d4f077c206885f23d6194e17a8a768a07006401080830a06194c44a4503804e13fc130906110da140c5f1866f1ee5194e01384ff04c24184436884f1fee22d44328845252a2312281cfa117c61804425883910b240d442b44f980560f8c8ac44f1a23a00aa1f4c5930fe50f766a490d91bf90d3604f8251193d0d0657f8aec8057008427884f9003201fc01583411a2a20cc16782cd10da0d342ae906e869b1a4476b81b9251e213a1a0c02b0ff60b3c419402b8042006403f802b0ff60b2c42782d18426090a015c40d0042006403f824f069a0d4476883dd20b200ac42f87ef107e221403781dd014a12ec09286ab0daa1afc0a582d1111a3cec06542d181fe103486a834b06a211e4608888282c3176c81141458e5e3e7c3e3413b8e2a1bca015c83f0056082409d8145069a0d441ee9059049e3b4442f87ef110a029425d8161112a01bc0da870d1e7e3c820b0c0a50b2609fc38681b500df058c0ac88891e062072015c13b028a0f741a6835120b20ab4013824f09fe098c768840d0042006403f90d50fde01ac037885f107e221425d824b0a86156c015889515ca223423c888304a20d2c1a683511b7a36ec20c8dbe805702943ee822b081a0d042a1855b112a164c572888d08f200ac107852f0dfe1bf43a2871706d20b441e5916b0f6e06d40ae81610d4d00ae441802b069600641a8827f19da1c3408d81b51e06058c44443dd8fde20fc12787e310da213c01084f9045200ac28182a1004e13fc131885f1e2a2074128809f19420abc64b424fa4820b2c127884e85d70d341a783dc849f0fa492082cf049e20cc175911d0fdd0bae16b90030c02418c14990e9042630ec0e0811d06a20d3c3b2834d20b222cc0ef8653118a0bac3f2882685d7009c27f830f04be0baa329c60120c64724206865322f2499a329c29321d2084c61d81c10f321cb401384ff04be) (ReplayFast.packedGroup 6 0x69410582dd1ece0ec411b815f041607940ae8683098e12dc2d586d504062b7c7ea84cf0902120c13f83e5187909fe23383630daa164c1928205040243942db87550f6e17dc22590cd023a0acc163846310a908de105815d034a0b747b3815f0daa02943418593046e1c343db8efd04fe42642dc852b0a86142c16c42dd8fba1b54455886f06320c3440f8ad510c108de0f286d5014a1f7436380c9046e22ac4378319013e207a11bc1e5014a1b1c06480cb0d061e5426792b1096e0c947b383b1011a08dc2268469036a05fc25887830e7a3f848608704846f02942c982370f5a3b8c77e827f21821db476142378b2642642dc8fe10eda42c2105c1a50fba200c10583170fd5082e0d288030fe2057c36a815d0fba0bcc817872b0e461d5c77183af1fa20de410587e1046e09443f441a582ba18e40d242d98cba4304158c7510e95057e0af815d034b16ac2798501040616346db415f82be1f740d28319103506960d2815f103618e436a815d0b261f74179820305b23d7c95041a582be05743ee86d50fc21fc4158880306320c4c16c87e904a20694869861d0c460de47c287f885630ac43ee86d506163042158c6d50b261f7417987eb0af648f40ef87de82bf05740af82b10fe21ff43f481590daa164c3ee82f31eb209444018fd10d1a1c1c771871b0f5a0b74328861d0b6e15e432342b182ba057c0eb86d5014a027c06486bf1dc63bf440486d482bf05740af82370daa02943ee82f3013e4254176830910f108de3ee82f30daa080c401830d0fd63d7c7c8415f82ea05740af86d502ba164c052900882bf19f43ee82f30daa1fe430f84a30af61ebc3e7415d846e05740af88910ffe0dac296881b03ca1f7417986d50562027c7e186c50f261ca47e0902f10f2216c31591c28a5b1b5405287dd05e6218c412887517aa19ec34088c30c5648621b5c23702ba057c3ff87dd0daa0dac4318825013e05d418681d71f8622dc46186c102b62014268c6e125910dae0af823702ba1f74179820303ca0dac40b8175061a208c4158f5f20ad0dae0f287dd0daa0ac404f8fc30d8a1e4c7e0836b062e21a21b5c7dd02ea0c3445e42b183ca1f7417986d5013e1b947e1423782ba057c3ff87dd0fc21ff43f481750ff2127418487dd05e63da43f5415d82be22443ff86d5056208dc0fb815d104a094438e8fbe82bb1b5412886d51fa2057438642b182be1ffc3ee82f30daa1f843f887fd03b6056412890d31fa20de438687070f2a1d5c866871b1f3a3ed4328861d0c46133c26887f9094e113424787f507e21fda11bc15f0ffe1b5411b88a3104a09440eb809f1fa23e7c7e142378daa02940af87dd05e608dc158881f10de1a1c5ea42b18fba0bcc36a82511d7a3f4404f8ee31ee2206211bc7dd0daa0c5c0fb8829105507de36a8203069a207a0afc7dd062a057a0aec6d50b2a188433f81e5096e029419287950d8e1d5c8ad92291fb63b241d78f9d006201440ae81f708961e84387823683ef3b0c1b5852d217505761a3808d0fba0bcc36a81f70e8e1d04007874d02ba430438e8fb482bf22443ff87dd05e61b540af87f10ffa1fac25e85950d0e49cc8178f690e561c8c3ab83af1f3a0de41058803094a126c3fa87f902d605d424887e907e21e6484b420b8fba1b5418992850fd240d43fc415f8fba1b5410582d902be230c451831310c609448698fd106f21c1c942871b207622da0afc20302be2084455415f8daa1f7417986871f2a40bc39586c70e5e00c43918ee30eae3da49398595075e3e747e88f3f011a057c2408237856208da0afc051068e1f74179902f0e5a1a1c0f284b70daa029419281f70f42112c76187470e82003c3a690c102be1e743e3884c85b31f7417986d510de21e4189885b04a2434c7e883790e0e4a1438d8f8f10e5082e105888b10d61f7417986d5040a0804939902f1ed21cac391849b0d8e1d5c771872f046e21445b8880b08da227211bc0690daa080410183af1f3a3f4479f90c10ea61ab410782371db6170c6db420b8fba0bcc36a820b10ea228c340929d0e561c8c3638ee30e5e4b0403488370402483a105c6d50fba0bcc33f820b24e640bc7b48f950e561c8c24d86c70eae3b8c397803110f60ac61d78f9d1fa23cfc96090c10ea61d2c35a873f21ba11b4761420b83ca1f7417986d510de082c42d817510e641dc82b878d0f263b8c3628fd104da3f6a105c6d50b2a200433f81e5096e029419282050402080c433882f04164b046bf8d8105b20ac2433c67f03ca08142ad8867099e12944388117054d219e10087930d8a47a47644829813e3ce23ffcc97193e229c46387ff1052075c36a87dd05e621dc45d817510ce18840ac809f1f6a47bc7e148778ffe20a436a80a50fba0bcc0ad861f0946328443b868117a932863ee82f30daa0c24433809f1f6a3b5438f48a7993e1ffc64b882903ae229c3ee86d5013e3f0c35f8ee31fa209441888866993f0f7c4164c97a2422242608cf590fd12f5e28f858c97ab027c7c94bd18d1e3fea5e6c8af03352efe0f48afb033515de04a857704bd2e8e05c802c96db0c047b44b6387e2485c8134b5ba3820efc96d454f81ce0fba033c4fb0a6e14d4033802c8a9b11cc26c81b9204d02a629b80a889bf153c26f854c803300645e645cb8032172a593c019202d2bfe00c8b6c819b))) (q (q (ReplayFast.packedGroup 6 0x12d4134833d06d6072c240828e86d700fc2ca830b01d610cc2058b9117c22d045ef851b045a18f410386f50f5617d219ec269061616540758433087206fc0e384c50af20e6c1ce828f03362b5c5e2836b17a509a6185859501d610cc21c8b01067a09a225ac0590482020a240c6650cda15e4323848104e62b8a240c4cf12990ec6332866d0af2191c260847f14a904f6332866d051e15e4323813c851f03ac147839b16be0ebc075839d16c90ebe23f80eb037e0e740e784bf0982131406c8a36867b03ac1ce839b0b2a0c2c21c87c50982131457a8afd22a22be2147c1cb0b2a0c2c075843917da2c34599894d03062b820e5c639027b0c2c07581c70b2a10e40df83b0820f1cf43b3911881d71654083828f061604f45d78435174e176c2058b1d0a3617c43dd80dd01d60a8c5cb826f159503ae5c481cb0ce20b0c5bf84f9167a03aa147c5950616041c09e8baf086a2e9c2ed8b8908162a6c58e8191806a146c11c817da14e081a09ec13d166a0cf428c830b081617c428c830b081633c209ec30b081614747d38b53045608e45498107008a449c1d7413780b23c8a083c5b9061611044a88b59020e17cc24085f30082072c3388951058613e4185840b026e2e145a182af027a0d6428e8b34827b039426184c10e621bec06e820f051e08ac2ea8e85081104de0e5867112a20b0c27c85950616102c26184c10a323ae439b87ab026e037c20485d50be104de185840b1d721cdc3d5873b0da6146402084670cea073c25f84b5098213147a08109026e04f40c1817d030a17c42fa828b0bb2175c31d863d10fa06444f1880d14c517ce4a8830b08162c3c577851921c2475c573410796b20c2c22089510be6041c5878aef0bba3d8a083c951020e12065ca8b7d0a321202083c9510616102c25f84c30982041c06f80e508122a545c285d5027e146475c8b810e6e05e43d591c51221041e083830b08162a545c2813f1e81041e185840b020e177430e41078616102c558813f020d187628c8fa31d7117ce2f98041006e2a222f9caf300662a6a083c6cf020d16e63e28b210f8a2e7c185840b0a3a3e9c3e28b8b0616072c2618671098208ac1168239167e2a7c27c805905863c8c89943af962e2ce411683ae8b2b199433886148a5b19b433292188a172ac431e8aae8763066c1d844ff8a6e157226eca590662250a267c17907611206185840b06a61cdc3d5873b0da617743bf85f302f218e41d8444d8306242a225c4471d850ec625f84c1092e454c24e849b12fd0ebe185840b18ca2c5c7d38b5886d7060c1d58972869b3f84005865a84d319943368647061612fc2618269161a449421c8bdf17ce111c1d7834c84d30c2c332866d0c8e13041b5843908662c3c31e826886d719943368647097e130c1b58b0f17d244941a68be1088e0ebe1d7849b14950ebe26184c114910dae260863d069a2c14892826984d229521a6c4bf09860d3453c833112950d3625f8a5908da250a19ec5db0bba2ca44a88b1885b30b644bf433188da293a105c20b14b90c9639e90c08633029c2c8857b1de90c5628c8f428617199433889530c290bb618f80a70efa078c88242eb893e2962134c26905d644d45a78b3304da2c42175ca7f04e60baa134cae115722b5c134847f15790bae591847f16510b760f3923c85b3494c4b342c782d63ecc1af8fe6856713fc91d82c30cbe0cf213fc5810b0e141a11bc4c101a61a2431486470cf208be2c1858b15a1082e1e483cb14e105d61228084810f04fc0d4407d9e1242a200bc237041605d4117822b010e007c27985010406005c13f82671b6e16341ec882d018601f213fc20b0402080c6418c99045a3492127c59324e105d611b822f10061f7417986d5040609443f48175061e0c243fc87e10fd6187c2518f5f0fdd08de105822b003e08041018017103908be117820b04561f7436a801f0402080c00b82ed063609fc40b422f84161f74179820102f20c5c17682eb046e05643f987e90fc608bc8168c990d8a08b41274237841608ac36a801f0402080c00b82ed046e1fa413fc251103908de3ee831705da08dc36386d504060d34117407d80fa308a117c6d5014a05e410582010fc640b43e6822f193108de10587dd05e61b54100872b04fe0294816809f046e326442d822d066109fe395871f0fba0bcc36a87eb0fd23d847da425384a20294386872b04a6195496142378daa09443ee82f30e1a1c7c12986591f69082e3f3883083ef027c81441a58bfe1852064c1e50191057e34185b882bb1a4c38083bb0376137423b8376810f021c0af8890810f07dc3ee820b05da0c6c43d885d10d61fb40ae83c9078a078c3ee82f30daa069412886511fa21c1c38d8fb5207605640438824841707dc3f6815d078a1f74105830f046e22ac43c88690792078c0d288c30cf63e1a11bc87b02ba0f147dd815d0fda0f24403886303c61a040d2420b9036225c3f681f70fba0bcc1058175046e1cac3fd81f710d508de0eb87dd05e61b9c11b8873013e128c7b54237813e1c24443420b863a1f720fbc7ed02be05743ee83150612082c0fb886084170f2444587a5112106963ee82f30daa09447728e8a82bf05743f683cb10f505763ee82f30daa05742c9815f0416029411b81a52542425481787231dc609b477e423783ca1a0c36441a582ba) (ReplayFast.packedGroup 6 0x146c22385db099217c43b78470841f10dc21c840b041e37746ea8ddf0e5e376a107c439079e10dc05e822b08161bbc19c820f0dfe1bf43a287630f560d14225910b1c62352c70c84c90a360e6c1ea85f50af638ca19ccd451c1a385428d85db0be21f0c37c8207007632b2107c22b0816083c15783391a7a3724223844b1b9e146c2ed874286730a8c19c855b21220b2c91746ef9a9a38f4717851b0bb617c43e186f9040e00ec65a43459c7a38542258e34841b08ac3de8ce919f644746828521041a10cc68184c9111628e41538555075617e407e8cfd071e00b2106ccd91a16146c1a2852f00a607ec575822b0816148421e8d010bb615542ad860f0be21eec15386fb0dde0814106855f04ee141c2d485e28e871d1c3a186f90d4a1eba397c4c9088e112c3a1877908e11c7600f82412366427c1ce83970e3a1c7e66c8c7704e6342238ec40b087210dc38e8555216e123c097871f0e5e38cc7098e1f229e3902397c72f1d051c7e6a28d2d0a5e1c7a397c273195e32b464c8cb70a5e1cba097c5ff025d1e6e3d6909f2366007c115879b0f7a156c1f247bd881635247058cff087210dc7128e2d1c46146c22385db0be21eec3e187670df21ebe1a48005040d1eb63cd801f0482427c20591b30f5a3d2c2198cff19d233ec66c8d051a160e741cb852f1a121cbc67e47ad808e01fc02b909f002e090434984d5073a13541cb852109420036226855f09fa13640db801d081642dc24a8409001a1eb43d7852f1a5a09cc64c47af9a8a09cc65647ad9b2a14bc709400d8e3e1eb47198e471c3e390465d85db0a3600323d6c1f904e63a0c6578cb3069a32da3d0ca15079628723cdc3c5003e427c3a0c7150ab623aa00fc01f01091c767078d8f0a5e1c7200fd053003e427c3a084bf00ae015402c801d01b206f40f7879b1e96183c15382ab251e1e840df8a970bc60a6c3d2c0d306391e86290855d24ca1874171865c8f3714843a090530036015402c87990f3a007c3cd855d0a6636dc84192928f3714843cd41bf8b2e06fa3ced03104be490c27a8a830ab91e6e34886150cde06fc56847999d52499414545a1937626fc236891484b7168412d8652872b15cc1ca448d891a22123c1cda3099d1dfe46f83c9136d1db693788e48eaf23d451e83c914b11d063a080848e9b18b424a46cb8c5205da1a8c32906a21302083c0e7030600e408386cb02111c7671d8e2f1c36363c71b871d1c791d06829804707c64994290855d073a007c02c801d164e13d400d825f1b6d1cbe0fc834d04e632ca38fcd551a8e354c6968d4f1a961c760fd834c89d316ec775434d8a2615841a3847f0bb61e6c274874d0d4a0d321c6c3fd071a025a38dc38d09211c36254849b12f102062908711008e1c341cb83db078602e404047118b3648b22a3c4e50a8d1c3e17a92728e1b15f494847079382237c4df857d183d06ae0d591f885670a4c18482b28e0b3ccc2b683a08dcb147c94546cf80c201740e846c98a1a3a72360c4311f510c36315830d0c951ad62cd83d90e020efc8fb44f98a6e13e42e088b10a0e181426046ad8126074233cc6010c2519d628d803f21423c1c3e186f923290d6e28f835b206d03ae0758bcc8ce303ac5ec466d81d63432203c0eb080d19960758b028cbb03ac596440381d6100a2f0c0eb0bc119560758e7a8ca303ac971462381d645ca30ec0eb230d178e07585e28c2303ac81c45f381d6412207dc0eb01f5174e07588ae8b7303ac780459581d61f22296c0eb1e55142e07587d4899f03ac38844c581d63ada261c0eb0ba503b607580ec898303ac33c41d181d6074225fc1e9140912d649984691261120624084b5139211b44e344b588de2732240c917123211a448d444d95a218520e5c50d039617c21d8c69308ee18421d7c2df0526452a0bdc0e302f60422075c0eb16dd0dae271837e867b139c1bf430b80b209047c5428f89ee13bc2ae426da25e09a6234846f1279073e50c846d125d013e01a804e83971d443de41c78bba0abc8aa8ea7233106fe2c085ce827b008c13040eb96e60c2c0e784bf037e071c26084c50b2a03ac21c813d04d2072c1cd839d0336035419e826d051e244429688eb17822b4c23f844c84db0cf40e38595061603ac21c81bf0396066c1ce839b04d204f43e28a9f15462a141368aa4867b165418580eb0872072c1ce839b04d22be41d78afc851f071c2ca830b01d610e40df81cb03360e741cd82690f8a04fc5c58b8d158a2e3c136c1831305072e09e8595061603ac21c81cb04da0a3c557426d84d2165418580eb0872072c19e83b109020dac57c913515d209b455a4481827a2a8c89a8a8d04da2a121b5c13f171a44d45a3826d15890cf60e5813d0b2a0c2c07584390a160a3c31e8b95027e2c3a147cb0d027e2e4a0e5c595061603ac332866d0c8e06fc21c84bf038e13040e542698b2a0c2c0758439027a10cc336866516022e44553813f04d20a3c3238942851f165418580eb087210cc5808b91027a2a9c09f81bf039e071c1ce819b15ae03545e9818301862322134c595061603ac21c843316022e4409e8aa7027e06fc25f81c7098218e40e5c19b122104f62ca830b01d610cc0e5813d1651072e185859501d60d7c25a843308721f14205826917162ef457a8bb5167e00fc0e5822d0f5109a618580eb06be)) (q (ReplayFast.packedGroup 6 0x37d441680871bd20e3c6f3839b1f2e37cc24a8496871f14a46a08ca900760e3c11d889c810f03ac135852b0ada17cc1f1888b0b5602f45ed880d1bea37b46a080871bce0e6c5ad8df31b3e2532043d0ff010e1ccc6c2875d07a64b6a2f9cb4b23ee2cba0ccc7dd085a0bf40f481990be6044c3ef4497892e1c344bf849d14a925364e189bf0952255a4a5c7dd033e06840228afa87fb0ff42484107882e041a452c1c1012e22924a2c03d1556219249ec9c3060626aa485cbdd0c2520c6254897481d703ac485888b127a08048378830927b14ac07585810d22161c3f14931936a0b344f6491983d23b8406d8f8301aa21a63118868921b3e0c74c490b81d61a4429585870b02222c93187e291f725144a3849b129123de3488ba90c25238e48d89b105962682467c9af0596267a076c0ed02352326023927482e3025c57d81710639231e65e8d5504ce36e2075c52b0b8603ac06b487395a20d42116cd491b1608b46ec40eb8a561704827852b0b02170c0e6918d0b7a170428f888b209a3a149318ad110e607a4075479d9956350c1338daa8b9b1624295c3e30f3a1732039c03500e50bc624c899484630c7414982f0810f010c2958231071d00ce019808691873c7c1b8801108ea3a7a453c57504b90b6645382d8917b0cac28386090bc604b245dcbf9184e09cc631479d87c6222c06b8db70aae186c826879c916f26ac93989be916326ac4df870f134d22be348908d0c2522ae55f8b7704e62c4a453c301060e0bec50442fd914e287c17e89fe8c931a2c32448a786060bd4508470b9a822b3c6f3426b9b521c2c137826b1a71228e3a38cd88bcf179c1524887a172221a44ecdd1194e09bc69f489784ea350465482731bed222e1f1928d0ab64782444cd3f159e374a443cb45207a2afa28bc5171d8d100e8da83e508ee0e642699287080522162f18a9690fb1824161487b812646da43cc2a31cad21de196828b050e130c05992d6875f0a9c1d7831c8cab195412148758126098242dc51f10b521ce2a88351099e0c7232ac5370ca921c6149831c90df0a041214869815622d2433c99b0952126c4c946338c5e18cc5564863822200b2430c62f05e11fd63fa866490bb0f841e7485b8ce2163242ac53f0c26180411442e78aea0b9a428c58b0b0618220b6c16d03a203d417845018a0213cc2c647fb80361fea426cebb1fe90b9e173825c906f1784792482f87121c02416c65f111120ae367822090530cb41438ea500ba206a412c05d044d0b961728808904726ac19989be90431a24328481f80923a8240ec2cb1349206e2968226841b1474106481991ce233c16588e28c0f2d343038506896b12d449d8a2508da28a225ac4b508de11ac516481783c2232a406c6972595202e2f0844090133c641d2480791ee0f1c47d47cf8f9e30740a18c72900b03ec79246098c12181428348038c5a20061fe84948ae715cc260407d8bba105403e47ff97360a1a3fec56d0a0d1fee01181328ff314a40e547f78126451a3fac2e503a1073e0e78a1a8fe7190c32284c08fe3179c31b47ef81a648323f6c89b117e025a3f5c97105f6281a3f4ca43249625d23f3c6910fc72b4430947e1813e259a3efc10d117d1f5645891468f9f051c09f8d288577082459b85e3057619c428347cd827e24423e4c6890c911f1e23a8ff48f8b19a432f8612885b1f1421689668f8b0c0c180897e8f7b1ef41818301131d1ef6515830712d51ebe4be830114391eb602d92db1a1d1e6e02282aa8f33147c2b6879889f3147c2b685c3048213e482682608f3316343a0c32d050214dc2a4cad1099d112e294838e885b0c1c50f438f8a1e152214cc3d906e108362168fa6837b01548f2400d8896003483080790aaa06f410680ff008e0a9c1558205177e1d0418e82df05320a6c54588bf005a2ab41c780968e83148434483459152191a006d09f08960d1400643958c5a0e521a2c3c50e8100361a2804700fe06f484f91b300ae128400b844b0ab61484249839707ca46d4349800c8edf473c15347479a8e353c6a581071905154e7208e1f1976041c7194493921a38aa21ec8a108c90d2e1fe849284b73524658826f1bd906f60de85830696005c1ce844b068a427c29080470e8215545688aad1152420c19b8433235a01fc2f580550ca60b7c12d41bd86960e74225909f0a4206f42c6856d0e82194a0dec20d01fe112c1a5843d002e154c2de85c1054e0aac14d85e3063a07140de819a887b0e6c84f8521008e156c193920d206e163427e86951db2130c30a81b700fe10f42ff8495003a10221a5d061073a112c03c820d01fe427c02381cd0a4215543a3858306962b443b1c0d3099d07360de81cd01b11d1e29087470a02156c2c64747a31a0e6c25f82a705560c7416f8299117e025c01645538aa609fa225c44b010a4184829834500ae1d1694789228e8718b4247472f80ae487403f44e989d242f238ec6610cde173a37fc29715591bf607a81328ddf17e4153444ba0ba112c1159053068a01543cc801b20623492225c44b07364172225c44b20ba0e746ec444b9bca0d1410691b31baa375c6c18e490de234fc1eac51b23290d1602c824120a50ce638a88ea841f15b48f8420d803e09048d9909f008e1e6c03c871d04561ef4205820d087210dc1078d8f1a5a36346c48d971b22) (ReplayFast.packedGroup 6 0x9cc5fa4997a0aa21f421287b91d96177469e82391891218e28f899702c6215c43149978fba0b2624082c917ad182e4cb85f48bfb182c2fe92cc932f138482e49518f9219a4841491d928215ec4a14863a3fa14ca3e7c0f5054117f634a887089c3138428f90830bfa15722fad06702c517be0d9811b003a145411344e189022f5a19ac5f509c217ba0b1c617122a218c4df8163090211bc2d089b90bfe420c30a89c317ae1a542bd87cf1246045c8f68ebb051a020a0b1c9cb123a11b485b91fd21da273c2ff90830982275434a89a3136646948f68eb31d760cd44d48a1313a20a3439181631d0d240e254890290c7185c2a189bf122a07842d089c10bfe1a0c841861513861a544d5830312a1046608c8862925717f449549519d9e1ca43d987250f7e15ec4a889fd09923fc24c9cc590472353230cc5ff0c3125462bd85b4927f1484945492b8bf609fa299c4810a3e16342ae85330fe5249e53b83ba85e30d3c25282f091f728ac254896a8fd723ec23687ea91ff13f44cb48f99ca6192a24cc499094a295207cc0f911f223fc1e58a6491f30f1c1e688f892030f1c7ad47eb94d6126c534471992462d4207cc90115020f2453340f581ea03e2333c7190fd515ce33986670c2515be2b785729173297c49d4041934a010401e8c768fbf254482c472da246430c2d1880e8c17194440d4545899e1fcc3ee430b8656180433842e58cb23ee216dc6890fc50b26568908284630b3c164892a80af1cb402b4083922a26fc4ab89c305b6269a040c7df1039015e0408047224e020c02b928f0462057e491905c81033a148269263010a08c44c9815f090202040688db7112e22ac130887b0ba6356a040c08102be18342a28923010a487482689930616266c94780d30022011472581e910e1057e2a28923010a057c06780d1209a498c040823100de18044cd8011008a064c17281c1026211ec45a887085cb0cac3868db705ca0aaa1e9cf511e32193a0afc545010a08c490e892302be30ec30583d3201e4b6a2a2c23120b9145630088b882bf417482f851502be1514464c7b9195600ec6a147b98086267a2a2c92706ae1cec39986f90d423e942a285291a89057e82f84930b5e354c5cc8e068103057c46480810c2d11a623482cc82bf057c396d0610109120627a84ed0ab9057e118905b132608c424080850c2e150c82e89f91246180480e9083124618041e290810b42073c16783db127e250c4a089390b22057c3dc872d066927e62408beb0109249e6a18dfb096b08ec8ec430ba51e30ec185821f1ee644e42ae448184620e9a234c4b5090224a416782c908d2249a438c2ab10e20a9a4f6c4a7094a25fa4f4ccff085e38b24f1c05b2341273633789098cd617ac53b470589fa13d438248cf8aee36da445c4a912110b36467888b13d20b3449d49c9859e24ea4e3c52306c126ee7f5897a936b1a4c23c92488fb349e43ec8e01085638da44ccca71bca374c79b8dc28fb310942108e028a1700ec63b4231932608c428f808501521f5c826855d170617f494990310513221c3f9826a8463142c042904d01a23b64118806f0d120a244dd87d88463142c04280d11db241344c99293113226ec11887d992463492118c6010fb20b1433c8045038245f432f823104d522668268085224e3cb44da80450a570ae41534289810a14ac144450b8a16264c28f928b01020214931904d245a15740e6857d252608dc554470797c64a4a285d04d24c60214383806f0d122f8c3e285fd0a1626ec44c85230b061f8a383c085243a02f48268993252626d46c989bb1132148c46483610fae194c38a8706937740c48f08b829133021490e904d113226d602c8f2d044a19e461d8663228e3dca4cbc4ef0b1922666c989870f3a22642068c831a5a3fbc8cb498799724a246a848dd930e23741e48996935f29dc1e0428b91660a2a4d2ccab007233e24d0ccb91aa209bc6fa499f807a320a144d09d00b2426c05782889337449c3ec499587b6203a428c85101a61fca4c9c0870109263e287913d06b1260e0468dac90cf131c43345478a1a151a1a8c69106a10bb625e82ec8fdf0c045ea4033883a00ca163c3d9058d1f960ec87e48033091c00c47d7810e1fba0bdc03902f51c6e12387d68d1f076c7624081810200320b9c1730e350c36347830c87eb1a3493b427f8b0a09fa095c12b07e9161604380168aff16142bf8087002e141a0ccc209033125e60eb8fdc8fcb12e43f241a9883a06a24b8c3011fbd22e690588b892a73364679826718ed22663ce8acf1eae099c44c49519d76087c2fc42ef853e0bba43ecd431c0e09cc65542bf857e21f2442c691040a16f44424937a3fe141a498c2cb13f124964f9893f0596286a07cc0f903a1233e4678916913b1a4457f861491170b3c1648924903b24c449b47df903a247a230c8a108c11926576864884c7024c131475d852e1662386c0d1019e0742303c6070981172e34885ca8be7167429d45cd9af6308a2e0c2a706220a82296c6cf044914ae826850b0c56451a27cc10d022600b21f1c43905550f4e8e0860a871f08241118199966e14b2075ca0305f625aa043d21b0b9a0f8c04380eb1fae48748c68198810f14ac2c4852b01d609ac2b688870fba161c04385c10b7a13e44398b9a810f03ac135852b0ada17cc1f1918d0b56))))) (q (q (q (ReplayFast.packedGroup 6 0x1acc00480768b83170494743198cfa0c6211ac2350d910a2e123828a858f161416348878d024b122e5c887115513ee27d85ca850715c414147fd84061ff2409c017010e204a403c017010e22420b8c01b02e11d0610087408fdb01ec3f6449f8a6a230a19cc3c506710d3620a834c8577081415d431987960c62178c98905e2127a105c8fd0416201a137c26f1a85236e2dd8629201a451a42bc43511b520ae0e081c910551da64ce87688ce70bd44b040f98ce612ac07c467391ba19cc1e688dd10ae19ca4e5cc7d19a61074665420b879a082a4dbcd4913572b3c6fe426f9bce09bc65549a9a52623fc00c411595f6067a087c115021e00b24d3c56b17ad268e4398700926f15b47938fbc907735546fc826f197918163468da085070a0c8fb412d89ee18140964609907622cc75242e98cc20ba210dc609043524d63309268921f255448783051269059e1dd83bd0cc624da04bc167012d0dde38083bd0b460dda4cec5e901fa26424bbc1bd00fd241e4bd897708da241a4cccca919ee37ac6f981071bdd2276747864f1139265e4f48e269327041c711499190e629dc38045dd8bb617746e4498d8a22060c8fa49859c62341420e8e42925738b471384151c45202e0cb81950b711dee00a877a881b202c2068d5d0a1a3562417c50f1e211c6e43983c08d9700b4439882e8a7319843658fe4887714e486142258e36432a0bbc1770449102621d892b081126063498f868e373d4438d40b7a54a02dc05d83728e371c6c96d84eb21f924de0dd84da925749742214263833e3c6c13142819bfe382420a8e02842f080c10b82810a911f863f08a4691b71154202471b9ea24b6c38d9245050923661048b3686670ccc50b48d79a9238a411e8c54917b20ec75248b99a9e38fc11e8c5a914b287452d830512f9228652d8a59078e28f244ed1c1044214ec02e83c290fb237c4e083cd137d21ce05a8ba290c719848ab4857878e235a415c097114120a6454864a904726344b588d907f2260240ec65f24bd202e206851b0a2239623f0c49b14811f4e49d89b900e223b23bfc16b0921127e4cc849f132100ae1cc802a8edb004458546cb8cd219bc303467391ba236c1e5898485d319a433786730c0d066611181990c56082459b8223044220ac0cc801b003a1b2a09ec57505d204f432e471d8036451a38cc71914620c1c4b7471986060c044cc41f783ca07da387ca0b14861c3c50b46ad9356270c4df88df1a2626da16ac4a721bd024604886ac8107020c16a85f5a3c22032019c50d0065179e23b8fc885ab090c04185e70aa20cfc28f85bd0d2e021c00b91210b1216040af8873063a1ffc45e82d916aa0b5426145e781060f7c04186970ab617d42a885570bce248c0438017037e1c7449b466d88ae19b22fac8271111179e19f80838d22020c2f0c8af1256184a299c40b1e4a2aca1b6c36d08f50cae3f088e4864f287c4a182cb13ed0abe17485f482c715dc1d2408381064a3c195911b0d22180430a847b21d2155c0438017052e2a5c2cc856f0ca215d42f3408381060c9c2ad87188107020c2ad892302c508ce6c282331899058e04181630ab60f1429982af05e6209c41142af82c6156c0af860d010e005c2df84c306a20b520b1c083074e16f42ad8691010e005c0b1860d0ce22a5c44285e11246374c6f288990832376a041c5570aa2156c3488087002e2c1c76b8f15056a0c240b181bb0c1a3aa415785bf098218b445385c30ab6209c0418da6855f1a4476b81bb0ab6058c3068b0706120ad478a85570aa2021c00b83a7098a18b47548fbd0ab6209c6928083933a020c24b82af1b21179e0e48ca311490b562f382d48d9f11d4405901a8c6f2b3c641460b8eda286a2e0c1c9114914ce233824302bd13862e082aa87931a5c1ef84d485ab0a9487382aa859323b452183c9146509b613688b884631484851405f80be135a0bbc01d02ed057e30b815f09c2170c0b1815f0a3e0f3c00b8533059104ee16a813b040d057e0b1833f210218040af4081903a08c404045fd91be027c4ab45f58aea18da29ed2db0a7917be3bf89be8b9b491c45b45338b022272132cd4918aa08e46ec41638c2e058c2e685ef23fa17d46d88b691a9a09942998df08beb147c10182c88bdf058c82d453da2360dc48bf853d058917360b18087002e35342e6889d20b615b488b45cd9a9a37744c98c590b5638e45e786f30d42137c71c44698186237a1a0c117088509ee7d48c2284af14dc5b5416382c6185c34886150bfe16842fd91fd216e19442a890ed04f6095c234869106822c1c40d85cd061200748f3425782c6185c34886150bf6154412b827f112d095e0b186170d2218542ff85a10bf647f485b8651010e005c44e85570aa243b413d83411036088c00e805d10520064799825705420a9c3c18117063a412c0db874d092e353c11c8c5a84f7058c30b86910c2a17fc2d085fb23fa42dc87691a30d22194440d8011003a09ea2e6c81b002217bc0ca81970d9d09ee34886510aae154411187d3003241720bbc01b02ee1b3a0b1c5f510c6225c0b1860b0682268c4318857216e47f482a89a510fa31943dc842506b21cec39b86d30f560cd431c8481132e0a8c16f871f04c209ec082801b02f217f21a0c3410b99269629084fe9347218c6db499f825a3a8a4cdcc5f1846) (q (ReplayFast.packedGroup 6 0x18f42f687c10d76001c0ff8273195a32cc1a68cae83ff35146a3834d1a95001e00381f903fe028464249ad808a01fc02c8f4b10d5244e02c886a90b745546e146778cee198c33785bd10b50ef68d5908a85070eec14183bc8feb183c306885a838b07040e287f49203021c4808912932715b404882608dfb1bf415343c78b220f1c16e495b85460b02480c9b3136226b40f0890092ab0a5c09645758aea46fc267862d055e0afa4a7c5db229919263ee86489243156c04386068e3b4b3438e8256921f200c29b8826884f08e421349098a3600d411c8206920b03f42f4845508663c9247cc017008a1dec38d48b5808a319a436c02901091e6e02d84750e5a01fa364c79b00fd104e323882b0c4e189455642818502104c364486b848a015a415c7c50c8d208629e90588fef0c6c7ec8f4d2472134c3fb819e902700ec01a8bf4900708ac02b90668fd7146c85f82068f4329f402b47638a3e185a382cd5b228d1bfe02280571d5e0912365c24d02bd1ad69388a168c67377c67a8ca71ba6370c3da8de48bf71e8447245c18c6619e22d8c8210c4a189c556806e88b7015c0af44018ab64ae21caca5721be2872134c05701ad049e8198fc4805309a402b9061223a01ec2ac8029001a48443d883db0162427c03c8543231a48741ca81271ebe116a1cac00d1efe427c23a84390006423c1538205135d09a602b807b0ab200a400683db0162427c03c8203243a049c23a8439000626bc8c4908e824f049c00181cda3fa0f02093c12b07e629dc3654029824e36dc01480570aaa156409383db040607320e7d22110d9073603c807b074a0254799910911360e54200834a824f00a406880570ab2418488e8079039a049c3d88a7d073224144a58a7d010e0c6c08691410fd907362bc8029078a015c2ac90610aaa09042a186ff039a073c43591d30b62116c23380d1019e015c2ac8555223a01e403d808707b60e648d98803049e244453e91411056025c13488b50fd5093e344822f0c29073e2bc805720c201e403d808710260e64401894f039e08bc2e58762839f03441e2808712aa415c179894b121d07362e081cd20c2021c8ea86ff0af200a41e280570482150c0e78b832362163c8ed84670bf5073e014854300ae090488e90610af21bfc1ed91b3073201ec127870508ce116c47c81ce849f00a42a181cd0af21bfc2e083db078a093c16589090d6a474a484c02907b646cc1cc85c10dfe015c03d846708da27c447cc5fb1055170601480570ab21554120807b21d21f6c1cc85c1052e1ff2435c58f0b2616445c183db124120d60438a1c8e0b0f148ed858f0b262e0c4ec46ff80ae090438287db21d220d4307830b0dfd20d602b82410fb600a403d83990bf61702382c1cd20c2447449245fb80ae15642aa80870ffa15b42fd908317ad073602b82410aaa15640e680288dd3256c23d41cd80ae08ac0438d2520ba172c8a08dd31b06329c101856d045e15241ed89931bca278c6ef82771baa1ba4429402980ae15642aa8087039a00a4692905d0fae450410187050a910ffe0438a568053015c120911d00524874947906107fe10f432946b5906a164c4eb443d810e48bc84882cb24fa021c91782cb13e50ffe1d38057039a15642aa808704061ff42fd876311fd0fee20583a19a923ea46fe429d8bfe10f2014c0570ab2447403c807b0742008c01486b514ee47f41ff829d07f50ffe0148a770cde11ec1ff829d12111ad602b81cd016203640f483a10052156483085550afa000c5ee84cf0d6a0ffc5e5860f0986178c317831d05491ad6407838715590e8602b807900f60e8401682031b6e015c03d8079074200b405880d903a641842a1857908b721ac403824f8fba0bcc12786d4874302c406c81e9231a015c2ac807900f600948c483891efe1b2c00183a123fa11d422d9226879f11dc1e74607810a057a2a6c51f0a9114e61f8854d09b219a48f1445b88b61ad485c845b0406181c3f988f90ada080c81891f7003614e41e148f9816e193a35ac5a7062248ca22dc56d0d6a4502031c45b00c50aa647c82a886470c8c18f89e6939f291450b8a3307f223b24b7cd4f1c8209cc65b495b815e2e0c1fd828a8ccf44ec51a42fb8cce256c48082fa90d33b348d581e910d2467a4b6c439074925862ba825e92bf1f748af8f0b045e1f22303c6450c86181a419c96d12dd1ac650e897d14a61c2452d406380c604ca13dc96104f61ac47d488331bf50d36294834c85f70bec4af82f512d10bee17d83011401201622c8804855f178c15784c08ac3158495447f7912e1fdc13543338666290a2efc5df1d75195632a824c9153162c45449bd840201940164959895225624c9c5a90a89262652c9273143d22a63ee88a9066d25be517896e92670ba4232484b909626fa318d0851e320984318848e909726f424e8956902f212c40b48e9909624cc0ee88e89267212c40b893292c335447d48e0487bb38a41ee8e0a9253084c80943538a1e0d4a303c5830c0d18de31b8caa920b074c0cd87b0902f079440b48fd91fa380a13dc27b189d23f67d48d4e91bb3884721847f1c69104e21584131c690a1e7a98825050d230e8b68904915732c470b8cff1326389a448ce291a9208ec6ec482b90564aba062c1e320f20312364ce310832390a105c92913d503e607c820a80ef) (ReplayFast.packedGroup 6 0x83c15085a5043e1ffa036c03f03f2262c08490870d9a01b435b407183061b4c35e86f91072041403883d48b9b093c1c291128b6f23148f045af9b6e46b49214541909e1bd43d5842f0c7a0cd229cc6f50f56253a25fd0a309de3ca2250c437046101de28d8076893f0d1c04686a280fb01f446988c282371dec08d44658a6e267a096c2010b32167409685f288c700a403f4461847e43ba227ccbb018638aa174c2e908c110f61d383a507b244220c0c1850302334a1fdd2d511a90ace4fa82b3141d05f666c817d04560fec00f8d0682fb342c28d91371a02176c1b0840b18ee00ec0be4403a26e13ac86243fb847633d203bc03f07aa3ab403b86f687db08e475640739d5a002403943299242185a0e2c1c3038905b6194816c827b197c09e43e38a42127a1eec9610fa1064e2528192871b011c7e3436b88e614e2196c8e9098e205a00cc08700310bee367844282e3004c0b842ef840a1da2163c66d106d0a261448db6848f091c30441158fba045214fc2051339017e29a805e827b19ac09e427b8fbe446a134c16b100e3ec47d7838522ce0b1c52d866b0efe05bc52b827b0cfe093c1f383f104d223cc52683c303ca0d8c227894084f705ac1e2826311d63ebc1c2866b02de29d4134c1bb1f5a21ca131c3c5097d093e1c28994842f0de424441b38ab617420c9c1e108de4952031c7dd00c501f60ea81d703b2232a00dc56d003601f208ec9cb023a342c20b8cce823b10542178c7a816734440598ce7082e35d2059c415085e338200dc0b30036047423c83111e32451c00992a6823b41ec0dd868d0b1642e42b682032412153427b85350a6e18744d7862b0ffe0472059c68d003642e42b6820307ae134c08e8799032621d48a38993016606cc33587fe83670f5c346858b00321874306847708061ff492c87fa8037006c101824e832718ac188861d1151047685c856d04063ef4928862b0c3a153200dc56d17ae1b2a00cc1930032162c0d940198032057c00d91410ada080c08e8fbd126e0a6c28392ab0d9504762b6801902be450485c82172169006e2b690b90406098c8a087d70c861914428831104ba451c5cd801b023a206a131c0190a3e1b2a0d9c0190ec645020c9c01902a300a430b4019a23a0062049d2d7054900660498019005215b403ec2030b160b6a00cc0930032047403e40198032054403e81a30326080c3cc83c508ce200c2e64151812642d403e411d8ada0934121851f0e81006603e8093065a064c233856d040615e47a780d704d21ec4115801904aa403c0a482fb1bda190c32287a509822b44887852307f5006603e80930b1609a410180d71136451c03c807b231a02bc196856d15a2006410b8151053e424c37440198c560cb42d385410fe60bbc00c40938ada2f5c8a08523012638fc7018d4f21fe010c39d86f9227e377a049c0932282148c2b68bd700fa064c05784971efa035c13481490f5a08ac1ee4093873215b45eb80930b7621d43e284948127064c24b407d832615b412f82631f7a356c0d9840b00364a4c2bb91410a460e7c1ed837507c216ec049850917ae02f42bc880304f6200c20580ff078a119c034807d10d6047411482b31fe60bcc42a867b0f6223f42f6891102961b6c36c87b30e4e16dc745859106d5098e7de862b06220cda0c9c19306360e320c9c56d04c60e348a0887b11fe148c057919f015e0cb474c861103d2074410185d304aa3bec0c983c5022e0cb423388051e2a0a04387438d83d215b4828426384c60c3c7de426383d215b413142c383d2252a0a8c0af0515053e53b880e829311941f18087245e0f1401480690bfe0b0c02b90610456424421e921d0292054423184671bc2374c4ea8dd50a1e1c9c85786d90f4e053c39c8bb682a3015c03c8029010e1c1c1ba4149887a021c848922f03be37846e98de313aa16bc39389f509be1b6409187a702a2052439c83ec8587015c1f1853d026212842ef911b00b220842ff82c301fa220c23283c500f6480444d88bf071a0e9c8f68fbc88cb275c4b1836109d6469c279804707c600a42ff87c508ca199c161911b0bbe03f4893900d1135199e1f185ff0052258c30b89d706c213ac8d3846523c2011c1e2805710d601e411487810cce3dca4ebc3c52439258e01483e3078a4874250870ba5b621aa333cc6713590f8e3339061087a021c9179091005201bc1678963078a487461d831d07c610b438543e38c2e0f8c23d49d18456015a4b1c08712c63c548484963810e07a4333922f078a0cbc167843d12c601e403d8fe30a29199e0439061212200a40348087245e077c33389d11f121b6439389d5a2ca3b3c52b49d188ce185a4d9c2f303421ef24d8ca1b079a28720bac175049515068098541207d26b61538d5b217925a6261815e91b33ea46a448ad838606ec0cd436b94462884251896886d31cf434f805107560dac1b4486783920b0c412470d8ab609322f6c86714f516e64e683c28ae7156c307855510521fd21a6c9fb059628aa0ffc057010501f6014870d11b221aa003c9ad08720d84279800700c71e848454007935a10e40f4836109e6011408688bf01b201144d681e9032a3d2c21c914306c213bc279911d08f615cc2dc810d117e074440282a31d76018c4568089088a05e405e8509072e417c82a896f000e38cc03e8dcc800f))) (q (ReplayFast.packedGroup 6 0x9c220bc4b9096e026c5a48baa879f060c5304377908621044238519069b10c4138400186662dec1ce85231086210442284b9096e026c3a786a50f0e0d34000842f25dd0d36851843708164bf441f433387322122180c4b9096e214c21591ae84e3026c3a49192842b14648c58ecb0e6613943a841f1897612dc28c803d06b21cc439b873d0ef2026c2388bc681e703cc8c5416788ee1d7a0b0c4b9096e12b208fc4bd09764ba208ac1a11d023cc449940f58d86052a06ac22f17c5022e0458982812f250c1678a1e80e3218c5f1406387ae3e1a010c3e7090d004e00989b9010e291408f806300e22724010407183ce077c4a34021810e047c94087290f66018c4ed8a4300e2480c51980210b220584233826d22c6150c2ff915f148d01c652192810e4a1efc2d38071148e169c4ca8f5100323c6431583110f9101c61818641049e2902031c11f13b62724057806300e2077c49d4071927601c41f083ce80e34a0439386d903e228fc0388f8900d20f8406a407188ce2172031c0871489004e4ed811f0daa004c0318097022a01c407a816706ee185c233910f1e6a2f8c1a640f581ae37640a480f51ea1045604b80af1775025e1f0801300c60cbc1e280970666119c8fe8f7301eb006482e4097878a059c1bb809708ce47f485b8f731ed20064959834c812f49cc1bb406384e21e04057919f0426018c0f48013015e00a453e80971136158c07a82a6812f07a405781d1078a1fec08a80190732025a08ad05d0762185c1bb846724e5018e0578063233d004e13882f3042a0c040f484170026045220bc4f905550c06179832f0f7a40ac00c864c850b0c043394271815e2e0c1388284869b0cbc20b82cb12b20d3220bc88b12910dde4988946858b15ec69d4167815e084c0d68b83050a00a44374015802a102c32a90a302ce0054154c985082e340420a8d0a82cf0054205865502ce0e741cd875b12ca428c1534167802a102c32a868d10be45843768406802b00541ce8da302ce2f8a00ac167002a0a266d18be2802b1a3416287150caa428c74f801505520bcc00881670762136c0dd82891f5648dc2bc839b06ee273a1a2cd9b193633ac6cc81071b390a2e219840685130f7c2b041678cba1a3432a8fab002e059c1ce864d0c8e368c8b083450622189c312853705160b9c14441678d1a0b147d592370caa135438a8f4b08ee3a7c15382ab002200541798311215617448b085790736059c4e742c58caa3eac00b868d058a0e741a2806f0a6e4a3c16283d70caa0e743468fab002e0d14037800d0372136423c8555121e26e2162c06f0d1a136c0dc86550cce3eac00b82c50b06086c4d2928e858b368c1a285370589199e7d580170d1a16241ef85611b460d1426d853724b5158690f8bb28a2734d46408d331a6e34bc69885130ac119965f88c0b030630ca32ec68d243e16245954657979e00d45b346558b161a34290882a882f261420b842f1c69172e2e587ce8aeb172c2ba46538b96477a076c5cb01d919162e587f48ae7172c2b9463f8b96202a048c5cb012115362e5854c8c47172c43442af8b960aba30ec5cb0ca914b62e5852c82ef172c0bb42c78b960b1a17dc5cb05f504f62e5813c8c23172c41b40f58b9603d22b7c5cb0add15162e585448c13172c44245ed8b961fca2f1c5cb0f0515262e58548846f172c11b45df8b9619c2203c5cb080d130e2e584c28ba7172c33245d18b9619722d2c5cb0c4516562e585e28ac7172c30840fb8b9603ea271c5cb0f95133e2e58594898b172c26744c18b961312259c5cb098107462e581d089070e140b5839f074645140cd4121824223b21a7d02707e2488a178c2f114e60d3c53784a914d9106e20d88fc85eb072493042dd813e25f2164c8ed148a282c520881513b50a2e968828a8543317c09f8d088507172c4b44271810e169c646886f0052091210fc699036507ae23a85de830f11d42ff9026801f266c0c38589148e021c476800f12ea027c5fa400f98b6021c0078c551f76290c16484c90936166c62c8a4114ea0e147c2877f0eee02e4856882c830f003c62a8a4517ea035c47683cd14862604090c09f12e9003e0078bf4823f418450b400f801e0a0c62f400f801e05e42bc839d0732313c62d8bf518a621940c387310e7a047c52187e90952127452390c111b630fa08fc3e107be0f5c19f89ce801f047c1ce800f189d047e4ba8c5f023e0f7c3fb8a450af6291a08fcc5b148625d408f849b148e317c090831b189904861388c22823f25d408f84b105421e1c6278e790cad047e62f863f023e15ec522411f94860f1404383d911da28cc0f28ec90d8a1ca481781eb142d003e4ba85790732316c5fa8c53007a219404687310e761cdc4a2873d0f0e02f4007811f07020df427183a907ca16ac2e1898f18b9047e5218bf50732314c0468c5b0af20f1423e849b08fe291c62b91311df216244b283a9142e2914902837f1416158c17a82dc801f220443f84c707be12cc2578a45127619f410f811f0242003a150c39d13350a0e1398c22843f317c5488a8f07320f841eb8c5311da28cc24180a703ba1bac95d420fa07e15dc14140df9fea04ac4de40718052035a036ccb119fe389c0c1851b00e21cec8c98dfd04e638ac291839b1c2e22ac1a3808d00da037c0728dc70bd2096c32987fd05be) (q (ReplayFast.packedGroup 6 0x2a613d8f4b0a420aac153820501520b8c149829b05c2130c1c7926514ee22cc00683e509a6187213fc405223642f2054c27b073a148413f84c3071e4994141800d0152404c2d74283848646746db427f9e960a9c155866b040a0e74290827f0c5a14dc43b82e71b6d09fe335860f0c1a0e741e7427b9e960e7429085850b7e171c261866909f62bb431683cf054d096627c819a84af330465f8cc3069a321a123c491103a123a111ce231c5a35241a68cfe8067347c7268e6718da39ac0198e6c803b007479240eb850a03aa10ec51f049904ae1dd870100be04ac43941a19fea090a0c5c711077503367a580170a4200348d6838723fa033400188f8827b0e7482e412d8206129c0c5410d892e353a01bc03d006e010c5f840938096021c00b809309fa13bc3f34093810e005c0258691012613d427587e2812709fc04940fd848a43241264093915e012e2ad80570342020c29b8087002e181c30680fd0aae156c02b81a10106021c00b804b0b320a5c096404b8ab6021c303860d0aae1a4402b81a1010614dc00b865106a2012c23288a7057636da025c087002e156c02b81a1010614dc2ab86910ca218b4303860d012601940868595055e0a540258246821b024c8be8a8681fb088c2f982570bca0a0c1a890248127156c02b81a1010614dc07e82230be6095c2f28283027a024a07ec1130ab6015c0d080830a6e043408b86910aae021c00b86010c0e03f42ce821d117a12cc12c857504f60a1a07ec55b010e015c0d080830c02181c29b81170d22155c23280fd06010a1e890847a834314840d08117214506860d0855b0d223c148be8744834315443488521010e005c03282870b7e170c0d086010ca218b4209917d150e0f3e1578db683430a1c2df85510a42156c11192cd04ae17940088e9f022e015c0d092d705050a1e2a8855b079e088c2f982870bca24847a584c325ae06821e7c6910c020f3c209cf4b0c290f3e30086910a42156c043801708261a441e744138c36173c3ae84648417082c471415d8e0202e40ae440795da130a200c0191ee50fee20a90ea842314bc10843cf9242183415385df0c110ece1ed870a871f0e74290866f0cc6021c01492650c2a48ac8308f4b07b60e3c45991ab1d3221bc13587a5053621821c7c0870a6216a42b88db68707116423d43778ab621b210ec21d0a290dae30987c50c020e3a1b3c30f24d50b1e02a83c282eb4b6c0ba41ab84b61c8a066c04503560ba402d80cc81fb021c00b80fd0bf2165c163434d807e0d321b2c38321f50b1e1638611080e1d3422b848c869b0f5437b86d10de21d9c3d4876b09463ad2189cacf1bf50b5e1c3892685333a6c9584291810e005c2cc400180021d520dac0010369096e00086aa822b00043cf406585324b8418d920904b60454148801705ae0c4c1a68065062739fc1e04065848a0934032902085af4824431825b0522005c73f839907860d345f1425b85220d943fb82d706260f94475825a85af0b5c7de831b04d50d9608a868b0ab6487c89643538d12104a16bc115063648244318ff905ad0d3e31f9020869b160c29a854c822b0454148801701aa4b8208ac31b00ae04540d0868b02be0c6c7a582a5010614dc32485bd0b2a15fa08ac31b0c9a147c18d8291002e015c0af828f09021b940d0831b0fee045c23d86891b420452199c58911d50c06140800f8fa6003a16bc299021a0a94729833685330c6c1554291863607a43ee8e7f033e1e848cf4271874a3c646db40d981ae0364058814883e318a45e8418b8d06062c265416b885a021c24b816b14b223c44bd8a1b013e1a047c980a3014e3a3451c416b892e10b4043816b095223d450f809f0d0e3e4c05180a71d1a28f20b5d24d025e125c216808712fe23544b3888724e61cac363816b01961a44483840107f505ae04388d50146029c746897282c31fbc0d78970825f04bc52c897b0956290a097c9ed1062291a08fc535025e135a04dc36b0cc2026a079c45d126a117a04dc65f069d023e0b5850280032b040008273162900065bc800102c22dec079811f1592023c5788bab01361d4c3a7874b0df21a9439f81f1174a105497e41f183e2211c0c28b9d097a12ec863836706ca3b0c5d680510a4e2cec2e1855d04822a620f8c51f175a2c6c01d913f170d06167948455030a13dc27e84ef0a0a0dc41d9854882c303cc5bd85190eea2b0208fc0f300022dec08f876316ae14640f8827115b22b6c1488add0b8605848358ab6852312ec25b847122560d4a0f8c4250f09047e4218847107a1464212827081e7023c000833316f62b345d08af7179212e425b885308561cc439b869f0ece1e1c97e84af178605e40798bb1023e2a8445a81f081e70c0421588530e621d9c97e8bc30c7200f4420818501e62f1a0c2cf2908aa13dc14c88fe811f00041998b7b097212dc0478185174210c41e740f3897612dc079418596f60ccc000808f06ee14341a684d906ee1434047834d082d023e25e84b9096e2b2456684311d722b6c398873701ba1cf43c3808f06fa0dec2578abb0112157c0c28261158e0b5c16f829115850dde1bb84db095a2b245668add0a3e170c75c8adb02c31cc439b873d0f0e023c0b08abb0c724502256c4db097212dc2568ba1079f3ae45e483cf0e6d136e21884d9885e2eaa256c4170a32) (ReplayFast.packedGroup 6 0x228425489bb022e243211bc6290c06131c11b8629078a005c475900707ee0ee47b78a76846f034c127888d046d08b6380866b1f09089e172923c83ef07dc7e081af09a21e3a111c3d7001505162c9814482731e543478fc10e421b9c0ea901902b6122409c83ad0369076e18381db095215ec162865917c907f62ff8b6281171ae404541d9814a2b9495885430f1a3b8c1f4824883a30f94475800a839b213487441a993fe24b416589e481df1a4c33c40858c021564262403190f22c22017c02f102600bc6118031190500de01b8bfb185200c4644402f805e06a407786fe805f021407781a9219200bc80981a91e96233c1d24085810a03bc8fe81a900864082042c085072e232202ac387078500be04283db002e02140d4802f00fe015c02d8055039a0e641e1866b237647841eb81d1086a16e4151857283a301fc02d91ad002e046c23d863f1f0a2a7414e41cda3fa0e6402141bd8d1208bc25940ef87b602160d4808501de10e40de9021235a016c02a903f0782490c3dc879c837b02140778475005206f47fa886a81df00bc0a881d1017201fa042c1a9010a03bc0e641d1a3fa3f1c1e041cd839a02e481041cd8ee60732077c151010b0214058802901de06a401781bd00b62f748f086130f8a1c04349847b06da11540e882a30bd63aec4358229044a10042928f3283a30b0c91341bd805206f2042c1a9005e005c03f80850ef6046c02d871b0c7e198c335859f23761f8c19b8677112d03be0d4802f0462428c27980ef037a02143bd91bb0e3506f68f0857c81df06a485184f309d600bc8a182310806016c5ee90c3071a46fc1d883a30b9a0e2401680ef0ca62f8c178896e8357244c4e941a9835606a466c41ab807e142a0d4c0391905065e2be8148832314a47f6414f948e285c4ba87091481022e05e808b014104ee8e0853b078103360668896824f06f4397807f101e493c0a783f30875033609380cd086610e41cd8998824f1f7406681270c2d04de0a488ea824f0e6c1ce804704460032071c39d00150336023922700ae011c039807f00b2427c12240738fba29f4845406d8a720f52021c05b058d002e716800b008633fc0368e2508520e840218cff1bb235240368e250852002c6fe912913a23152005c073001608ac00f88908017010c67f8d49007e01b47128dd90286146c0d48e23054e0a342148b6107aa04ec75686f10dee1bd400580e301c21c0c36887ab0e2e041419a85f105a6049c0ec8fc509ce175c15687270e5626b438981b51b5e0adc13c81fc80e7010c67f806d1c4a37640a18d490a3600fc2148b6118aa0994039890907da04ec37b86f501c603840f186d10f5632c40828335017e06ac7e24043819a38b471380431a9238a42888137086e388c0cb8d49196200ec02188910f1638a209bc285019b0744021c06d1c4a010c71180cd0816103c09b40cd9a9203346fe80431c4638b42ed8314819b010c7118d4900da38b406685db18aa06446ec40cd809200a484f800d019a005c111d1fd0255010e6a4806d1c4a389c1118e2b1c5a108431e83350f821ce402184a11bf9010e0218342844712840368e251c4e37f420f89210a3e35247d4822b09fe08b209bc2311bf901b67168e27044633fc2178d49026e01b462a42238446089c09b824c844738b47a58dfd1c4e10ac1114227850e089c1418f4b132d0a0e14382971c59089e14389971c520a1c2058283026e31546a488d7006a089c6fe84bf23b2382a14bcdfd0856389a143c28719fe0a5c7148d491bb238b42888283026e315448486f50de61eac35090a108c2371c42b8e0a852f0a1c67f8f4b04450a1e09b8c55050e04fc6ec4287826e0a1c1328916850f3524141813708660a1c6fe42839c4638b46a4851b050633fc29c8d491c5a04dc62a89091bb10a0e71182831c5238b46a485db026e31546ec89090dea1eac4959198850f09947d442839c4638b47a58dfd0832088e09b8265074104de1418137050e007c84f822b081610cc1118e26850f04dc7168d490a360a0c67f8dd91c52213c37a87ab129e388c89b85231c5615047134137850604dc67f4283850600a4143843903a10a1e1418029044e37f4142d14509250a0e022807f00b20a0c142823110d50a1602b8d49045626aa141c40b087237f402b822b11b1089e4488acf1a91074644889b6826f27446a48dfd0d8238b2099c40b1dda3cc4140413180560f02094c9cd134503de09788ed1486285c7cc8a4481bb1a0c2668f550b65018629b806101ba156c11382b9026e0a9a06ec13700c2037429586fc81bb037409b81c923fa06e40d286891db2018429b82ab22fa0eba06ec0dd06b604dc67a853704024574322822b098618e42db8d3f1bca175428d90bf07a9037629b813700c2037411389a5051e04c409482b90a66226206ec22b026e33d40308d3f1bca00fc28b82070de21bd406e87ab129e376c22c80f702660ab415c885a826f14dc03081d11f160a1419491bf03923d4c1418137050e14dc0308f8b03923d4c11382bd0402417426085c30fa90a1e04480951bae312c69f8dd320ba375401a851d06ae2b3c2e1873106d20992142c2850a3e4172142c1d109fd0a0e09b8f4b02bd0746120822b189634fc01a88890a420f446f28ddb0a36377c1038197a14a0fea0cac195032e0742102c47720f9)))) (q (q (ReplayFast.packedGroup 6 0xeac0368d1a80ff004400480390506148c89b8361081600741ce839b00a6001401d808d068e011c1ea86f70dea1b4435d87ab00fe022c41c80bd0355022e1a68e6e80ff0f5437a87ab0de200ec0fc85db03d6039c34e804d00fe006413391991b8100e61418523226e0d84205801d073a0e6c02980051a1600e473681071cd100e61418523226e0d84205801d073a0e6c0298005001223741418d0b007602341ce839b0a460d84029840b226e00e47388e4f1ce6060c42786f10dee1cf435d8789222900e61418d0b011a0e741cd852306c2014c20580391cea394442786f10e7a1d9c1c084e70a9d00e614181071a15002600e82830a4644dc1b0840b073a0e6c0298005001235e468581071ae90026046839d0736148c1b08053081644dc141803919c6337c6708ce50bb611fc045874f0e961a9439f865b07d60024222806d0f2e336a045c28319c6148c89b8ce108fe0e7466f837d21820eac66b8cdb00320e3201cc08d073a0e6c291836100a6102c89b80391aee35bc6b8850d0bb6039c4a787bb0e7a1d9c0e583491ac61114036c72d071900e60c18039011a0e741cd852306c2014c2059137020e35b45928d7300da1d4c3a7874b0da61af43d586a102f6042408280a123320cd407081dd0182175c2ec863b0a8e06d42d6811480db148c89b839d07360d840298d731ada102c02381cb0f363582002c005192631d46488c95191e14344a785db06c900160028cd31a16330c6678cd508fe039c288884f13161bc40c0873d0ece03348609103194a373c00c856d05be46b413040058a3601b463f8c7d18f6176c23f83fb0f761f0c3b386f907de00143c5406d8a36095c036823b19a101b61ea86f50f5600fc0f5834d1999014e006802905850076291913705060e6c00e8cc9198e322c66281eb18f100762918361081644dc141839b073a014c00e806d05860032036c06d0076022c0728d1923b23472072c51b07aa1bd43d580e5129e3972072c1eb0686476472d408b9a16398c732898d1cc101b66af8d651ad635a42ed87f880a7148c1b0840b226e0a0c1cd838d003b006400e82671b59007666e8d671aca00e40c180e7011500461cd814f06b600440298c6100da00741338c42803b39dc28d82070de21cf400e8267188e060c217810722e231144828c40803b306c60690d10aca0ea4878801d183101b61ad8011029e014c630839b00da00740728c5b03f6303a036c39b073a0efc6ad8b5c80a731841ad8053181e10bc62d405386b639dc008851b040e1bc439e814f07360e7402980e5011a01b460d8c19182e304c23f81a080db146c0fd806d18dd07ee0838c5681cb31ac60a81eb18d1014e1ad8011029e0e6c1ce84670866314c628808d1cee146c10386f50f561bc439e805318da0eac1bf84e70be1014e607808d1cee146c10386f70f121aec36886f10e7a060c41c82a712ca11f41be84b1095e18ec354401186b639dc0a7839b0a4630b46058c39186602340c18107085e30c42198249186a42cc00890ad1856014c29b860f0c1a177c3774053985a0d1c61081fb00a6421c0728c2512ca16ec13f42499866302c217839b185a0e74617850d0a86092461585290562072a124c43309e209244dc41cb8a520eac19e81ca86b7148c40f414f8a46207c602814f0866450c6048bf10a362fe473b82070dea1eac378873d180a053c2198bef085e0e6c5ff839d180200441a78c07215a2ff41d5851b0cea17c45fb84e712ca11f41bd434f8a36081c37a87ab069b466427290ce8687399468e81eb1cbd0b1e34482c6862b104421f82e08603093c24b415da3fa0572172c239159d01863008ea28097012c03042e1867e290c4768a451e2a25d4584831705c10b8e05f818885c33e6c52342c7a3fa185485b81bd1b450b1631583b68523069c243847f1f6d053e5f78c03181207ac5f8410f817222b405a810e803b10cc22a801c80e701e403d87a1019e01cc5df85630fd90486090814e823b189c3128aad0f8902ce05982730239088623b8b3082773a8c34889550522194202ec22100ba04ea0c5c6e503150b0e0238976844b089422d402b94ee00ac4d74225844a156430b42259db206ec83080170d2a089434d82c30ad6159c2c085df17ba0f0c0e842258d2a3b5c0dd904f043a48ac34d82c3058a159c2c0856d061600ac1128242858b3b5c0dd904f043a48ac34d82c30ad6159c2c0870103a10b0e34a844c83430eac1be40038006068215ec4ab013e47ca0fbc4a903ed0a36271828c85770f6400542b989da13f42b58926856f1a5496e42af8fba20a200ec37106e613dc00e4169861e0a4c0b48e7d0b810a5e2ff8695112907f623a81fc834f3f140d38488851b169427c423b9922334c63e8ccb047601b2143ce0519f238246c381c71b89065e1e2819683d710541a640d9878a03620e2c1eb203905c60238462823706dc0e2409b88e6026a012c02502e10116143834f051a011408d428d886a0a1c151801700ae408402c886b0ab6147c322860d0aaa190c2a285eb0b6d0a1e864801700ae21ac142c51f0ae50a0e21c89c684cb14a41324279a2de191430685ec84cb08ec7e5884e849f005c1e288eb070a093c1ae839e849f0e140b783f713220d7c1cf4237846e0f141328385049e17343bb866b0b460fc439a849484cb021c1e284c70292) (q (ReplayFast.packedGroup 6 0x1d1a023c0330b06005c29182da806700cc023805f878a1c52023c033228a0a9c023839b078a3ff402f82470b7621c485e405fa28a0a9c0238965078a3ff41548120808f0e6c00b83c50a4648340238339021e1c02023c523241a0e6c1e29145115a1c044c088ea80670e6c29180330b1a483400b83c511d61c041c980b909f222b2019c523241a0e6c00b83c500f200cc02388eb11fe148c81b920d0736249c380900500be07244b286451771011e00b83c506be04ac47540338a460e6c47f807900fe4a4c90683c5008e0d7c475830125320bbc14f836f13a6093401940478a4640dc906839b078a011c178900501f1011e8a180471172093443e407f802e0f1402480f1132223aa03cc3c500e7148c153839b07a2207c8a28073002e01241528111022e04a459882f30736005c291857911d60ccc46887570c0e087c196860b063a16ec51b84971f6d01ce1538523010e451440f839b10ba01ca03ad1fd037901ce00380d7001200a4003852301ae011c09b8057223e049a036cd930496020c43e405391ee38146fd8529001610346a188030a961e8c3d3869f0d66014c627824d00a2443401a89c1079601d2029cdd31c0a37ec294805319f221ac02c90211a8632ac1398e0700321e72029c0ff00823f346a14033806622e443e40398b4e28ea00eca5b00ca25f2009c15903690026005800780120074003801302bd007600e80190012080c1a9401d803a001c9158467058e002200ec00901a63dcc00e801300721a2484182c51bba218c17983e1078a36c449281a924e609444ec403ba44216d201cc7db0b61007615a8009a0c20f8401c83ff07b60f8400e80390e3200243d88a1b07c20f1491e8591147100e6004801d07c21ec41e2803900760f6c036805306060f1c4b9406d885a0f1c51e405389520c14113403b878a259c0ed8a1e8073021c00e883514b6021c1e2803880130f8404380090af6295c00e83c5010e287401cc3031ed212a44be4009a0e2007400483e1078a25fc2168a1f16da2624097849708ce46f426e402d861e3c6a00ec065003a07a400380870a02467c8d580ab015a0962011ca5708de0e5200ec1e9000e3b348cf83bd015e0c3c2e98db68027119c00386890eb20074009802304962f8c3e2886305e6191c2bc83db0075008e06984c30c56001c04386a7023a1d6400e83c507c2119c45840138eb2034c100802d09860474314862b00ca008c009402d84020354144401d8456001c00e882700471a240698009010e14fc01184c30c1a4574314862b0c9a00b47518465052a0a8c17d402d801220247b940238d120dac2008288803b1a24069802310c612cc315862904562f8c3ac806500270f843d8854308ce0f14043802d00262914075801c805b021c14780090265008e115875901a60f8418d87b110060bcc233800907c20f14043854309860a3c31481330026291400ec593039e00b2004c01d0012207c27984ef073a0e5c4b68049000e46ac766802318ce3cc40f4828c8047001c76683e1003a0e741cb800912da11ec887881f09d60f6c83482f506ea467c3b64009873a00e46db800700a602bc8cf800700a6068c13b8203003a00241cb839d07b602f43b7863922c201b432f862925ae189404480230516138405982ad0a7a004c1ae85e30f8a149c29b807300f201fc19a87bb0f821bec35d808117fa08445f940819cee09cc33280a080ff30e41398c0880f301e4685807f21ea1abc789407f993a09cc2894079866a1eec3e186fb0df23c4c484851280e7379445d8345066a48c4789406d873a4aca029c397073a0f8400382e70236125474c80530eb241744b7899b0f9a1c7a029c11b1d320b9c959876e80730e7444b402d92ba28a200ec01d000e0934003801d0aaa48ac1cb91ab0a421d341ce835300720f8424b896e803b001c0af4009801200b430b4009805a00241cb839d07b60f84003806d003a0d743e2847b056e46ac126849500a60b341058081094a25ba036c02d073a0a22029c53d038900ee1f083c5010e27044809273123627140ef9296803b207c016801d00120e741f0800723563a6412682a11c82246c481891e805b00b41cb839d07c2001c8d5922b007248ac72085210aaa0d4c3a68496807346ac31182311d3100b62a18009010e41844d2802d2236248a016c01d010e27041e285b50f6e1e541ed83e10b42240442c89be803b0e740038087045600744d28c36803b00241ce80071c8a08fc62f4009873a378a003c02900ae1f148f0911f20c2001c03c807b0456021c1ed801d073a06f41cc929311fe00240398801234e04cc16c831d1bea37a46f38529105d00760038db68013001c02b80cf01a22a2c0b687ec800f00241f0820300ae033c0688029000e03ec44d80910c2e10cc1c14007805221ac1d9800907b60f8400c820300ae01e403d80cf01a2054400e8e9f08f613ac2778821053a08a413b82550026172c15480ed000e177482a401d872e102c1ae896d027a05f4451855304e632dc65e8541197100466828d911c86071c6e5400980ae01e403d80cf01a20f6c00c8203074a002404a9109091618c2004c3db074a0254884802d01f60d2a002c39b073a148c008828306c244dc205801d00a600140468009007600e428d807f040e1bc439e8767069e349c6908d2b0bb611fc1f5837d088a) (ReplayFast.packedGroup 6 0x11bc50e802305aa129400e407594ae017c522894108de01d44be80791e7a287203cca5700f2026615a8a5a80f31a544a0805f148a01d44be8103094e07840c9878f0dc2227c50783091de223cc18382bc80eb3c5402f8a4500ca296c252894108de201c50e91cd059e3cd44e082f902d2283a035c33f1439017e03a88f300be01e4035927f05ba32da03ad06100e901e678a807580ea0284479806b14ae287434381e700be294c4038a5b0c3e126c03c8099253a3edc7b48f350e5615e41e288eb08ce1c8482283a707460d741bc838707122504242846d07ce0ba4526409985e649aa03cc06b14ae017c5298a5b093628740f3897d114a069c7db8f6906f215e431a407580ca0284479806b14ae2874343805f14a625f493f815b12e101ae23c918f00be294c34d8941143a01ac52d80b3016228ea035c479100e0b1a02fc0bd00d6296c06088a500bd01ae035860500f101ae03c880700d6296c31492b308f201d2035c2f300bf030c05e80c1143a1a0494e872b0d8e0c7c4be81d700f2459c51d80a701362934205888f1126201c4a081250042017c38a919b036a1b747648099013a06dc0ac815702fe2704035869d1da6283c39887a30b76219426f839707162ab472a40c180f207cc8cd40bda31e01e606180bd03a201e452d80c314ae030413481f712f901e603c81f1143901e61978079018a296c45282f906ce283a062c07905e618a419b40798186295c060927300f2031452d838522220fc4526846d1281031603c80c314ae07943438e8b0e561e540608fc104d225f203cc0c314ae07943438e8b0e561e540609273017a0f940628a5b1f8201e44be40c580ca295c06181e50d0e3a2c39586c714760b747ed40c391e6001c0658a1d018a296c1fa80c28197001c4da81ef01b20022062c8f31282002400c8007100e246401040c38c52030c179833681871d6450e80c30012295c11b8f348187250452b846d03fa2932060c0bd049d02ce4be81d50946056c3408021060a3f14004872b11e61b1c05389791d9204d43f240b18042002447981df0d0218e419788a51d161cac363897d0e421e547e08a570162032c035805f013a1b9c44783a922ce294c244829109460634080849e8163029c0528a3b13be0f5c8b383bf042e294a02fc0210d0218e419788a5001223cc7c980b1014e28ea010c1df0d0218e419788a51d161cac373879512fa0f1401086b10166291402f8a570d1e12a4839846d02a606bc52681430282061c062921d11e502ce25591f2804300841e281df0d0218e419788a51d161c9c36c897d223a23cc0618b310e2a08842338a45149a040c092927a8043295c0ef86810c720cbc4528e8b0e561e544be868f08da29348218a45078a0c7c04f88f30032008406d8a3b030e04e45294021878a077c3408639065e2294745872b0e421e544be80b1013e23cc00c80db1aae295c821868f148a119c2368a4d030e2ee40108a528163077c3408639065e2294745872b0dce25f4358916714ae12a40c78f7b141d02be0ef88870e561b9c18186810c720cbc057897d0d620af48b38a451476029c02f8f92815f0c0c34080af1f26029c1118a3a815f0f144c040ad863e077c443872b03da0bb402c8155033e18044ad405d913a0e6402e40ab800a4a8c09840a1800e006406b40959066289a03dc693121500a607789228033001c005802923c244740a48007101e0e240cb8bdd016229d478b805700f600a45f1886b01be0bc465b8d4f04ce36cc00c896e80a701040298acf1aa206446a2409389321f82048c8d5079a25f2047c5bb07ba229c805402f800a00ba045c25d099e0c72044c55b010f00144574081800a173a03fc0050b1901e603f80790102021c005888d04c50206233807f010201e49039047002e074454b85c88103119c85b8f8507360d0203fcf872306023c32f8435230901e61c2877f045a0e7c21b88ac80e70e1424181bb0459016605f819b02aa06d2025c92f119a250449c891d07f1011e80981d0800b0ca40238005078a23da023c581000a0f142ad85bd0986015c023860900e5011e334855b0b7a160400283c5010e005c041860906a21c7472b804b0549001615d80048067078c3be8f751d910016005808100ae021c04080051242091402c839d00fe16241ef8225204208ac2d58041008e024c019816b1a090016040807f010e16ac02b822b0ab60014022804100f2011a040c0e3001602042e1824c8103002c2e1906701020f7c4df40818016170c833808702be119c2e284c722621ab431b8f050bf901fe03f808125b6022c041839d010e209c9078089001617bc2f3880c8117020402b8087236605d2044c0570b7a022a040c59b0112015c2ad8080800b015c115806900090226386859b0112022e03f851f098615a430481cd1d1e020c40f82a68113166c040c3d9021501fe22d892100fe18647fa407f92420912025c5810b12012c18e862f010e005c54b88f6809719ac32f86690b02161c0438017105a06cc0ff860906a2012c15f871c80f300cc67c8cfb0896341a023cdd51bc2112c6e9403380660c4c6a240338066112c71f820d1aa100ce2068e0504ca350a017c017078a00cc00a83330736160c0238689045e104c00b852303162ab42ea85550d120abc11583bf0c720a9c01785e923e2231c4a982a90fd6))) (q (q (ReplayFast.packedGroup 6 0x860f1802080e700144d3406d800a450202ec005206d016e0028f4680ab00147554043800a23fa020c0052525006e00d800280773ef40b1402b800a10f2012c23d0cad008e05b83d2803b0f3414c80c8802f0cfc0014011870a039a004c3cd1a2e4ac2001c005015600244d38003078a00bc1cf4003815600140048bd70ada04647a8802f0c8a08942a187d9000603b40028a451486276c00b8593208e024c7604003800a002c05580090c8a00bc9498443002204641da8bd70ada089428f855d134e0074012800306de037a00ec0ab000a00245eb856d04d5005e0028579148a290c4ed87bd249a164c01d88fb1d810046055800500122f5c2b681191ea200bc322822511fe4a4c28f85430af2045401583c503921f6406092af0812291452189db0b2603b413691d28013007400b80050232008c00583b501564a4c30b91bf005e00440c28281049a419c01b8009032a2684137821510750046055802300160e640029293002e185c8df8467005e3bb402084f108aa364c94784e90c6600441438fa900e901067768441024e26cc5219273142d0076055802300160e6400286170f8a00bc00b929300ae011486190c5045611d420d848f0039008e0118617005e001400b806d09e21f1c140803d800e028c1e68a4280470f1430b80ab005e001408c80172526016c02290c3218a04147588475056e0bcc07b8073061e403c08340098012270a00bc0ab000a23fc9498023002e0f140588041007a04a402a86630ec63c14233805720ce24f445b403d838606ec05c803c8083005c00280b10046091402e8219008247840944041838606ec01ec0b5021d005e01180ab000a23fc9498119005e010c10780170b1a142430b803d070a231c3ce89871a4a04cc3dc83590e761ccc8f086f90d4204a489f8235038606ec4568d2d0a5a0114126403d800a04648f083ba804700bc00281190156008c10780170b1a14243ce89871a4a1ee41ab873b23c21be41dd913f070a0432011c0050232010c1d48399004638fc65b8e1d1c22380c046850f007a0d5c398869f0e7a4434868837f18b636cc2af80b304bd008e0558399000a0464021812f092e008c205847d0082015c833894c808308ac07e80408183001401581c301990106020879d06aa3ea43988d47064a34e202ec04301560014949805c805f00bc07140ab81aa02ac002811d022e04642d3812101f60bcc2c784670a8601942bc800701823b6418681d3036e3e0407891d301ba02441e6849d011d03c604289dd14a2205450640c181761ec493840bb93b2027456f8a1a815b26c404e40ab80ca00142c580f117c6048413c916f00ae13fc2618b090c5618a44088dd11be608cc425405da1c60172054c5a7247d010e2d380bb0155007e1cb864f0161003600f8241001a404c021839b119d010e0b8800d0246010c1ce91fd22c202a202ac0ad0182015209bcf4b074d028629b82a31d764b348e38825032a1db2035c0a100d504d605085fa81570284055409181420242017c0a1005d04c605081aa81ef028407b40478142011a036c0a100d9012e050804a8257028418a4129814204c200bc0170571049e05082e08057028400b802a824702841614121802e0b1a08ec0170239046e00b8168808b028402241198142074208bc0170379045600b82d68223005c226410f802e0962085c017080d03f605080fc801f028400740d5802e0352084c01706a5041e05082c880fb028403e410581421b22080c0a108d103ee00b828481f302844e740f1802e08ba076c0a1065903ae00b821a81cf005c1fe40e58142208a070c0a110f9037e00b811881b7028419540d9814217ba06bc0a11031034e00b874281a3005c1a840cf802e2ab2066c0170721032e00b862c818b005c57d40c3802e2a5a060c01714ed02f605091b4816702848d640b181420f92057c0a103e902b600b850681470284476409d8142239204dc0a111e9026605088e0811f02844774085814223c203cc0a111cd005e050801680270c8400940759a7a320c66c8d430f6a355200cc0190dfd01ae47083cb13dd00460088e3e80c3018423240098012237c4ab81f7137d00e61678f448067028c0d890f2804715dc047849680430774497401d812629441758a42800f001c010897d1e2a47344038941143a0b3c4e08169141e008c52d81df110e1c8c77183030d0200743498f5d1302081403188f3078a293451d8125014e05940198f9313be084c0564021803a05e4010806a800f008c52d8941003a017c522800712fa040c0ea84ab0042287477f8309141e227c37186d90072059c526403988d63c3a010c02314b6017c522897d095625043408021001205844794007807203fc4a08f15143a077c0118a5b0d0209f439587270db20c7c00e81ed20fa1d842338477000e293447981251f120164057403992823c5450e81df0046296c340827d0e4e1b6400e907d08ce11dc0a681251499008e00e869300be291400a80230c0a192c3128132804700743fb8fab11e60b7401187af143a0c7c4a0897d03aa017c5228103100e0c440b382c7141e29342338159024a062436b86df0dce4734167825b04a601bc4e080a713be155401c8084804748dc00ec01d013201d402f8a571282007478a897d148a19fc8e88da505fe048c159401d80be01d45228a571282) (ReplayFast.packedGroup 6 0xc9c4e1811b052625fc87491910412084c39189e11dc64af2004c021013607740028a59000e284400e897f0012287c04b832705b20bdc4e186010e4e1cac39192150db23b8c523802d0206293c092846b002649ea010c00514b200844bf809b013e329a00ec00500422962004c005067e2962002c09b000e131c1e6894300521a5478a897f013e00140968a47052e137456f801d13c2029c51e833b004500160148f1512fe026c002809f1286001c1e681e5028e04fc8dc801d0f1e06bc3708b0905e60622002c09b000e0f340f2800508ce46e43c986c5018e00240d889430f221b640a580291e2a25fc0c18026800b250c003868301360f340f2803123721aa40048791147a06c436c814b01fe026c05289e10b4e079400383cd23721e443b881b100521a5426381a5149e18542fb845308a200cc1b183e7000a00aa018c02912860cc414b9174805b026c003911b2402082495e89e08053287c4a1809b000e00a404b8327138600b4034814705a207644f0402d800e1a0c04d83cd098e00b426e86a9001228f4052892913c100b604d800722364804104814513c100a6263800320b9004e373815905c6004a013c09b02f2001c77982f3161210b2010c027244a019450f80070d0a026c01080290d2607b47c38063005a0f1451e80ff1dd23b243b285430d7e0c9c0ce81ad1dc6284480889e0805b250c04d869320fa3e1c031820508ce0f1451e8a4f1d92049407a402780ca250c9128a1f231e001c014869303da01a4016857920fa018c1028467147a293c092803101fe044c01383270c0245dc08d80c5033e0a8c160824d1b6e084c118803a8063287c18f80070d0a026c010819d14220bf49618b1f00b21caa016c02900d2003410e8693244a019403f806d06160c9c692402980ae48940328a1f1386026c01c8942803f419c126802f00060cfc444802900050016002801e800f0014003402b800a04aa012c0051489006600280f88023001405e400b800a000c19f851f0af2150c005860f08f218342ef8007012641ec4c0800f03a606e43b682f3016a17b407582430b1e02a49388134801b391c0088c5f00ae08ac6a980191c8a00347038fa90856390200cc5430022317c00c8024802300447228d53006a00ac6388d94805700446f18d53006a391401584b51c2500ae0158e3b00d200441268cbb20da0094747803104ea04047fa8477116d00ae034801108ce1b2a008cde30022381c1728d52802300140128f4b1c761484024854300d22dd4003823107a2391c2058e331c82176c65d802b078a0e5c2da8e1f0f6e023423f802d01620ea41be80110e9e294404786a503ca02fc1f583ef089203a40da4011802205bc248817301a602e40e08066805b148401283d11c6639047a58e3b00560e5c70f847f07ae028c83a8e1301e606dc2238491149100ae118800b089e132438a8084804b00b471d8d090056317c6f1813f1aa608e401f80411c8a093442780250dea384c38b8e8f055a0b4a020c02b18be08e4684813f1c8e422403b841d009a014471990ad1c2500fe6a98c5f1b2a145c027402d8056342462f8de3005a381c2138d52805b00b4709802b1a12317c6f1813f007e391411f824d122900fe0028d090056317c09f893f0456354c01f840b00ee391a01fcd091276108c720402d9a1200ac62f8de300a2354c28b90da805700ac006802c8057015c1158d091c8a354c01f90d7026200aa016c02b0e761be46848d531c8e27441ea402b9c0e342475c8e46800b1a442f08041000a022401685bf001603642ce866b06ee155c09d8826800b0ca41bb8691000a00ac04140058d220014015c27b0101001604485510c1a042c06885570986032c00287f110ce01840158f52800b183434880050ade0e92020c69100a900b61e4912107be197434b80050bea04dc19f802d054e06fc061829b063900b61ef8005026e0aaa000c0170126000c34980ef0c2617dc692800105e610b493682fc8003001400383270cfa0c8c001857900960104021809d142a00842c883190002036c31081ed005a06a2021c2cb01320fe44f74041800e04d4165806a802f00bc02080030c2e01cc00b83d702b9005e00186170a3e19dc02e86930ca201cc598800320fa1a4c0d2806d00ba005c02180050af20f1469287d920ea06dc0dd8495015610244ed87bd148a039406b85931f2202948048a2a807b00f4001810900061a2402d8065001e0c5c057831108ce1a2402f806f008e06646c980e11161011e08c80471d1e0f4a02fc00f081611ec02f8047134a0284776405f8d12000c007831710be0194057831100be14dc0bb405f851e1a24001800f10be102c88783110266017c209827f054d017e09984130551016e02d8070807b000c01e805f00e3003c188831700ca021c306808b1b6d017e01e868900b71674085805a807b019400783170622119c00182f30d12217c01e811908ea008c23382f300e2017c0789273017501c608c802308ce001c0788091079a02b4460808e807b29145218071007a49ca038c96b00f20254779400f801e1a2408e864a801f01c432692830d1202dc30684b30c5201d4147800308f20054099800e816f1a244af80750902254428f8110816b001413c400f80ae003a00dc005003502ae00289a881470f8c08f4093800a191203ac0050c91)) (q (ReplayFast.packedGroup 3 0xf5c3828000801700140048017000e024c001807b000a002400b802f008a015c115809300a5001e0048005002e024c00f4005801a0024002857b000d0026004803d02410026004864d06220054138400980061a3400484d500120044005802f00ca000c19f807d1dda003c2a180030af20bcc32184c30e2a163c35a802480230024005802f0c72007c05982ab0622451c4a988c71afa1e72005c0450016007a004c00900060f5c0178eed067e15e4090800f00220bcc00c40098242011401786390b06006c06a826b118e00dc3ce80b50456033c2ea87eb1ec6353a002c943000a296419f80090042026c0038a1f012e) (ReplayFast.packedGroup 0 0x12001400b8003067e001c02280b30016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24319 : (runProg 6 (evenMask 217) (s24319,get4 s24319 0) p24319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6209 := (m.poolC false [17, 40] [30] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h70 h76 h82 h88 h90 h92 h100 h102 h110 h122 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24319 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4040,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5655,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2128,(R Z6724 u70 70),Z2128,Z2128⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7526 u24 24) u88 88),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z4563 u36 36) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1168,Z5870,Z1168,Z1168⟩,⟨Z2303,(R (R Z6901 u70 70) u82 82),Z2303,Z2303⟩,(R u63 Z3268 63)⟩,⟨⟨Z460,Z4902,Z460,Z460⟩,⟨(R u22 Z1514 22),Z6148,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2536 113),(R (R Z7089 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3506⟩,⟨⟨Z688,Z5165,Z688,Z688⟩,⟨(R Z1896 u38 38),Z6439,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2782 102),(R (R Z7307 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4168,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z964,Z5727,Z964,Z964⟩,⟨Z2148,(R Z6748 u82 82),Z2148,Z2148⟩,⟨(R u63 Z3128 63),(R (R (R Z7545 u24 24) u88 88) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z269 u38 38),Z4632,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1287,Z5999,Z1287,Z1287⟩,⟨Z2355,(R Z6933 u70 70),Z2355,Z2355⟩,Z3320⟩,⟨⟨(R u15 Z517 15),(R Z4958 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6200 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2570 113),Z7155,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3613⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z5243,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u102 (R Z1973 u70 70) 102),Z6539,(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R u127 Z2847 127),Z7356,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4340,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1006,(R (R Z5769 u36 36) u100 100),Z1006,Z1006⟩,⟨(R (R Z2187 u110 110) u122 122),Z6780,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3201,(R (R (R Z7562 u24 24) u88 88) u110 110),Z3201,Z3201⟩⟩,⟨⟨Z357,Z4710,Z357,Z357⟩,⟨(R Z1389 u92 92),(R (R (R Z6047 u24 24) u70 70) u88 88),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6978 u70 70) u92 92) u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3393⟩,⟨⟨Z580,(R (R (R Z5018 u36 36) u76 76) u100 100),Z580,Z580⟩,⟨Z1659,Z6272,Z1659,Z1659⟩,⟨(R u113 Z2636 113),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3645⟩,⟨⟨(R u79 Z747 79),(R (R Z5274 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2028,Z6604,Z2028,Z2028⟩,⟨Z2896,(R Z7483 u110 110),Z2896,Z2896⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4482,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1074 u86 86),Z5823,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2238,(R (R (R Z6805 u24 24) u88 88) u122 122),Z2238,Z2238⟩,⟨(R u127 Z3249 127),(R Z7807 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4828 u36 36) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1479,(R Z6096 u70 70),Z1479,Z1479⟩,⟨(R u49 Z2511 49),(R Z7047 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3452⟩,⟨⟨(R u15 Z632 15),Z5131,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1762 u100 100),(R (R Z6373 u24 24) u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2706 49),(R Z7259 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3692⟩,⟨⟨(R u15 Z765 15),(R (R Z5472 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z2071 102),(R Z6672 u122 122),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u113 Z2952 113),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4084 u36 36) u76 76) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,Z5662,Z917,Z917⟩,⟨Z2135,(R (R Z6730 u70 70) u122 122),Z2135,Z2135⟩,⟨(R u127 Z3062 127),(R (R (R Z7530 u24 24) u88 88) u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z194,(R (R Z4572 u36 36) u100 100),Z194,Z194⟩,⟨(R Z1179 u88 88),Z5960,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2319,(R (R Z6907 u70 70) u82 82),Z2319,Z2319⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨(R Z484 u26 26),(R Z4914 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1527 90),Z6159,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2541,(R (R Z7093 u24 24) u88 88),Z2541,Z2541⟩,Z3539⟩,⟨⟨Z692,Z5173,Z692,Z692⟩,⟨(R u102 Z1901 102),(R Z6456 u92 92),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2793 102),(R (R Z7311 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4178,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,Z5734,Z969,Z969⟩,⟨Z2152,(R Z6754 u82 82),Z2152,Z2152⟩,⟨(R u127 Z3153 127),(R (R Z7549 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4640,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),Z6011,(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨Z2364,(R (R (R Z6948 u24 24) u70 70) u88 88),Z2364,Z2364⟩,Z3326⟩,⟨⟨(R u79 Z550 79),(R Z4987 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6212 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),Z7165,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3617⟩,⟨⟨(R u15 Z728 15),Z5255,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1977,Z6551,Z1977,Z1977⟩,⟨Z2855,(R (R Z7400 u24 24) u88 88),Z2855,Z2855⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4368,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1020 u82 82) u92 92),(R (R Z5774 u36 36) u100 100),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2193,(R (R Z6793 u24 24) u88 88),Z2193,Z2193⟩,⟨(R Z3225 u122 122),(R Z7646 u92 92),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4733 u76 76),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1399,(R Z6063 u70 70),Z1399,Z1399⟩,⟨Z2465,(R (R Z7015 u70 70) u122 122),Z2465,Z2465⟩,Z3399⟩,⟨⟨Z586,(R Z5041 u76 76),Z586,Z586⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6335 u110 110),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2670 u36 36),(R (R (R Z7208 u24 24) u82 82) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3661⟩,⟨⟨(R u79 Z751 79),Z5294,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2039,(R Z6615 u110 110),Z2039,Z2039⟩,⟨Z2906,(R (R Z7495 u24 24) u88 88),Z2906,Z2906⟩,Z3866⟩⟩,⟨⟨⟨Z141,Z4510,Z141,Z141⟩,⟨(R u22 Z1083 22),Z5838,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2243,Z6857,Z2243,Z2243⟩,⟨(R u127 Z3253 127),(R Z7822 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4855,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1491,Z6112,Z1491,Z1491⟩,⟨(R u49 Z2524 49),(R (R Z7054 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3458⟩,⟨⟨(R u79 Z647 79),Z5140,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1788 u36 36),(R (R Z6382 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2731 113),(R Z7269 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3699⟩,⟨⟨(R u79 Z786 79),Z5601,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2084,(R Z6688 u122 122),Z2084,Z2084⟩,⟨(R u113 Z2958 113),(R (R Z7513 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4106 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,(R (R Z5671 u36 36) u100 100),Z943,Z943⟩,⟨Z2139,Z6738,Z2139,Z2139⟩,⟨(R u124 (R Z3118 u122 122) 124),(R (R (R Z7535 u24 24) u88 88) u110 110),(R u124 (R Z3118 u122 122) 124),(R u124 (R Z3118 u122 122) 124)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4578 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1260 u26 26),(R (R Z5975 u24 24) u88 88),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2343 u110 110),(R (R (R Z6913 u70 70) u82 82) u110 110),(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨(R u90 Z495 90),(R Z4920 u76 76),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1533 90),(R Z6176 u82 82),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2545 49),(R (R Z7117 u92 92) u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3553⟩,⟨⟨Z696,Z5183,Z696,Z696⟩,⟨Z1911,(R Z6472 u92 92),Z1911,Z1911⟩,⟨(R u63 Z2814 63),(R (R (R Z7316 u24 24) u88 88) u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4214 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z974,Z5749,Z974,Z974⟩,⟨Z2156,(R Z6758 u82 82),Z2156,Z2156⟩,⟨(R u127 Z3164 127),(R (R (R Z7553 u24 24) u88 88) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4672,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1357,(R Z6028 u122 122),Z1357,Z1357⟩,⟨(R Z2373 u38 38),(R (R (R Z6952 u24 24) u70 70) u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3352⟩,⟨⟨(R u79 Z557 79),(R Z5006 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1627 u24 24),(R Z6227 u82 82),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2621 113),(R Z7182 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3632⟩,⟨⟨(R u15 Z735 15),Z5264,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2002,Z6571,Z2002,Z2002⟩,⟨Z2880,(R (R Z7406 u24 24) u88 88),Z2880,Z2880⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4438,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1025 22),(R (R Z5779 u36 36) u100 100),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2212,(R (R Z6797 u24 24) u88 88),Z2212,Z2212⟩,⟨(R u63 Z3232 63),(R (R (R Z7684 u92 92) u110 110) u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z397,(R Z4747 u76 76),Z397,Z397⟩,⟨(R (R Z1416 u26 26) u60 60),(R Z6075 u70 70),(R (R Z1416 u26 26) u60 60),(R (R Z1416 u26 26) u60 60)⟩,⟨Z2479,(R (R Z7031 u70 70) u110 110),Z2479,Z2479⟩,Z3418⟩,⟨⟨Z590,(R Z5050 u76 76),Z590,Z590⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 Z2678 124),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3668⟩,⟨⟨(R u79 Z757 79),Z5304,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6631,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2910 u88 88),(R (R (R Z7501 u24 24) u88 88) u92 92),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3879⟩⟩,⟨⟨⟨Z158,Z4526,Z158,Z158⟩,⟨(R u22 Z1094 22),Z5847,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R (R Z2263 u36 36) u60 60),(R Z6873 u122 122),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u127 Z3258 127),(R (R Z7839 u110 110) u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4864 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1499,Z6131,Z1499,Z1499⟩,⟨(R u113 Z2528 113),(R Z7067 u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3488⟩,⟨⟨(R u79 Z658 79),Z5145,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1812 u100 100),(R (R Z6391 u24 24) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2739 113),(R (R Z7279 u82 82) u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3719⟩,⟨⟨(R u79 Z793 79),(R (R Z5611 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2110,(R (R Z6714 u70 70) u82 82),Z2110,Z2110⟩,⟨(R (R Z2989 u26 26) u60 60),(R (R Z7517 u24 24) u88 88),(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4146,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z951,(R (R Z5711 u36 36) u100 100),Z951,Z951⟩,⟨Z2144,Z6742,Z2144,Z2144⟩,⟨(R u124 (R Z3122 u92 92) 124),(R (R Z7540 u24 24) u88 88),(R u124 (R Z3122 u92 92) 124),(R u124 (R Z3122 u92 92) 124)⟩⟩,⟨⟨Z249,(R (R Z4588 u36 36) u100 100),Z249,Z249⟩,⟨(R u90 Z1267 90),Z5991,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2349,(R (R (R Z6918 u24 24) u70 70) u88 88),Z2349,Z2349⟩,(R u127 Z3299 127)⟩,⟨⟨(R u90 Z505 90),(R Z4931 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1542,(R Z6184 u82 82),Z1542,Z1542⟩,⟨(R u49 Z2549 49),Z7137,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3589⟩,⟨⟨(R Z718 u70 70),Z5189,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u102 Z1953 102),Z6523,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u127 Z2837 127),(R Z7335 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4320,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z984,(R (R Z5764 u36 36) u100 100),Z984,Z984⟩,⟨Z2177,(R (R Z6763 u82 82) u122 122),Z2177,Z2177⟩,⟨Z3177,(R (R Z7558 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z344 79),Z4696,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1381,(R (R Z6036 u70 70) u82 82),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6956 u24 24) u70 70) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3376⟩,⟨⟨Z569,(R (R (R Z5013 u36 36) u76 76) u100 100),Z569,Z569⟩,⟨(R (R Z1653 u88 88) u92 92),(R (R Z6240 u24 24) u88 88),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2632 113),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3639⟩,⟨⟨(R u79 Z743 79),(R (R Z5270 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2016,Z6591,Z2016,Z2016⟩,⟨(R Z2884 u24 24),(R (R (R Z7410 u24 24) u88 88) u122 122),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4456,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1065,(R (R Z5785 u36 36) u100 100),Z1065,Z1065⟩,⟨Z2219,(R (R Z6801 u24 24) u88 88),Z2219,Z2219⟩,⟨(R u63 Z3238 63),(R Z7767 u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4761,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1464,(R Z6083 u70 70),Z1464,Z1464⟩,⟨(R Z2503 u110 110),(R (R (R Z7039 u24 24) u82 82) u88 88),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3434⟩,⟨⟨(R u15 Z621 15),Z5120,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1736 u36 36),(R (R Z6364 u24 24) u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u124 Z2688 124),(R Z7254 u82 82),(R u124 Z2688 124),(R u124 Z2688 124)⟩,Z3688⟩,⟨⟨(R u15 Z761 15),(R (R Z5454 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z2059 102),Z6655,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u49 Z2917 49),(R (R (R Z7505 u24 24) u88 88) u92 92),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3885⟩⟩,⟨⟨⟨Z173,Z4550,Z173,Z173⟩,⟨Z1141,Z5859,Z1141,Z1141⟩,⟨(R u124 Z2280 124),(R Z6893 u70 70),(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z449 65),Z4882,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1504,Z6140,Z1504,Z1504⟩,⟨(R u113 Z2532 113),(R (R Z7085 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3496⟩,⟨⟨Z671,(R (R Z5152 u36 36) u100 100),Z671,Z671⟩,⟨Z1871,(R (R Z6395 u24 24) u88 88),Z1871,Z1871⟩,⟨Z2753,(R (R (R Z7289 u82 82) u110 110) u122 122),Z2753,Z2753⟩,Z3729⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5634,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2116,(R (R Z6719 u70 70) u92 92),Z2116,Z2116⟩,⟨(R u63 Z3037 63),(R (R (R Z7521 u24 24) u88 88) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4046,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5656,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2131,(R Z6725 u70 70),Z2131,Z2131⟩,⟨(R u127 Z3056 127),(R (R (R Z7527 u24 24) u88 88) u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4564 u36 36) u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1171,(R (R Z5899 u24 24) u88 88),Z1171,Z1171⟩,⟨Z2304,(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),Z2304,Z2304⟩,(R u63 Z3272 63)⟩,⟨⟨Z472,(R Z4904 u76 76),Z472,Z472⟩,⟨(R u22 Z1515 22),Z6151,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2537 113),(R (R Z7090 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3517⟩,⟨⟨Z689,Z5167,Z689,Z689⟩,⟨Z1897,Z6443,Z1897,Z1897⟩,⟨(R u102 Z2787 102),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4170,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z965,Z5731,Z965,Z965⟩,⟨Z2149,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2149,Z2149⟩,⟨(R u63 Z3140 63),(R (R Z7546 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z300,Z4634,Z300,Z300⟩,⟨(R u90 Z1320 90),Z6000,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2358,(R Z6939 u70 70),Z2358,Z2358⟩,Z3321⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6204 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),Z7158,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3614⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z5244,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u110 110),Z6543,(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R u102 (R Z1974 u70 70) 102) u110 110)⟩,⟨(R u127 Z2849 127),(R Z7361 u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4352,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R Z5770 u36 36) u100 100),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6785,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3212,(R (R (R (R Z7563 u24 24) u88 88) u110 110) u122 122),Z3212,Z3212⟩⟩,⟨⟨Z366,Z4718,Z366,Z366⟩,⟨(R Z1390 u92 92),(R Z6051 u70 70),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6981 u70 70) u92 92) u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3394⟩,⟨⟨Z581,(R (R (R Z5020 u36 36) u76 76) u100 100),Z581,Z581⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6292 u122 122),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2647,(R (R (R Z7205 u24 24) u82 82) u88 88),Z2647,Z2647⟩,Z3647⟩,⟨⟨(R u79 Z748 79),(R (R Z5276 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2029,Z6607,Z2029,Z2029⟩,⟨Z2897,(R (R (R Z7489 u24 24) u88 88) u92 92),Z2897,Z2897⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4498,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1075,Z5828,Z1075,Z1075⟩,⟨Z2240,(R Z6827 u92 92),Z2240,Z2240⟩,⟨(R u127 Z3250 127),(R (R Z7814 u110 110) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4831,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1480,(R (R Z6100 u70 70) u122 122),Z1480,Z1480⟩,⟨(R u49 Z2514 49),(R (R Z7049 u82 82) u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3454⟩,⟨⟨(R u15 Z634 15),Z5134,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1765,(R (R Z6375 u24 24) u88 88),Z1765,Z1765⟩,⟨(R u49 Z2712 49),(R (R Z7261 u82 82) u110 110),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3694⟩,⟨⟨(R u15 Z766 15),Z5499,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z2072 102),(R Z6675 u110 110),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u113 Z2953 113),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4090 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z922,(R (R Z5665 u36 36) u100 100),Z922,Z922⟩,⟨Z2136,(R Z6731 u82 82),Z2136,Z2136⟩,⟨(R u127 Z3063 127),(R (R Z7532 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4574 u36 36) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1180 u88 88),(R Z5963 u82 82),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2338,(R (R Z6909 u70 70) u82 82),Z2338,Z2338⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z485 u26 26),(R Z4916 u76 76),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1529,Z6163,Z1529,Z1529⟩,⟨(R u49 Z2542 49),(R (R (R Z7094 u24 24) u88 88) u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3540⟩,⟨⟨Z693,Z5174,Z693,Z693⟩,⟨(R u102 Z1905 102),(R Z6460 u92 92),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2796 102),(R (R Z7313 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4186,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,Z5737,Z970,Z970⟩,⟨Z2153,(R Z6755 u82 82),Z2153,Z2153⟩,⟨(R u127 Z3154 127),(R (R Z7550 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4646,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122),(R Z6015 u110 110),(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122)⟩,⟨Z2367,(R (R (R Z6949 u24 24) u70 70) u88 88),Z2367,Z2367⟩,Z3327⟩,⟨⟨(R u79 Z551 79),(R Z4990 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6215 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),(R Z7167 u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3618⟩,⟨⟨(R u15 Z730 15),(R (R Z5258 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1978,(R Z6555 u110 110),Z1978,Z1978⟩,⟨Z2859,(R (R Z7401 u24 24) u88 88),Z2859,Z2859⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4424,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z5775 u36 36) u100 100),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2197,(R (R (R Z6794 u24 24) u88 88) u92 92),Z2197,Z2197⟩,⟨(R (R Z3226 u110 110) u122 122),(R (R Z7651 u92 92) u122 122),(R (R Z3226 u110 110) u122 122),(R (R Z3226 u110 110) u122 122)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4740 u76 76),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1400,(R Z6064 u70 70),Z1400,Z1400⟩,⟨Z2476,(R (R Z7023 u70 70) u110 110),Z2476,Z2476⟩,Z3412⟩,⟨⟨Z587,(R Z5046 u76 76),Z587,Z587⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6339,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2671 u36 36) u60 60),(R (R (R Z7209 u24 24) u82 82) u88 88),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,Z3663⟩,⟨⟨(R u79 Z753 79),Z5295,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2040,Z6619,Z2040,Z2040⟩,⟨(R Z2907 u88 88),(R (R (R Z7497 u24 24) u88 88) u110 110),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3868⟩⟩,⟨⟨⟨Z146,(R (R Z4514 u36 36) u100 100),Z146,Z146⟩,⟨(R u22 Z1084 22),Z5842,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2246,(R Z6859 u110 110),Z2246,Z2246⟩,⟨(R u127 Z3254 127),(R Z7827 u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4860 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1494,(R (R Z6114 u24 24) u88 88),Z1494,Z1494⟩,⟨(R u113 Z2525 113),(R Z7056 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3460⟩,⟨⟨(R u79 Z648 79),Z5141,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1789 u36 36),(R (R Z6383 u24 24) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2732 113),(R (R Z7271 u82 82) u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3701⟩,⟨⟨(R u79 Z787 79),Z5604,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2104,Z6703,Z2104,Z2104⟩,⟨(R Z2961 u122 122),(R (R Z7514 u24 24) u88 88),(R Z2961 u122 122),(R Z2961 u122 122)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4110 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z948,Z5699,Z948,Z948⟩,⟨Z2141,Z6739,Z2141,Z2141⟩,⟨(R u124 (R (R Z3119 u92 92) u122 122) 124),(R (R Z7537 u24 24) u88 88),(R u124 (R (R Z3119 u92 92) u122 122) 124),(R u124 (R (R Z3119 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4579 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1262 90),(R (R Z5976 u24 24) u88 88),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2344 u110 110),(R (R Z6914 u70 70) u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R u90 Z502 90),(R Z4926 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1536,(R (R (R Z6178 u24 24) u82 82) u88 88),Z1536,Z1536⟩,⟨(R u49 Z2546 49),Z7131,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3575⟩,⟨⟨Z697,Z5184,Z697,Z697⟩,⟨Z1913,(R Z6488 u92 92),Z1913,Z1913⟩,⟨(R u63 Z2815 63),(R (R Z7317 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4216 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z978,(R (R Z5761 u36 36) u100 100),Z978,Z978⟩,⟨Z2164,(R (R Z6760 u82 82) u110 110),Z2164,Z2164⟩,⟨(R u127 Z3165 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4676,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1361,(R Z6031 u70 70),Z1361,Z1361⟩,⟨(R Z2374 u38 38),(R (R (R Z6953 u24 24) u70 70) u88 88),(R Z2374 u38 38),(R Z2374 u38 38)⟩,Z3357⟩,⟨⟨(R Z562 u76 76),(R Z5008 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1629,(R Z6228 u82 82),Z1629,Z1629⟩,⟨(R u113 Z2622 113),(R (R Z7184 u82 82) u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3633⟩,⟨⟨(R u15 Z739 15),Z5265,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2009,Z6579,Z2009,Z2009⟩,⟨(R Z2881 u24 24),(R (R (R Z7407 u24 24) u88 88) u110 110),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4440,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1049,(R (R Z5780 u36 36) u100 100),Z1049,Z1049⟩,⟨Z2214,(R (R Z6798 u24 24) u88 88),Z2214,Z2214⟩,⟨(R u63 Z3233 63),Z7754,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4757,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R (R Z1418 u26 26) u60 60),(R Z6076 u70 70),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨Z2498,(R (R (R Z7033 u70 70) u110 110) u122 122),Z2498,Z2498⟩,Z3420⟩,⟨⟨Z591,(R Z5053 u76 76),Z591,Z591⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z6356 u24 24) u88 88) u92 92),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2680,(R (R (R Z7213 u24 24) u82 82) u88 88),Z2680,Z2680⟩,Z3670⟩,⟨⟨Z758,Z5307,Z758,Z758⟩,⟨(R (R Z2053 u36 36) u38 38),Z6632,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2911 u88 88),(R (R (R Z7502 u24 24) u88 88) u92 92),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3880⟩⟩,⟨⟨⟨Z162,Z4534,Z162,Z162⟩,⟨(R u22 Z1095 22),Z5849,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2269,Z6876,Z2269,Z2269⟩,⟨(R u127 Z3259 127),(R Z7841 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4865 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1500,Z6132,Z1500,Z1500⟩,⟨(R u113 Z2529 113),(R (R Z7068 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3489⟩,⟨⟨(R u79 Z659 79),(R (R Z5149 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1813 u100 100),(R (R Z6392 u24 24) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2743 113),(R Z7280 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3725⟩,⟨⟨(R u79 Z794 79),(R (R Z5613 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2112,(R Z6715 u70 70),Z2112,Z2112⟩,⟨(R Z2990 u26 26),(R (R (R Z7518 u24 24) u88 88) u110 110),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4150 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z952,(R (R Z5713 u36 36) u100 100),Z952,Z952⟩,⟨Z2145,(R Z6744 u110 110),Z2145,Z2145⟩,⟨(R u124 (R (R Z3123 u92 92) u122 122) 124),(R (R Z7541 u24 24) u88 88),(R u124 (R (R Z3123 u92 92) u122 122) 124),(R u124 (R (R Z3123 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u22 Z250 22),Z4624,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u90 Z1268 90),Z5992,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2351,(R (R Z6920 u70 70) u92 92),Z2351,Z2351⟩,(R u127 Z3300 127)⟩,⟨⟨(R Z507 u76 76),(R Z4933 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u90 Z1545 90),(R Z6195 u82 82),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2550 49),Z7142,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3591⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z5191,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u102 Z1956 102),Z6527,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2840 127),(R Z7337 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4324,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z985,(R (R Z5765 u36 36) u100 100),Z985,Z985⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z6765 u24 24) u88 88),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3189,(R (R Z7559 u24 24) u88 88),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z346 79),Z4698,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1382,(R Z6043 u70 70),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6957 u24 24) u70 70) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3378⟩,⟨⟨Z573,(R (R (R Z5014 u36 36) u76 76) u100 100),Z573,Z573⟩,⟨(R (R Z1654 u88 88) u92 92),Z6255,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2633 113),(R Z7195 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3641⟩,⟨⟨(R u79 Z744 79),(R (R Z5271 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2024,Z6595,Z2024,Z2024⟩,⟨(R Z2885 u24 24),Z7444,(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4470,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1070 u86 86),(R (R Z5787 u36 36) u100 100),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2224,(R (R (R Z6802 u24 24) u88 88) u110 110),Z2224,Z2224⟩,⟨(R u63 Z3244 63),Z7770,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z404 u88 88),Z4764,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1470,(R (R Z6087 u70 70) u110 110),Z1470,Z1470⟩,⟨(R Z2504 u110 110),(R Z7044 u82 82),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3436⟩,⟨⟨(R u15 Z622 15),Z5127,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1737 u38 38),(R (R Z6367 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u124 Z2691 124),(R Z7255 u82 82),(R u124 Z2691 124),(R u124 Z2691 124)⟩,Z3689⟩,⟨⟨(R u15 Z762 15),(R (R Z5466 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z2060 102),(R Z6659 u110 110),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u49 Z2920 49),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3886⟩⟩,⟨⟨⟨Z179,(R (R Z4558 u36 36) u100 100),Z179,Z179⟩,⟨(R Z1151 u24 24),Z5863,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6895 u70 70),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3264⟩,⟨⟨(R u65 Z450 65),Z4885,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u22 Z1508 22),Z6143,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2533 113),(R (R Z7086 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3498⟩,⟨⟨Z676,(R (R Z5153 u36 36) u100 100),Z676,Z676⟩,⟨(R Z1892 u38 38),(R (R (R Z6399 u24 24) u88 88) u122 122),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u22 Z2768 22),(R Z7290 u82 82),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3735⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5637,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2119,(R Z6721 u70 70),Z2119,Z2119⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z7522 u24 24) u88 88),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4048,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5659,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2133,(R (R Z6727 u70 70) u110 110),Z2133,Z2133⟩,⟨(R u127 Z3057 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4568 u36 36) u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1176 u88 88),(R Z5956 u70 70),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2316,(R (R Z6904 u70 70) u82 82),Z2316,Z2316⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z482 u26 26),(R Z4910 u76 76),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1516,Z6152,Z1516,Z1516⟩,⟨(R u113 Z2538 113),(R (R (R Z7091 u24 24) u88 88) u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3536⟩,⟨⟨Z690,Z5168,Z690,Z690⟩,⟨(R u102 Z1899 102),(R Z6448 u122 122),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2790,(R (R Z7309 u24 24) u88 88),Z2790,Z2790⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4174,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z966,Z5732,Z966,Z966⟩,⟨Z2150,(R Z6751 u82 82),Z2150,Z2150⟩,⟨(R u127 Z3151 127),(R (R Z7547 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4636,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122),Z6004,(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122)⟩,⟨Z2360,(R (R Z6945 u70 70) u122 122),Z2360,Z2360⟩,Z3324⟩,⟨⟨(R u15 Z519 15),(R Z4984 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6209 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z7159 u110 110),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,Z3615⟩,⟨⟨(R u15 Z726 15),Z5246,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),Z6547,(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R u127 Z2850 127),(R Z7387 u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4356,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R Z5771 u36 36) u100 100),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2189,Z6787,Z2189,Z2189⟩,⟨Z3218,(R (R Z7564 u24 24) u88 88),Z3218,Z3218⟩⟩,⟨⟨(R Z374 u24 24),Z4720,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1392 u92 92),(R (R Z6056 u70 70) u92 92),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7010 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3395⟩,⟨⟨Z582,(R Z5037 u76 76),Z582,Z582⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6294 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2668 u36 36) u60 60),(R (R (R Z7206 u24 24) u82 82) u88 88),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,Z3649⟩,⟨⟨(R u79 Z749 79),Z5288,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2030,Z6608,Z2030,Z2030⟩,⟨Z2899,(R (R Z7491 u24 24) u88 88),Z2899,Z2899⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4500,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1081 22),Z5834,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2241,Z6842,Z2241,Z2241⟩,⟨(R u127 Z3251 127),(R Z7816 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4849 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1481,(R Z6103 u82 82),Z1481,Z1481⟩,⟨(R u49 Z2515 49),(R Z7050 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3455⟩,⟨⟨(R u79 Z645 79),Z5135,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1786 u36 36),(R (R Z6376 u24 24) u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2719 49),(R Z7266 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3696⟩,⟨⟨(R u15 Z767 15),(R (R Z5588 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2081 u100 100),Z6679,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u113 Z2955 113),(R (R (R (R Z7511 u24 24) u88 88) u92 92) u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4098 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,(R (R Z5668 u36 36) u100 100),Z940,Z940⟩,⟨Z2137,Z6733,Z2137,Z2137⟩,⟨(R u124 Z3105 124),(R (R Z7533 u24 24) u88 88),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4576 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1235,Z5972,Z1235,Z1235⟩,⟨Z2340,(R (R Z6910 u70 70) u82 82),Z2340,Z2340⟩,(R u127 Z3293 127)⟩,⟨⟨(R u90 Z491 90),(R Z4917 u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1530,Z6164,Z1530,Z1530⟩,⟨(R u49 Z2543 49),(R Z7108 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3542⟩,⟨⟨Z694,Z5175,Z694,Z694⟩,⟨(R u102 Z1906 102),(R Z6464 u92 92),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2801 u86 86),(R (R Z7314 u24 24) u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4196,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z972,Z5739,Z972,Z972⟩,⟨Z2154,(R Z6756 u82 82),Z2154,Z2154⟩,⟨(R u127 Z3162 127),(R (R (R Z7551 u24 24) u88 88) u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4648,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1341,Z6023,Z1341,Z1341⟩,⟨(R Z2369 u38 38),(R (R (R Z6950 u24 24) u70 70) u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3328⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6219 u82 82) u110 110),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2608 49),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3619⟩,⟨⟨(R u15 Z731 15),Z5260,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1981,Z6559,Z1981,Z1981⟩,⟨Z2865,(R (R Z7403 u24 24) u88 88),Z2865,Z2865⟩,Z3826⟩⟩,⟨⟨⟨Z88,(R (R Z4430 u36 36) u100 100),Z88,Z88⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R Z5776 u36 36) u100 100),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2198,(R (R Z6795 u24 24) u88 88),Z2198,Z2198⟩,⟨(R (R Z3228 u110 110) u122 122),(R (R Z7669 u92 92) u110 110),(R (R Z3228 u110 110) u122 122),(R (R Z3228 u110 110) u122 122)⟩⟩,⟨⟨(R Z379 u24 24),(R (R (R Z4741 u36 36) u76 76) u100 100),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1402,(R Z6071 u70 70),Z1402,Z1402⟩,⟨Z2477,(R Z7024 u70 70),Z2477,Z2477⟩,Z3415⟩,⟨⟨Z588,(R Z5047 u76 76),Z588,Z588⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6343,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2672 u36 36) u60 60),(R (R (R Z7210 u24 24) u82 82) u88 88),(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,Z3665⟩,⟨⟨(R u79 Z754 79),Z5299,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2050,Z6623,Z2050,Z2050⟩,⟨(R Z2908 u88 88),(R (R Z7499 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3874⟩⟩,⟨⟨⟨Z147,(R (R Z4516 u36 36) u100 100),Z147,Z147⟩,⟨(R u22 Z1086 22),Z5843,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2249,(R Z6865 u110 110),Z2249,Z2249⟩,⟨(R u127 Z3255 127),(R (R Z7829 u110 110) u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4861 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1495,(R (R Z6115 u24 24) u88 88),Z1495,Z1495⟩,⟨(R u113 Z2526 113),Z7058,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3464⟩,⟨⟨(R u79 Z656 79),Z5143,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1808,(R (R (R Z6387 u24 24) u88 88) u110 110),Z1808,Z1808⟩,⟨(R u113 Z2733 113),(R Z7272 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3703⟩,⟨⟨(R u79 Z788 79),Z5607,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2107,(R Z6712 u122 122),Z2107,Z2107⟩,⟨(R (R Z2987 u26 26) u60 60),(R (R Z7515 u24 24) u88 88),(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩,(R (R Z4010 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4132,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z949,(R (R Z5709 u36 36) u100 100),Z949,Z949⟩,⟨Z2142,Z6740,Z2142,Z2142⟩,⟨(R u124 (R (R Z3120 u92 92) u122 122) 124),(R (R (R Z7538 u24 24) u88 88) u122 122),(R u124 (R (R Z3120 u92 92) u122 122) 124),(R u124 (R (R Z3120 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4580 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1264 90),Z5980,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2345 u110 110),(R (R (R Z6916 u70 70) u82 82) u122 122),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨Z503,(R (R (R Z4927 u36 36) u76 76) u100 100),Z503,Z503⟩,⟨(R u90 Z1538 90),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2547 49),Z7132,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3582⟩,⟨⟨Z703,Z5186,Z703,Z703⟩,⟨Z1923,(R (R Z6492 u92 92) u122 122),Z1923,Z1923⟩,⟨(R u63 Z2826 63),(R (R Z7318 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4224,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z979,(R (R Z5762 u36 36) u100 100),Z979,Z979⟩,⟨Z2166,(R Z6761 u82 82),Z2166,Z2166⟩,⟨(R u127 Z3166 127),(R (R (R Z7556 u24 24) u88 88) u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4680,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1364,(R Z6032 u70 70),Z1364,Z1364⟩,⟨Z2401,(R (R (R Z6954 u24 24) u70 70) u88 88),Z2401,Z2401⟩,Z3359⟩,⟨⟨Z567,(R Z5009 u76 76),Z567,Z567⟩,⟨(R Z1630 u24 24),(R (R Z6232 u82 82) u122 122),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2623 113),(R Z7186 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3635⟩,⟨⟨(R u15 Z741 15),Z5267,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2010,Z6580,Z2010,Z2010⟩,⟨(R Z2882 u24 24),(R (R Z7408 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4446,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1063,(R (R Z5782 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2217,(R (R Z6799 u24 24) u88 88),Z2217,Z2217⟩,⟨(R u63 Z3234 63),(R Z7763 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z401 u70 70),(R (R Z4758 u36 36) u100 100),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R (R Z1420 u26 26) u60 60),(R Z6079 u70 70),(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨(R Z2501 u110 110),(R (R Z7035 u70 70) u122 122),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3432⟩,⟨⟨Z618,(R Z5055 u76 76),Z618,Z618⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6358 u24 24) u88 88),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u124 Z2682 124),(R (R (R (R Z7214 u24 24) u82 82) u88 88) u122 122),(R u124 Z2682 124),(R u124 Z2682 124)⟩,Z3680⟩,⟨⟨(R u15 Z759 15),Z5311,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6635,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2912,(R (R (R Z7503 u24 24) u88 88) u92 92),Z2912,Z2912⟩,Z3881⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4538,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u22 Z1096 22),Z5853,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u124 Z2271 124),(R (R Z6884 u70 70) u82 82),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u127 Z3260 127),(R (R Z7850 u110 110) u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4867 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u22 Z1502 22),Z6136,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2530 113),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3493⟩,⟨⟨(R u79 Z660 79),(R (R Z5150 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1814 u100 100),(R (R Z6393 u24 24) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2744 113),(R (R Z7282 u82 82) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3726⟩,⟨⟨(R Z810 u76 76),(R (R Z5614 u36 36) u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2113,(R (R (R Z6717 u24 24) u70 70) u88 88),Z2113,Z2113⟩,⟨(R (R Z2991 u26 26) u60 60),(R (R Z7519 u24 24) u88 88),(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4152 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z960,(R (R Z5714 u36 36) u100 100),Z960,Z960⟩,⟨Z2146,Z6746,Z2146,Z2146⟩,⟨Z3124,(R (R (R Z7542 u24 24) u88 88) u110 110),Z3124,Z3124⟩⟩,⟨⟨Z258,Z4626,Z258,Z258⟩,⟨(R u90 Z1271 90),Z5995,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2352,(R (R Z6931 u70 70) u122 122),Z2352,Z2352⟩,Z3317⟩,⟨⟨Z512,(R Z4934 u76 76),Z512,Z512⟩,⟨(R Z1550 u86 86),(R Z6196 u82 82),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2551 49),Z7149,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3594⟩,⟨⟨(R Z720 u110 110),(R (R Z5237 u36 36) u100 100),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u102 Z1962 102),Z6535,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u127 Z2841 127),(R (R Z7339 u92 92) u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4330 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z986,(R (R Z5767 u36 36) u100 100),Z986,Z986⟩,⟨(R (R Z2185 u110 110) u122 122),Z6777,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3194,(R (R (R Z7560 u24 24) u88 88) u122 122),Z3194,Z3194⟩⟩,⟨⟨Z353,Z4706,Z353,Z353⟩,⟨Z1387,(R Z6044 u70 70),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R (R Z6958 u24 24) u70 70) u88 88) u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3380⟩,⟨⟨Z577,(R (R (R Z5015 u36 36) u76 76) u100 100),Z577,Z577⟩,⟨(R Z1656 u88 88),Z6256,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2634 113),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3642⟩,⟨⟨(R u79 Z745 79),(R (R Z5272 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2025,(R Z6600 u122 122),Z2025,Z2025⟩,⟨Z2886,Z7455,Z2886,Z2886⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4474 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1071 u86 86),Z5819,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2236,(R (R Z6803 u24 24) u88 88),Z2236,Z2236⟩,⟨(R u63 Z3247 63),(R Z7804 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4765,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1471,(R Z6091 u70 70),Z1471,Z1471⟩,⟨Z2505,(R Z7045 u82 82),Z2505,Z2505⟩,Z3437⟩,⟨⟨(R u15 Z630 15),(R (R Z5128 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u102 Z1755 102),(R (R Z6371 u24 24) u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2696 u100 100),(R (R Z7256 u82 82) u122 122),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3690⟩,⟨⟨(R u15 Z763 15),(R (R Z5469 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2065,Z6667,Z2065,Z2065⟩,⟨(R u49 Z2921 49),(R (R (R Z7507 u24 24) u88 88) u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R Z3934 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4560 u36 36) u100 100),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1153 u24 24),Z5865,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2295,(R (R Z6897 u70 70) u110 110),Z2295,Z2295⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z452 65),Z4886,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u22 Z1509 22),Z6144,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2534 113),(R (R Z7087 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3503⟩,⟨⟨Z678,(R (R Z5154 u36 36) u100 100),Z678,Z678⟩,⟨(R Z1893 u38 38),(R Z6404 u92 92),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2774 u38 38),(R (R Z7291 u82 82) u122 122),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3738⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5644,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2121,(R Z6722 u70 70),Z2121,Z2121⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z7524 u24 24) u88 88),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4078 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z888 u26 26),Z5660,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2134,(R Z6728 u70 70),Z2134,Z2134⟩,⟨(R u127 Z3061 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4570 u36 36) u100 100),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1177 u88 88),Z5959,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2318,(R (R (R Z6905 u70 70) u82 82) u92 92),Z2318,Z2318⟩,(R u63 Z3274 63)⟩,⟨⟨(R Z483 u26 26),(R (R (R Z4911 u36 36) u76 76) u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u22 Z1520 22),(R Z6155 u110 110),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2540 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3538⟩,⟨⟨Z691,Z5169,Z691,Z691⟩,⟨(R u102 Z1900 102),(R Z6455 u92 92),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2791 102),(R (R Z7310 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4176,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z967,Z5733,Z967,Z967⟩,⟨Z2151,(R (R Z6752 u82 82) u92 92),Z2151,Z2151⟩,⟨(R u127 Z3152 127),(R (R (R Z7548 u24 24) u88 88) u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4638,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122),Z6008,(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122),(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122)⟩,⟨Z2361,(R (R (R (R Z6947 u24 24) u70 70) u88 88) u92 92),Z2361,Z2361⟩,Z3325⟩,⟨⟨(R u15 Z531 15),(R Z4985 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6211 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,Z7160,Z2594,Z2594⟩,Z3616⟩,⟨⟨(R u15 Z727 15),(R (R Z5248 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u110 110),Z6548,(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R u102 (R Z1976 u70 70) 102) u110 110)⟩,⟨(R u127 Z2852 127),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4360,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5773 u36 36) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2191,(R Z6789 u110 110),Z2191,Z2191⟩,⟨(R (R Z3224 u110 110) u122 122),(R (R (R Z7566 u24 24) u88 88) u122 122),(R (R Z3224 u110 110) u122 122),(R (R Z3224 u110 110) u122 122)⟩⟩,⟨⟨(R Z376 u24 24),Z4726,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1393,(R Z6059 u70 70),Z1393,Z1393⟩,⟨Z2454,(R (R Z7012 u70 70) u110 110),Z2454,Z2454⟩,Z3397⟩,⟨⟨Z585,(R Z5038 u76 76),Z585,Z585⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6304 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2669 u60 60),(R (R (R Z7207 u24 24) u82 82) u88 88),(R Z2669 u60 60),(R Z2669 u60 60)⟩,Z3651⟩,⟨⟨(R u79 Z750 79),Z5292,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2038,Z6611,Z2038,Z2038⟩,⟨Z2902,(R (R Z7494 u24 24) u88 88),Z2902,Z2902⟩,Z3861⟩⟩,⟨⟨⟨Z139,Z4502,Z139,Z139⟩,⟨(R u22 Z1082 22),Z5836,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2242,(R Z6847 u122 122),Z2242,Z2242⟩,⟨(R u127 Z3252 127),(R Z7819 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4852,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1482,(R Z6104 u82 82),Z1482,Z1482⟩,⟨(R u49 Z2518 49),(R (R Z7052 u82 82) u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3456⟩,⟨⟨(R u79 Z646 79),(R (R Z5138 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1787 u36 36),(R (R Z6379 u24 24) u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2727 113),(R (R Z7268 u82 82) u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3697⟩,⟨⟨(R u15 Z768 15),(R (R Z5598 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2083,Z6684,Z2083,Z2083⟩,⟨(R u113 Z2956 113),(R (R Z7512 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4100 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R (R Z5669 u36 36) u100 100),Z941,Z941⟩,⟨Z2138,(R (R Z6734 u24 24) u88 88),Z2138,Z2138⟩,⟨(R u124 Z3114 124),(R (R Z7534 u24 24) u88 88),(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4577 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1259 u26 26),(R (R Z5973 u24 24) u88 88),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2342 u110 110),(R (R Z6911 u70 70) u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u127 Z3294 127)⟩,⟨⟨Z492,(R Z4918 u76 76),Z492,Z492⟩,⟨(R u90 Z1532 90),(R Z6168 u122 122),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2544 49),(R Z7112 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3543⟩,⟨⟨Z695,Z5177,Z695,Z695⟩,⟨(R u102 Z1907 102),(R Z6468 u92 92),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2806,(R (R Z7315 u24 24) u88 88),Z2806,Z2806⟩,Z3759⟩⟩,⟨⟨⟨Z35,Z4210,Z35,Z35⟩,⟨Z973,Z5743,Z973,Z973⟩,⟨Z2155,(R Z6757 u82 82),Z2155,Z2155⟩,⟨(R u127 Z3163 127),(R (R Z7552 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4652,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1343,Z6024,Z1343,Z1343⟩,⟨(R Z2370 u38 38),(R (R (R Z6951 u24 24) u70 70) u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3351⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1606,(R Z6223 u82 82),Z1606,Z1606⟩,⟨(R u49 Z2610 49),(R Z7180 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3620⟩,⟨⟨(R u15 Z732 15),Z5261,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2001,(R Z6568 u122 122),Z2001,Z2001⟩,⟨Z2871,(R (R Z7404 u24 24) u88 88),Z2871,Z2871⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4432 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,(R (R Z5778 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2211,(R (R Z6796 u24 24) u88 88),Z2211,Z2211⟩,⟨(R (R Z3229 u110 110) u122 122),(R (R Z7677 u92 92) u122 122),(R (R Z3229 u110 110) u122 122),(R (R Z3229 u110 110) u122 122)⟩⟩,⟨⟨Z386,(R Z4744 u76 76),Z386,Z386⟩,⟨Z1411,(R Z6072 u70 70),Z1411,Z1411⟩,⟨Z2478,(R (R Z7026 u70 70) u122 122),Z2478,Z2478⟩,Z3417⟩,⟨⟨Z589,(R Z5048 u76 76),Z589,Z589⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6344,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2673 u36 36) u60 60),(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,Z3666⟩,⟨⟨(R u79 Z755 79),Z5300,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6624,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2909 u88 88),(R (R (R Z7500 u24 24) u88 88) u122 122),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3875⟩⟩,⟨⟨⟨Z152,Z4522,Z152,Z152⟩,⟨(R u22 Z1093 22),Z5846,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2255,(R Z6870 u110 110),Z2255,Z2255⟩,⟨(R u127 Z3257 127),(R Z7837 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4863 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1496,Z6120,Z1496,Z1496⟩,⟨(R u113 Z2527 113),Z7062,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3465⟩,⟨⟨(R u79 Z657 79),Z5144,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1809,(R (R (R Z6388 u24 24) u88 88) u110 110),Z1809,Z1809⟩,⟨(R u113 Z2738 113),(R (R Z7274 u82 82) u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3704⟩,⟨⟨(R u79 Z792 79),(R (R Z5609 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2108,(R Z6713 u70 70),Z2108,Z2108⟩,⟨(R (R Z2988 u26 26) u60 60),(R (R Z7516 u24 24) u88 88),(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩,(R (R Z4012 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4142,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z950,(R (R Z5710 u36 36) u100 100),Z950,Z950⟩,⟨Z2143,Z6741,Z2143,Z2143⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),(R (R Z7539 u24 24) u88 88),(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4586 u36 36) u100 100),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u90 Z1265 90),(R Z5982 u92 92),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2347,(R Z6917 u70 70),Z2347,Z2347⟩,(R u127 Z3298 127)⟩,⟨⟨(R u90 Z504 90),(R Z4930 u76 76),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1539 90),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2548 49),(R Z7133 u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3585⟩,⟨⟨Z709,Z5187,Z709,Z709⟩,⟨(R u102 Z1951 102),Z6496,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z2834 127),(R (R (R Z7319 u24 24) u88 88) u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4238,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,(R (R Z5763 u36 36) u100 100),Z980,Z980⟩,⟨Z2171,(R Z6762 u82 82),Z2171,Z2171⟩,⟨Z3175,(R (R (R Z7557 u24 24) u88 88) u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z343 79),Z4694,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1367,(R (R Z6035 u70 70) u82 82),Z1367,Z1367⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R (R Z6955 u24 24) u70 70) u88 88) u110 110),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3375⟩,⟨⟨Z568,(R Z5011 u76 76),Z568,Z568⟩,⟨(R Z1631 u24 24),(R (R Z6238 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2624 113),(R (R Z7187 u82 82) u122 122),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3637⟩,⟨⟨(R u79 Z742 79),(R (R Z5269 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2015,(R Z6587 u110 110),Z2015,Z2015⟩,⟨(R Z2883 u24 24),(R (R Z7409 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4452,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1064,(R (R Z5783 u36 36) u100 100),Z1064,Z1064⟩,⟨Z2218,(R (R Z6800 u24 24) u88 88),Z2218,Z2218⟩,⟨(R u63 Z3235 63),Z7766,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4760,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1447,(R Z6080 u70 70),Z1447,Z1447⟩,⟨(R Z2502 u110 110),(R Z7038 u82 82),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3433⟩,⟨⟨(R u15 Z619 15),(R (R Z5063 u36 36) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6363 u24 24) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u124 Z2684 124),(R (R Z7236 u82 82) u92 92),(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3686⟩,⟨⟨(R u15 Z760 15),Z5435,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z2058 102),(R Z6639 u110 110),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u49 Z2914 49),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3884⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4542,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1129,Z5854,Z1129,Z1129⟩,⟨(R u124 Z2274 124),(R (R (R Z6887 u24 24) u70 70) u88 88),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z447 65),Z4876,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1503,Z6139,Z1503,Z1503⟩,⟨(R u113 Z2531 113),(R (R Z7084 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3495⟩,⟨⟨Z669,(R (R Z5151 u36 36) u100 100),Z669,Z669⟩,⟨(R Z1815 u100 100),(R (R Z6394 u24 24) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2745 113),(R (R Z7287 u82 82) u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3727⟩,⟨⟨Z811,(R (R Z5616 u36 36) u100 100),Z811,Z811⟩,⟨Z2115,(R Z6718 u70 70),Z2115,Z2115⟩,⟨Z3018,(R (R Z7520 u24 24) u88 88),Z3018,Z3018⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4158,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z961,(R (R Z5716 u36 36) u100 100),Z961,Z961⟩,⟨Z2147,(R Z6747 u122 122),Z2147,Z2147⟩,⟨(R u63 Z3127 63),(R (R Z7544 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u22 Z261 22),Z4628,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1280,Z5996,Z1280,Z1280⟩,⟨Z2354,(R (R (R Z6932 u24 24) u70 70) u88 88),Z2354,Z2354⟩,Z3318⟩,⟨⟨(R u15 Z513 15),(R Z4936 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6199 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2568 113),(R Z7154 u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3595⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z5240,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u110 110),Z6536,(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110)⟩,⟨(R u127 Z2846 127),(R Z7341 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4332 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z990,(R (R Z5768 u36 36) u100 100),Z990,Z990⟩,⟨(R Z2186 u122 122),(R (R Z6779 u24 24) u88 88),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3197,(R (R (R Z7561 u24 24) u88 88) u110 110),Z3197,Z3197⟩⟩,⟨⟨Z354,Z4708,Z354,Z354⟩,⟨(R Z1388 u92 92),(R (R (R Z6046 u24 24) u70 70) u88 88),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6976 u70 70) u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3392⟩,⟨⟨Z579,(R (R (R Z5017 u36 36) u76 76) u100 100),Z579,Z579⟩,⟨(R (R Z1657 u88 88) u92 92),Z6260,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2635 113),(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3644⟩,⟨⟨(R u79 Z746 79),(R (R Z5273 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2027,Z6603,Z2027,Z2027⟩,⟨Z2891,(R Z7460 u122 122),Z2891,Z2891⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4476 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1072 u86 86),Z5820,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2237,(R (R Z6804 u24 24) u88 88),Z2237,Z2237⟩,⟨(R u127 Z3248 127),Z7805,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z406,(R (R Z4774 u36 36) u100 100),Z406,Z406⟩,⟨Z1478,(R Z6095 u70 70),Z1478,Z1478⟩,⟨(R u49 Z2509 49),(R Z7046 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3451⟩,⟨⟨(R u15 Z631 15),Z5130,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u102 Z1756 102),(R (R Z6372 u24 24) u88 88),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2700,(R Z7257 u82 82),Z2700,Z2700⟩,Z3691⟩,⟨⟨(R u15 Z764 15),(R (R Z5470 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z2070 102),Z6668,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u49 Z2932 49),(R (R (R (R Z7508 u24 24) u88 88) u92 92) u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4561 u36 36) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1154 u24 24),Z5867,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2300,(R Z6898 u70 70),Z2300,Z2300⟩,(R u63 Z3267 63)⟩,⟨⟨Z459,Z4900,Z459,Z459⟩,⟨Z1510,Z6147,Z1510,Z1510⟩,⟨(R u113 Z2535 113),(R (R Z7088 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3505⟩,⟨⟨Z680,(R (R Z5156 u36 36) u100 100),Z680,Z680⟩,⟨(R Z1894 u38 38),Z6412,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2781,(R (R Z7293 u24 24) u88 88),Z2781,Z2781⟩,Z3739⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5653 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2125,(R Z6723 u70 70),Z2125,Z2125⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z7525 u24 24) u88 88),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,Z4038⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24319 ok24319)
