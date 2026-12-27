import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s33992 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3506479) (lf 155655) (lf 155655)) (node (lf 15100813469) (lf 95669054717996) (lf 15100813469) (lf 15100813469)) (node (lf 128657491845258) (lf 1004418177973239864) (lf 128657491845258) (lf 128657491845258)) (node (lf 136904835915945) (lf 7674737338654227218470) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 95118293049477) (lf 3539297) (lf 95118293049477) (lf 95118293049477)) (node (lf 127555698237606) (lf 1490998) (lf 127555698237606) (lf 127555698237606)) (node (lf 12470512451469814947858) (lf 6051198665889813790732) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16175186128) (lf 115455969345584) (lf 16175186128) (lf 16175186128))) (node (node (lf 1243039678521868309) (lf 94567664025616) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 62125695688749) (lf 8043744299713359953998) (lf 62125695688749) (lf 62125695688749)) (node (lf 1794139) (lf 6789140490831622602772) (lf 1794139) (lf 1794139)) (lf 16712130793)) (node (node (lf 1286173) (lf 94568469331996) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 1004400584444756004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 9002776810074652622884) (lf 1843297) (lf 1843297)) (lf 137455464202462))) (node (node (node (lf 188423) (lf 3211577) (lf 188423) (lf 188423)) (node (lf 94569275629700) (lf 9297978762848117375020) (lf 94569275629700) (lf 94569275629700)) (node (lf 892941) (lf 1004413780866187334) (lf 892941) (lf 892941)) (node (lf 16040943819) (lf 909820588183650346) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956871) (lf 3506545) (lf 9731956871) (lf 9731956871)) (node (lf 1053937981860438154) (lf 1687630) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1089990970954113170) (lf 747674507178983436) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16846315699) (lf 8560226100085774745656) (lf 16846315699) (lf 16846315699))) (node (node (lf 1677910023) (lf 138548129792016) (lf 1677910023) (lf 1677910023)) (node (lf 1378164162030911539) (lf 1004392886252634124) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 8191345281055680184474) (lf 846758097833033748) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 16980599027)) (node (node (lf 121506572230805) (lf 138548935098396) (lf 121506572230805) (lf 121506572230805)) (node (lf 1126002723126591642) (lf 1098968476817285156) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892581) (lf 9002839860469435924516) (lf 1892581) (lf 1892581)) (lf 3178761))) (node (node (node (lf 145138219352070) (lf 3211591) (lf 145138219352070) (lf 145138219352070)) (node (lf 127004935774343) (lf 9298113870836938735660) (lf 127004935774343) (lf 127004935774343)) (node (lf 8191291231262545068174) (lf 1004423676739420234) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584210991) (lf 1044928579286925354) (lf 7584210991) (lf 7584210991))) (node (node (lf 114908697059469) (lf 3416479) (lf 114908697059469) (lf 114908697059469)) (node (lf 59926672416805) (lf 138552693194836) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832803989) (lf 76973062094860) (lf 14832803989) (lf 14832803989)) (node (lf 1135043461982863588) (lf 1098981670956924988) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3825410071) (lf 94568200896536) (lf 3825410071) (lf 3825410071)) (node (lf 101717107957927) (lf 990868890211549196) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321693) (lf 846758101054357524) (lf 6510321693) (lf 6510321693)) (lf 68726792364093)) (node (node (lf 8117414157133615939732) (lf 9150359772062875484200) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516151) (lf 1099000915765919782) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 8560226089090658467876) (lf 7852564517) (lf 7852564517)) (lf 3490073))) (node (node (node (lf 13624369291) (lf 3424599) (lf 13624369291) (lf 13624369291)) (node (lf 3288670245) (lf 131953073193006) (lf 3288670245) (lf 3288670245)) (node (lf 123709085573265) (lf 1004423677276291154) (lf 123709085573265) (lf 123709085573265)) (node (lf 70926084186217) (lf 1098981670956531760) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12013707411) (lf 6420169578360718196752) (lf 12013707411) (lf 12013707411)) (node (lf 1433647) (lf 131955220676686) (lf 1433647) (lf 1433647)) (node (lf 15101255893) (lf 8560199054298754662412) (lf 15101255893) (lf 15101255893)) (node (lf 16577880247) (lf 1098989367538319434) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959660571) (lf 116558433779736) (lf 3959660571) (lf 3959660571)) (node (lf 11511308765289750265880) (lf 1004403881905946644) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 139103053717661) (lf 6272640672762163413028) (lf 139103053717661) (lf 139103053717661)) (lf 1056879)) (node (node (lf 1269903) (lf 100066832859176) (lf 1269903) (lf 1269903)) (node (lf 118211393151111) (lf 7248273456) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911047) (lf 828753594659766310) (lf 16040911047) (lf 16040911047)) (lf 3309861)))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 1138821) (lf 1138821)) (node (lf 1319057) (lf 9297942734051098345516) (lf 1319057) (lf 1319057)) (node (lf 761931) (lf 122607895412792) (lf 761931) (lf 761931)) (node (lf 136905372803241) (lf 909818391442309158) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 774704907479523466) (lf 3309923) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 10994736881380318609451) (lf 119858981978166) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 133605092925651) (lf 9002677717688710758412) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679251) (lf 1098999263142838320) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321931657349) (lf 95667175669776) (lf 86321931657349) (lf 86321931657349)) (node (lf 26941055115281) (lf 9298140911126400680014) (lf 26941055115281) (lf 26941055115281)) (node (lf 104576584825608357357895706) (lf 8560027921910960783380) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 136905641238713)) (node (node (lf 51129505521685) (lf 95667980976156) (lf 51129505521685) (lf 51129505521685)) (node (lf 103916399648923) (lf 1004411579561197604) (lf 103916399648923) (lf 103916399648923)) (node (lf 106390194929471084095471648) (lf 891802890870849572) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 8658034801))) (node (node (node (lf 4765048839) (lf 3440955) (lf 4765048839) (lf 4765048839)) (node (lf 125355869642884) (lf 113261241024556) (lf 125355869642884) (lf 125355869642884)) (node (lf 100949364644900102929465358) (lf 990900776048754758) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15772246187) (lf 93465736511530) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706443) (lf 3309941) (lf 13892706443) (lf 13892706443)) (node (lf 26941055131685) (lf 1835104) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704933397) (lf 8560036924712169029644) (lf 5704933397) (lf 5704933397)) (node (lf 68727597867109) (lf 990893080339775544) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10268893331) (lf 117657408552976) (lf 10268893331) (lf 10268893331)) (node (lf 133603213631667) (lf 801717705861644300) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810525) (lf 990873288056373268) (lf 1810525) (lf 1810525)) (lf 16846315739)) (node (node (lf 88521223348365) (lf 123155772080156) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570860061) (lf 1004403883113906214) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 846766897147379748) (lf 1990887) (lf 1990887)) (lf 3326217))) (node (node (node (lf 2885787659) (lf 3359055) (lf 2885787659) (lf 2885787659)) (node (lf 819750800968704134) (lf 8855446056262632734764) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1712209) (lf 122609103372362) (lf 1712209) (lf 1712209)) (node (lf 16175194347) (lf 97863783039024) (lf 16175194347) (lf 16175194347))) (node (node (lf 936836693155233932) (lf 3359103) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 33538124849165) (lf 123159932829786) (lf 33538124849165) (lf 33538124849165)) (node (lf 1761367) (lf 7453313345080875483148) (lf 1761367) (lf 1761367)) (node (lf 1135043461982748884) (lf 990900776921169990) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10330428900450345598996) (lf 100065759117336) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 135802102669479) (lf 76973062479884) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718556701) (lf 909808495837659156) (lf 68725718556701) (lf 68725718556701)) (lf 114852675792889672121417788)) (node (node (lf 778273) (lf 8855220874082240544808) (lf 778273) (lf 778273)) (node (lf 1540280) (lf 122606955888682) (lf 1540280) (lf 1540280)) (node (lf 16443547813) (lf 945846088949710884) (lf 16443547813) (lf 16443547813)) (lf 3440925))) (node (node (node (lf 24740957888523) (lf 3391835) (lf 24740957888523) (lf 24740957888523)) (node (lf 7046766629) (lf 117659421818926) (lf 7046766629) (lf 7046766629)) (node (lf 123159329751184) (lf 1098993765584724050) (lf 123159329751184) (lf 123159329751184)) (node (lf 62129722499121) (lf 108858899480624) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013756563) (lf 6420223621556246741008) (lf 12013756563) (lf 12013756563)) (node (lf 91277957943850287122137102) (lf 131955623329876) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15101255833) (lf 8117504218126684389388) (lf 15101255833) (lf 15101255833)) (node (lf 9150697582724241866934) (lf 9003002014245277368400) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6107389979) (lf 131951596797976) (lf 6107389979) (lf 6107389979)) (node (lf 101717107875993) (lf 1004413777510744084) (lf 101717107875993) (lf 101717107875993)) (node (lf 1135030266232520860) (lf 7674593222366639472676) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 1007711)) (node (node (lf 1826959) (lf 117659019165736) (lf 1826959) (lf 1826959)) (node (lf 126458200121478) (lf 134155384815664) (lf 126458200121478) (lf 126458200121478)) (node (lf 15503777959) (lf 936839987327270950) (lf 15503777959) (lf 15503777959)) (lf 3227943)))) (node (node (node (node (lf 1204363) (lf 3277107) (lf 1204363) (lf 1204363)) (node (lf 160531650773029) (lf 113261241024556) (lf 160531650773029) (lf 160531650773029)) (node (lf 6241738765) (lf 1004411581171810364) (lf 6241738765) (lf 6241738765)) (node (lf 1117020816129425576) (lf 8560280133385698639910) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1140973579) (lf 3309929) (lf 1140973579) (lf 1140973579)) (node (lf 96218878664843) (lf 1523770) (lf 96218878664843) (lf 96218878664843)) (node (lf 133605361377491) (lf 6789140486433576091660) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 846774593728774194) (lf 7718199347) (lf 7718199347))) (node (node (lf 702645114753925252) (lf 102264245534736) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11215841098488869093392) (lf 9298240000213807661152) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 138003542139083) (lf 6789149498030877360148) (lf 138003542139083) (lf 138003542139083)) (lf 2056315)) (node (node (lf 51131384569869) (lf 102265050841116) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001394393243) (lf 1004417077119418404) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890896033) (lf 990882084149395492) (lf 123709890896033) (lf 123709890896033)) (lf 3187075))) (node (node (node (lf 13355901063) (lf 3547567) (lf 13355901063) (lf 13355901063)) (node (lf 56628540203047) (lf 123156845821996) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912858300559) (lf 122608834936902) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389533805) (lf 7453331375972059414570) (lf 8389533805) (lf 8389533805))) (node (node (lf 7600842263877932630150) (lf 3424633) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538124898341) (lf 116562057658446) (lf 33538124898341) (lf 33538124898341)) (node (lf 7852433429) (lf 6936741460621285212172) (lf 7852433429) (lf 7852433429)) (node (lf 13724936103172250566740) (lf 891816087560699964) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12282159251) (lf 138548129792016) (lf 12282159251) (lf 12282159251)) (node (lf 133053390676114) (lf 1004406080392364044) (lf 133053390676114) (lf 133053390676114)) (node (lf 6241869909) (lf 7305739396888977145876) (lf 6241869909) (lf 6241869909)) (lf 16846119099)) (node (node (lf 121506840682637) (lf 9298113862040845713436) (lf 121506840682637) (lf 121506840682637)) (node (lf 16980091067) (lf 1004417077253636134) (lf 16980091067) (lf 16980091067)) (node (lf 7315726437) (lf 9002902910864219226148) (lf 7315726437) (lf 7315726437)) (lf 3522833))) (node (node (node (lf 5033517067) (lf 3539279) (lf 5033517067) (lf 5033517067)) (node (lf 1035927981531652230) (lf 100067235512366) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62128917192783) (lf 1004418179583852624) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943823) (lf 990893079265738800) (lf 16040943823) (lf 16040943823))) (node (node (lf 1543675923) (lf 3506559) (lf 1543675923) (lf 1543675923)) (node (lf 103915460059301) (lf 138553498501216) (lf 103915460059301) (lf 103915460059301)) (node (lf 14430134471) (lf 828739304498331660) (lf 14430134471) (lf 14430134471)) (node (lf 8121147479) (lf 8560226109981379395658) (lf 8121147479) (lf 8121147479))) (node (node (lf 101715631349909) (lf 116558433779736) (lf 101715631349909) (lf 101715631349909)) (node (lf 1107986675685179542) (lf 738671709124853780) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 139103322218715) (lf 8117513229723985657876) (lf 139103322218715) (lf 139103322218715)) (lf 139105067049149)) (node (node (lf 778263) (lf 113260972589096) (lf 778263) (lf 778263)) (node (lf 21744091220) (lf 122609103093808) (lf 21744091220) (lf 21744091220)) (node (lf 7986815079) (lf 1044925280752042020) (lf 7986815079) (lf 7986815079)) (lf 3440927))) (node (node (node (lf 3020136461) (lf 3342685) (lf 3020136461) (lf 3020136461)) (node (lf 89464347826477860678582308) (lf 136351119769646) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 131956429430928) (lf 122610311331932) (lf 131956429430928) (lf 131956429430928)) (node (lf 111225898279995991999184976) (lf 111057922768944) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1220629) (lf 7822176171160722800656) (lf 1220629) (lf 1220629)) (node (lf 131403384971407) (lf 123159664394326) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711852185) (lf 990868891083964428) (lf 16711852185) (lf 16711852185)) (node (lf 13872528070710259515496) (lf 9003002015344788996178) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12550643867) (lf 6346436651858344083484) (lf 12550643867) (lf 12550643867)) (node (lf 16711622825) (lf 990873288258060308) (lf 16711622825) (lf 16711622825)) (node (lf 794719) (lf 9002758795676143108132) (lf 794719) (lf 794719)) (lf 909375)) (node (node (lf 2214830097) (lf 136350717116456) (lf 2214830097) (lf 2214830097)) (node (lf 7181295691) (lf 1004417078058942514) (lf 7181295691) (lf 7181295691)) (node (lf 66527500754985) (lf 91266713255974) (lf 66527500754985) (lf 66527500754985)) (lf 3506473)))) (node (node (node (node (lf 11074183301) (lf 3408183) (lf 11074183301) (lf 11074183301)) (node (lf 160535408902181) (lf 131952938975276) (lf 160535408902181) (lf 160535408902181)) (node (lf 663565) (lf 103361341284412) (lf 663565) (lf 663565)) (node (lf 7449976939) (lf 1098969576329019430) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301723147) (lf 3375473) (lf 5301723147) (lf 5301723147)) (node (lf 129204227498123) (lf 119859250413626) (lf 129204227498123) (lf 129204227498123)) (node (lf 1089990970954121427) (lf 8117306059743079727116) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16443662515) (lf 7674755362948341383224) (lf 16443662515) (lf 16443662515))) (node (node (lf 954848892909928580) (lf 117657408552976) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11216124826914660876304) (lf 122608834625599) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 120410684874907) (lf 765693303735009300) (lf 120410684874907) (lf 120410684874907)) (lf 8389615675)) (node (node (lf 85837127663781805736280076) (lf 117658213859356) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 846779546229620890) (lf 1004423674189283364) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 942181) (lf 7674674287159932289060) (lf 942181) (lf 942181)) (lf 3285391))) (node (node (node (lf 2751602695) (lf 3260741) (lf 2751602695) (lf 2751602695)) (node (lf 96218610196615) (lf 8265069181109560524844) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405532717255) (lf 1004417079669555274) (lf 131405532717255) (lf 131405532717255)) (node (lf 110016824881924623630630956) (lf 891806191956049962) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5435957261) (lf 3187075) (lf 5435957261) (lf 5435957261)) (node (lf 59927477723179) (lf 131955220676686) (lf 59927477723179) (lf 59927477723179)) (node (lf 134705007206611) (lf 909804095509233676) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028069) (lf 936852083834486844) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429905047) (lf 85772107743256) (lf 14429905047) (lf 14429905047)) (node (lf 93696104730989123407855654) (lf 936825694683004940) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321749) (lf 8117396136133673811988) (lf 6510321749) (lf 6510321749)) (lf 70926889558125)) (node (node (lf 121508719730837) (lf 94569274638376) (lf 121508719730837) (lf 121508719730837)) (node (lf 16980091053) (lf 1044926379995160614) (lf 16980091053) (lf 16980091053)) (node (lf 7852630117) (lf 8560199067492894195748) (lf 7852630117) (lf 7852630117)) (lf 3326229))) (node (node (node (lf 13624254603) (lf 3293523) (lf 13624254603) (lf 13624254603)) (node (lf 57727649128487) (lf 116559910174766) (lf 57727649128487) (lf 57727649128487)) (node (lf 6510223377) (lf 122609506025552) (lf 6510223377) (lf 6510223377)) (node (lf 16040714415) (lf 936852081955274800) (lf 16040714415) (lf 16040714415))) (node (node (lf 3422773267) (lf 83572547584016) (lf 3422773267) (lf 3422773267)) (node (lf 103365704237220) (lf 131953610063926) (lf 103365704237220) (lf 103365704237220)) (node (lf 14430036119) (lf 846753703007846412) (lf 14430036119) (lf 14430036119)) (node (lf 16712130791) (lf 990902975944425546) (lf 16712130791) (lf 16712130791))) (node (node (lf 828750302635278484) (lf 131951596797976) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 66524279136297) (lf 765693306889125908) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766813) (lf 990873289130475540) (lf 139103053766813) (lf 139103053766813)) (lf 139104999932092)) (node (node (lf 1319063) (lf 123156577386536) (lf 1319063) (lf 1319063)) (node (lf 1468220762757849094) (lf 122609640030256) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16040927463) (lf 6936741474914936373286) (lf 16040927463) (lf 16040927463)) (lf 3178789))) (node (node (node (lf 95118293049483) (lf 3440993) (lf 95118293049483) (lf 95118293049483)) (node (lf 128105521160357) (lf 8855446057362144362542) (lf 128105521160357) (lf 128105521160357)) (node (lf 63228026200147) (lf 127558314983528) (lf 63228026200147) (lf 63228026200147)) (node (lf 111225898279994892218925104) (lf 114356457701424) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1243008891927830546) (lf 6420241635954756255760) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 130853629149326) (lf 131956428636256) (lf 130853629149326) (lf 130853629149326)) (node (lf 1117015867253227672) (lf 1098955282677858316) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 13872528070710125199416) (lf 1098999263142969436) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12550627467) (lf 92369446043676) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 122605479493652) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 7674611236765148987428) (lf 1843423) (lf 1843423)) (lf 2056415)) (node (node (lf 6509830161) (lf 8855392010868080934952) (lf 6509830161) (lf 6509830161)) (node (lf 120410416439435) (lf 1099000916571226162) (lf 120410416439435) (lf 120410416439435)) (node (lf 13282160193960349040680) (lf 8560118003799113007142) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3309867))))) (node (node (node (node (node (lf 155659) (lf 3522863) (lf 155659) (lf 155659)) (node (lf 10805780625) (lf 7822203208151649861676) (lf 10805780625) (lf 10805780625)) (node (lf 1053962173398212746) (lf 990893079467360312) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 136905372803301) (lf 891803992932794406) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 6346382602072256233604) (lf 3162467) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 127555698237604) (lf 113261912113206) (lf 127555698237604) (lf 127555698237604)) (node (lf 12470512453668838203410) (lf 666609713886167052) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 132507124957392) (lf 1098993765584617520) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 86321931657363) (lf 8855211853688846254096) (lf 86321931657363) (lf 86321931657363)) (node (lf 26941189333009) (lf 8265105228598277226574) (lf 26941189333009) (lf 26941189333009)) (node (lf 51133398278219) (lf 7305649324896429572116) (lf 51133398278219) (lf 51133398278219)) (lf 136905775456441)) (node (node (lf 33537051025429) (lf 8855211860285916020764) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124558541550600218) (lf 828752497765449764) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12987084341976450695248) (lf 801730896981262372) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 8658067577))) (node (node (node (lf 319495) (lf 3277113) (lf 319495) (lf 319495)) (node (lf 125355869667493) (lf 102266124582956) (lf 125355869667493) (lf 125355869667493)) (node (lf 7315628045) (lf 936857580520210502) (lf 7315628045) (lf 7315628045)) (node (lf 16040943787) (lf 936842186350526506) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745239183) (lf 3539313) (lf 11745239183) (lf 11745239183)) (node (lf 1053944578930204810) (lf 1736788) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1744981) (lf 6789149493632830849036) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 936849884811231288) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691192343) (lf 102264245534736) (lf 3691192343) (lf 3691192343)) (node (lf 1378164161762451474) (lf 1004393985764278284) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 9224371956933029675162) (lf 891794094777827348) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980599019)) (node (node (lf 103914386186381) (lf 116558702215196) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548349) (lf 1099000915631702052) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 7453331372673524531236) (lf 1925349) (lf 1925349)) (lf 3211529))) (node (node (node (lf 145138219417606) (lf 3260743) (lf 145138219417606) (lf 145138219417606)) (node (lf 100617059360903) (lf 8265105209906579554348) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092566125297806) (lf 1044946171204460618) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449960527) (lf 1098971775352274986) (lf 7449960527) (lf 7449960527))) (node (node (lf 114909770817677) (lf 3441021) (lf 114909770817677) (lf 114909770817677)) (node (lf 33538393350157) (lf 119861129461846) (lf 33538393350157) (lf 33538393350157)) (node (lf 16443416725) (lf 1098955282677366796) (lf 16443416725) (lf 16443416725)) (node (lf 1135043461982863572) (lf 8560199086184591867974) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 2214797333) (lf 8855211858086892765208) (lf 2214797333) (lf 2214797333)) (node (lf 101717107957911) (lf 1004423672578670604) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057693) (lf 9002902902068126203924) (lf 68725987057693) (lf 68725987057693)) (lf 114852675792889672658419804)) (node (node (lf 8117414157133615939724) (lf 9297933724652820332584) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516143) (lf 122606955397162) (lf 516143) (lf 516143)) (node (lf 827429) (lf 936838889694953508) (lf 827429) (lf 827429)) (lf 3326235))) (node (node (node (lf 13624500363) (lf 3473751) (lf 13624500363) (lf 13624500363)) (node (lf 57727649128485) (lf 138550143057966) (lf 57727649128485) (lf 57727649128485)) (node (lf 132505178595473) (lf 1044950569250971730) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722695761) (lf 936857579513495600) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161191059) (lf 85771570872336) (lf 14161191059) (lf 14161191059)) (node (lf 26941189349415) (lf 117661971955796) (lf 26941189349415) (lf 26941189349415)) (node (lf 16711868629) (lf 909804097791148044) (lf 16711868629) (lf 16711868629)) (node (lf 16577781975) (lf 8560235120479169036368) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107144219) (lf 117657945423896) (lf 6107144219) (lf 6107144219)) (node (lf 12416639145) (lf 891794096455729172) (lf 12416639145) (lf 12416639145)) (node (lf 1135030266232520916) (lf 747687701318516772) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 1056863)) (node (node (lf 1826971) (lf 102265856147496) (lf 1826971) (lf 1826971)) (node (lf 126458200178887) (lf 7248535600) (lf 126458200178887) (lf 126458200178887)) (node (lf 16040911015) (lf 846767993437683750) (lf 16040911015) (lf 16040911015)) (lf 3326245)))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 1204357) (lf 1204357)) (node (lf 15100813457) (lf 100067101294636) (lf 15100813457) (lf 15100813457)) (node (lf 893003) (lf 1098979471933562936) (lf 893003) (lf 893003)) (node (lf 1117024664621465828) (lf 8560226090190170095654) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 774704907278172292) (lf 3342691) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 10994736874783114616842) (lf 123157516910646) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 118211795902611) (lf 6125057699778824273932) (lf 118211795902611) (lf 118211795902611)) (node (lf 7852679219) (lf 127550597431344) (lf 7852679219) (lf 7852679219))) (node (node (lf 117108525703317) (lf 95667175669776) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695672361) (lf 8265123246295321624660) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510733439179) (lf 738671709997269012) (lf 121510733439179) (lf 121510733439179)) (lf 16712114361)) (node (node (lf 33537050976269) (lf 8264925057125391384604) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001394393267) (lf 909817291058266148) (lf 138001394393267) (lf 138001394393267)) (node (lf 12987084341976450596896) (lf 909817289648767012) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 8658034785))) (node (node (node (lf 11208351879) (lf 3506491) (lf 11208351879) (lf 11208351879)) (node (lf 1368103) (lf 116559775957036) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929432590) (lf 1004423676470984774) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1126030764498567338) (lf 1098971775351783466) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11745222791) (lf 3252619) (lf 11745222791) (lf 11745222791)) (node (lf 33538393350187) (lf 1966192) (lf 33538393350187) (lf 33538393350187)) (node (lf 64327135158293) (lf 747674511205515276) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867093) (lf 9003002001051137835064) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10268893319) (lf 119856431841296) (lf 10268893319) (lf 10268893319)) (node (lf 102266796662930) (lf 1004400582834143244) (lf 102266796662930) (lf 102266796662930)) (node (lf 6510321755) (lf 1044916484390125588) (lf 6510321755) (lf 6510321755)) (lf 16846315707)) (node (node (lf 103914654638229) (lf 8043708243428550230044) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570745373) (lf 1004406082137194534) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990891) (lf 7748524313849688014884) (lf 1990891) (lf 1990891)) (lf 3293453))) (node (node (node (lf 5033271307) (lf 3408207) (lf 5033271307) (lf 5033271307)) (node (lf 1035927981531660455) (lf 9298167914032467279916) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 6510223439) (lf 1098989367538212938) (lf 6510223439) (lf 6510223439)) (node (lf 16175194343) (lf 846777889042399280) (lf 16175194343) (lf 16175194343))) (node (node (lf 114359947894926) (lf 3383707) (lf 114359947894926) (lf 114359947894926)) (node (lf 59927477723173) (lf 131956025983066) (lf 59927477723173) (lf 59927477723173)) (node (lf 65426781003847) (lf 7674674273965792755724) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023543) (lf 9003002008747719229510) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462613) (lf 102264782405656) (lf 101715094462613) (lf 101715094462613)) (node (lf 135801968418983) (lf 122604942622732) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369885) (lf 9002920916466635718676) (lf 8389369885) (lf 8389369885)) (lf 114852675792886373586534460)) (node (node (lf 221207) (lf 100066832859176) (lf 221207) (lf 221207)) (node (lf 12617973920) (lf 1098971775352168490) (lf 12617973920) (lf 12617973920)) (node (lf 134155989721252) (lf 8560280132286187012132) (lf 134155989721252) (lf 134155989721252)) (lf 3490077))) (node (node (node (lf 24740957921293) (lf 3440987) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825606697) (lf 119858445107246) (lf 3825606697) (lf 3825606697)) (node (lf 131955422773392) (lf 1099000918718709842) (lf 131955422773392) (lf 131955422773392)) (node (lf 70926084153393) (lf 936859778536783920) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 14161240211) (lf 92368640737296) (lf 14161240211) (lf 14161240211)) (node (lf 91277957943849737030778894) (lf 136353669906516) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16711868569) (lf 8560226075896518934540) (lf 16711868569) (lf 16711868569)) (node (lf 2039929) (lf 1044949470007853136) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957988797898440714) (lf 136349643374616) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 136901614297257) (lf 936830092729516052) (lf 136901614297257) (lf 136901614297257)) (node (lf 1135028616763703452) (lf 8117315080136474017828) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 974959)) (node (node (lf 999887088542466190) (lf 119858042454056) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1035945575865442438) (lf 1004411580500721714) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9076870068535266164902) (lf 945847186716229670) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260711)))) (node (node (node (node (lf 80273610948740) (lf 3309875) (lf 80273610948740) (lf 80273610948740)) (node (lf 1315106069726691365) (lf 116559775957036) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 7315480589) (lf 909830485197799484) (lf 7315480589) (lf 7315480589)) (node (lf 1117024664621465768) (lf 990883184735125542) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1140973575) (lf 3244397) (lf 1140973575) (lf 1140973575)) (node (lf 129204361732267) (lf 113262180548666) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410953375891) (lf 6936714439023520940044) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577896691) (lf 990889781804892210) (lf 16577896691) (lf 16577896691))) (node (node (lf 7822122132367603810436) (lf 1179664) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11216124826914795126824) (lf 122606552866852) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 121510733373595) (lf 8560036929110215540756) (lf 121510733373595) (lf 121510733373595)) (lf 8389615731)) (node (node (lf 85835946946058649289785356) (lf 1277980) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 102816351084699) (lf 945846088077295652) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101206689) (lf 1044925280483147812) (lf 15101206689) (lf 15101206689)) (lf 3195139))) (node (node (node (lf 13356032135) (lf 3178821) (lf 13356032135) (lf 13356032135)) (node (lf 10847144907794660253702) (lf 131952938975276) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 131405666967751) (lf 1098987168514957382) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930605) (lf 7674692304856976687146) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (node (lf 24741897609229) (lf 117661569302606) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832804051) (lf 765688909715030028) (lf 14832804051) (lf 14832804051)) (node (lf 139104933028083) (lf 8560199080687033729084) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429642899) (lf 8855364976076177129488) (lf 14429642899) (lf 14429642899)) (node (lf 1089973376620322962) (lf 891789698409218060) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8389369947) (lf 7453313349478921994260) (lf 8389369947) (lf 8389369947)) (lf 9298289549712696230074)) (node (node (lf 121508719763613) (lf 8265123215508996046876) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100906021037) (lf 945847187588923430) (lf 139100906021037) (lf 139100906021037)) (node (lf 7852597349) (lf 7674755351953225105444) (lf 7852597349) (lf 7852597349)) (lf 3195157))) (node (node (node (lf 9597722763) (lf 3162451) (lf 9597722763) (lf 9597722763)) (node (lf 1384489) (lf 102266258800686) (lf 1384489) (lf 1384489)) (node (lf 53331750412305) (lf 990906273606893648) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943791) (lf 1044936275599491120) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812111379) (lf 3539327) (lf 1812111379) (lf 1812111379)) (node (lf 95119232770189) (lf 138554572243056) (lf 95119232770189) (lf 95119232770189)) (node (lf 16577650899) (lf 7453331359479384997900) (lf 16577650899) (lf 16577650899)) (node (lf 8121147447) (lf 936859780415881290) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805780629) (lf 117657945423896) (lf 10805780629) (lf 10805780629)) (node (lf 1107986125593821334) (lf 1004392886789505044) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709890977949) (lf 945837292856688660) (lf 123709890977949) (lf 123709890977949)) (lf 139104664395965)) (node (node (lf 778255) (lf 116559507521576) (lf 778255) (lf 778255)) (node (lf 1630279) (lf 114354578513968) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 9003056033251550101540) (lf 7047274567) (lf 7047274567)) (lf 3473695))) (node (node (node (lf 9887652997286160605194) (lf 3318163) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 101716168335525) (lf 8265069182209072152622) (lf 101716168335525) (lf 101716168335525)) (node (lf 1728595) (lf 1098999263142862940) (lf 1728595) (lf 1728595)) (node (lf 111225344864161882050265136) (lf 945870276460675120) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 15944596496403) (lf 8264898028930557345808) (lf 15944596496403) (lf 15944596496403)) (node (lf 131403384938639) (lf 136353804124246) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711950489) (lf 9003001976861882023948) (lf 16711950489) (lf 16711950489)) (node (lf 13872528070710259515448) (lf 1098993765584830546) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698127515) (lf 6420223628153316507676) (lf 14698127515) (lf 14698127515)) (node (lf 16711622809) (lf 1004423673115541524) (lf 16711622809) (lf 16711622809)) (node (lf 778331) (lf 765702099828031524) (lf 778331) (lf 778331)) (lf 115457138689183988937637950)) (node (node (lf 6509830173) (lf 138549740404776) (lf 6509830173) (lf 6509830173)) (node (lf 7181393995) (lf 990889780932476978) (lf 7181393995) (lf 7181393995)) (node (lf 66528037642341) (lf 1098969576328527910) (lf 66528037642341) (lf 66528037642341)) (lf 3162411)))) (node (node (node (node (lf 90169886736517) (lf 3424567) (lf 90169886736517) (lf 90169886736517)) (node (lf 95119098552453) (lf 138550008840236) (lf 95119098552453) (lf 95119098552453)) (node (lf 7315529741) (lf 103361341546556) (lf 7315529741) (lf 7315529741)) (node (lf 7315742795) (lf 828755793683021866) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301723143) (lf 3441009) (lf 5301723143) (lf 5301723143)) (node (lf 129205167055019) (lf 123157785346106) (lf 129205167055019) (lf 129205167055019)) (node (lf 981902380739747986) (lf 8560027917512914272268) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16577880275) (lf 8117477220718175928376) (lf 16577880275) (lf 16577880275))) (node (node (lf 954848893111279748) (lf 119856431841296) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1466419) (lf 666609717040283660) (lf 1466419) (lf 1466419)) (node (lf 138003407855771) (lf 765693307761541140) (lf 138003407855771) (lf 138003407855771)) (lf 8255332411)) (node (node (lf 85837127663781805736230924) (lf 119857237147676) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1126003273486450858) (lf 1044925280483532836) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 942183) (lf 8117396144929766834212) (lf 942183) (lf 942183)) (lf 3293443))) (node (node (node (lf 2751668241) (lf 3293509) (lf 2751668241) (lf 2751668241)) (node (lf 127005338443943) (lf 7896161321232462676012) (lf 127005338443943) (lf 127005338443943)) (node (lf 113813078204559) (lf 945866978798223434) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 909820590465564714) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398541) (lf 3219847) (lf 44533509398541) (lf 44533509398541)) (node (lf 59926403964941) (lf 138552290541646) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510330785941) (lf 936825693676109836) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905641205973) (lf 945859283089244220) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7896026202252887867526) (lf 92369177608216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 1004417075508805644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057749) (lf 8560117993903508357140) (lf 68725987057749) (lf 68725987057749)) (lf 68727329366109)) (node (node (lf 121508719730829) (lf 94569274638376) (lf 121508719730829) (lf 121508719730829)) (node (lf 16980091037) (lf 1044957720237375526) (lf 16980091037) (lf 16980091037)) (node (lf 893029) (lf 909817291930681380) (lf 893029) (lf 893029)) (lf 3375385))) (node (node (node (lf 11476787339) (lf 3342675) (lf 11476787339) (lf 11476787339)) (node (lf 3825541159) (lf 117659421818926) (lf 3825541159) (lf 3825541159)) (node (lf 7583965201) (lf 1098992666073096272) (lf 7583965201) (lf 7583965201)) (node (lf 8855513644349823500462) (lf 990895278289027120) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570453523) (lf 8855121781696298680336) (lf 5570453523) (lf 5570453523)) (node (lf 95119165653132) (lf 116562057658446) (lf 95119165653132) (lf 95119165653132)) (node (lf 16577650839) (lf 7674737324360576057356) (lf 16577650839) (lf 16577650839)) (node (lf 16712130775) (lf 9003002010946742485066) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 138548666662936) (lf 1269787) (lf 1269787)) (node (lf 66524279136281) (lf 81370236190740) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218709) (lf 9003001981259928535060) (lf 139103322218709) (lf 139103322218709)) (lf 139104597278908)) (node (node (lf 1319055) (lf 131952670539816) (lf 1319055) (lf 1319055)) (node (lf 1468229558850871302) (lf 120952655151152) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16577798375) (lf 8560054953404329705510) (lf 16577798375) (lf 16577798375)) (lf 3195173))) (node (node (node (lf 86321394720901) (lf 3473761) (lf 86321394720901) (lf 86321394720901)) (node (lf 101166412513444) (lf 9298167915131978907694) (lf 101166412513444) (lf 101166412513444)) (node (lf 50033618214931) (lf 1099005860212703327) (lf 50033618214931) (lf 50033618214931)) (node (lf 132507192074449) (lf 1098992666072973360) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10182981046451145187346) (lf 94567664025616) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 130853629116558) (lf 136355548954736) (lf 130853629116558) (lf 130853629116558)) (node (lf 136353804877976) (lf 6125057704176870785044) (lf 136353804877976) (lf 136353804877976)) (lf 136905775554793)) (node (node (lf 14698111115) (lf 7822176177757792567324) (lf 14698111115) (lf 14698111115)) (node (lf 33539064487979) (lf 1099000914557960212) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 8117333094534983532580) (lf 1827035) (lf 1827035)) (lf 2023663)) (node (node (lf 10805813401) (lf 9298239969427482083368) (lf 10805813401) (lf 10805813401)) (node (lf 128657491869899) (lf 891813887665029176) (lf 128657491869899) (lf 128657491869899)) (node (lf 13282196222757368004648) (lf 828753598149492774) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3326251))))) (node (node (node (node (node (lf 141838208024582) (lf 3178801) (lf 141838208024582) (lf 141838208024582)) (node (lf 1319065) (lf 8855220876281263800364) (lf 1319065) (lf 1319065)) (node (lf 663627) (lf 1004423675531460664) (lf 663627) (lf 663627)) (node (lf 132506789388457) (lf 7674755353052736733222) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 702640716170477700) (lf 3195235) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1400875) (lf 116560447045686) (lf 1400875) (lf 1400875)) (node (lf 12470512453668972421138) (lf 6789068428839538032652) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16175136976) (lf 1044956066809086000) (lf 16175136976) (lf 16175136976))) (node (node (lf 117108257235091) (lf 9150359758868735950864) (lf 117108257235091) (lf 117108257235091)) (node (lf 62125695688745) (lf 8265123242996786741326) (lf 62125695688745) (lf 62125695688745)) (node (lf 67626072694811) (lf 7453223277486374420500) (lf 67626072694811) (lf 67626072694811)) (lf 16712130745)) (node (node (lf 51129237069845) (lf 9297933718055750565916) (lf 51129237069845) (lf 51129237069845)) (node (lf 94905178124557991190806554) (lf 1004403882979688484) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12986944728738600452128) (lf 828752495148138532) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 8658067569))) (node (node (node (lf 581639) (lf 3359035) (lf 581639) (lf 581639)) (node (lf 1026915284316102788) (lf 8264979109117012951084) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1695823) (lf 945864779774967878) (lf 1695823) (lf 1695823)) (node (lf 16846250187) (lf 990885382684278826) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892722831) (lf 3178869) (lf 13892722831) (lf 13892722831)) (node (lf 1053944579064422538) (lf 1753174) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 6241820755) (lf 6936723446222775697420) (lf 6241820755) (lf 6241820755)) (node (lf 9224480056519836713138) (lf 9002956965054864048184) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838675991) (lf 113259361976336) (lf 5838675991) (lf 5838675991)) (node (lf 1378164162030886930) (lf 1004396184787566604) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 9224371956933029609626) (lf 936830091722620948) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 16980599003)) (node (node (lf 121506572230797) (lf 117658213859356) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064438813) (lf 122606686961702) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990885) (lf 7674692301558441803812) (lf 1990885) (lf 1990885)) (lf 3260681))) (node (node (node (lf 145138219417616) (lf 3293511) (lf 145138219417616) (lf 145138219417616)) (node (lf 127005875364007) (lf 8265123224305089069100) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092566125265038) (lf 1044957722653294666) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449731119) (lf 936846584397054000) (lf 7449731119) (lf 7449731119))) (node (node (lf 87970662170764) (lf 3506557) (lf 87970662170764) (lf 87970662170764)) (node (lf 59927477755949) (lf 123159664394326) (lf 59927477755949) (lf 59927477755949)) (node (lf 134705007206549) (lf 7674647252368028483596) (lf 134705007206549) (lf 134705007206549)) (node (lf 1117027414004498644) (lf 909835983628353606) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3825410069) (lf 95667712540696) (lf 3825410069) (lf 3825410069)) (node (lf 135802102669491) (lf 1044912086343999500) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369941) (lf 8117477200926966628372) (lf 8389369941) (lf 8389369941)) (lf 114852675792889672658419772)) (node (node (lf 8117414155484147122316) (lf 95668786282536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685090977) (lf 945849386612178986) (lf 12685090977) (lf 12685090977)) (node (lf 16443580645) (lf 9002947946860493013028) (lf 16443580645) (lf 16443580645)) (lf 3375389))) (node (node (node (lf 1155085) (lf 3490135) (lf 1155085) (lf 1155085)) (node (lf 3825541157) (lf 100067235512366) (lf 3825541157) (lf 3825541157)) (node (lf 132506252353681) (lf 115455969452114) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722695729) (lf 990900775847247920) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013723795) (lf 85771570872336) (lf 12013723795) (lf 12013723795)) (node (lf 61026049777679) (lf 119860995244116) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430150809) (lf 9002920912068589207564) (lf 14430150809) (lf 14430150809)) (node (lf 16577781943) (lf 8560280156475442823248) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959644179) (lf 119856968712216) (lf 3959644179) (lf 3959644179)) (node (lf 12416639129) (lf 1004411578487455764) (lf 12416639129) (lf 12416639129)) (node (lf 1008927827197329564) (lf 6789149506826970382372) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 1007735)) (node (node (lf 1237135) (lf 113260972589096) (lf 1237135) (lf 1237135)) (node (lf 117661570228358) (lf 14966161456) (lf 117661570228358) (lf 117661570228358)) (node (lf 16577781959) (lf 891803990382477350) (lf 16577781959) (lf 16577781959)) (lf 3162407)))) (node (node (node (node (lf 1138823) (lf 3162419) (lf 1138823) (lf 1138823)) (node (lf 1843361) (lf 102266124582956) (lf 1843361) (lf 1843361)) (node (lf 614413) (lf 1099000916973879352) (lf 614413) (lf 614413)) (node (lf 9150666052579048063144) (lf 936839989206581286) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 774704907479523460) (lf 3178857) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 10994736881380184383498) (lf 131953610063926) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 133605361361107) (lf 6272631652368769122316) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255332435) (lf 1099005860212703280) (lf 8255332435) (lf 8255332435))) (node (node (lf 117108257235077) (lf 8855220860888101011472) (lf 117108257235077) (lf 117108257235077)) (node (lf 62125695672337) (lf 8265123247394833252438) (lf 62125695672337) (lf 62125695672337)) (node (lf 138003542139091) (lf 9002749779680795328532) (lf 138003542139091) (lf 138003542139091)) (lf 16712016057)) (node (node (lf 51129237020685) (lf 8855220867485170778140) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399583387) (lf 1004413778584485924) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305041) (lf 936838887815643172) (lf 15101305041) (lf 15101305041)) (lf 8657969249))) (node (node (node (lf 13355835527) (lf 3522875) (lf 13355835527) (lf 13355835527)) (node (lf 30239724216359) (lf 117659287601196) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912858300615) (lf 1044943972181205062) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930661) (lf 801734199408476202) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13892706439) (lf 3375481) (lf 13892706439) (lf 13892706439)) (node (lf 26941055131661) (lf 2031736) (lf 26941055131661) (lf 26941055131661)) (node (lf 7852499029) (lf 765688905688498188) (lf 7852499029) (lf 7852499029)) (node (lf 13724918087124272316500) (lf 1044936275868319800) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12282175639) (lf 123154966773776) (lf 12282175639) (lf 12282175639)) (node (lf 133053390700723) (lf 828739303625916428) (lf 133053390700723) (lf 133053390700723)) (node (lf 68725987057755) (lf 81371108605972) (lf 68725987057755) (lf 68725987057755)) (lf 16846250203)) (node (node (lf 121506840682645) (lf 8043735265026314502172) (lf 121506840682645) (lf 121506840682645)) (node (lf 12685107373) (lf 1004411579695415334) (lf 12685107373) (lf 12685107373)) (node (lf 133056612319460) (lf 8117459195324550135844) (lf 133056612319460) (lf 133056612319460)) (lf 3375377))) (node (node (node (lf 2885804043) (lf 3457359) (lf 2885804043) (lf 2885804043)) (node (lf 1035923583082487942) (lf 9298239971626505338924) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7583965263) (lf 1099000918181838922) (lf 7583965263) (lf 7583965263)) (node (lf 16175194319) (lf 909828284765110320) (lf 16175194319) (lf 16175194319))) (node (node (lf 114359947894924) (lf 3408255) (lf 114359947894924) (lf 114359947894924)) (node (lf 59926403915789) (lf 138553095848026) (lf 59926403915789) (lf 59926403915789)) (node (lf 12618104422856248672278) (lf 8117396131735627300876) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147507) (lf 1098987168515063878) (lf 8121147507) (lf 8121147507))) (node (node (lf 10268893333) (lf 1245208) (lf 10268893333) (lf 10268893333)) (node (lf 1107986675685277862) (lf 1098955282677751820) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 105181121531399715726983196) (lf 8560226080294565445652) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 139105067245789)) (node (node (lf 221199) (lf 102265856147496) (lf 221199) (lf 221199)) (node (lf 1540256) (lf 122607894986800) (lf 1540256) (lf 1540256)) (node (lf 1892455) (lf 990882085223497764) (lf 1892455) (lf 1892455)) (lf 3522845))) (node (node (node (lf 1946296333) (lf 3490139) (lf 1946296333) (lf 1946296333)) (node (lf 7046832169) (lf 123156980039726) (lf 7046832169) (lf 7046832169)) (node (lf 1080987069898670224) (lf 1044956066809110620) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129454063665) (lf 990902974870536240) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161436819) (lf 92368640737296) (lf 14161436819) (lf 14161436819)) (node (lf 96218744414351) (lf 138552693194836) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711950549) (lf 936825695555420172) (lf 16711950549) (lf 16711950549)) (node (lf 70926621122665) (lf 9003056057440805912656) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10537361555) (lf 138548666662936) (lf 10537361555) (lf 10537361555)) (node (lf 136901614297241) (lf 1004417076045676564) (lf 136901614297241) (lf 136901614297241)) (node (lf 1135030266232471708) (lf 8560036937906308562980) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 974943)) (node (node (lf 1318945) (lf 123156577386536) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 1004413779524010034) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 990883183661023270) (lf 1908841) (lf 1908841)) (lf 3309863)))) (node (node (node (node (lf 10000375941) (lf 3326259) (lf 10000375941) (lf 10000375941)) (node (lf 1315106069726691365) (lf 119858310889516) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 761937) (lf 936852082962071612) (lf 761937) (lf 761937)) (node (lf 1117024664621449384) (lf 1044926380263669798) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 3154255887) (lf 3211631) (lf 3154255887) (lf 3154255887)) (node (lf 102815948431499) (lf 116560715481146) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605092909203) (lf 7453223273088327909388) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846332147) (lf 8560136028093227171896) (lf 16846332147) (lf 16846332147))) (node (node (lf 954848893111279762) (lf 113259361976336) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11216124826914795126800) (lf 122606687084582) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 138003542139035) (lf 747678909252026388) (lf 138003542139035) (lf 138003542139035)) (lf 8389615723)) (node (node (lf 85837127537679366701088780) (lf 113260167282716) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138001260109995) (lf 1004418176631062564) (lf 138001260109995) (lf 138001260109995)) (node (lf 1013431976714698912) (lf 90167201628196) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3219847))) (node (node (node (lf 891803995751956615) (lf 3195205) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 10847144912192706764806) (lf 136350985551916) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 114912858267791) (lf 1099000917913403462) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194605) (lf 8560136020396645777450) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288473615) (lf 3506553) (lf 3288473615) (lf 3288473615)) (node (lf 59926403964965) (lf 119860592590926) (lf 59926403964965) (lf 59926403964965)) (node (lf 16443416787) (lf 828739301008605196) (lf 16443416787) (lf 16443416787)) (node (lf 136905641320661) (lf 909830486070214716) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282159239) (lf 9150666003643397701648) (lf 12282159239) (lf 12282159239)) (node (lf 1499191) (lf 1004411577950584844) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 7674674278363839266836) (lf 6241869853) (lf 6241869853)) (lf 2072701)) (node (node (lf 103914386137229) (lf 9298140883638609985564) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100906021021) (lf 1004418176765280294) (lf 139100906021021) (lf 139100906021021)) (node (lf 860261) (lf 7748542328248197529636) (lf 860261) (lf 860261)) (lf 3277077))) (node (node (node (lf 10403029131) (lf 3195219) (lf 10403029131) (lf 10403029131)) (node (lf 2751782949) (lf 1425454) (lf 2751782949) (lf 2751782949)) (node (lf 62127843434513) (lf 1044949469739343952) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911055) (lf 101162317971504) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422724115) (lf 6346364587667236257808) (lf 3422724115) (lf 3422724115)) (node (lf 103915460059277) (lf 7600896327959819272246) (lf 103915460059277) (lf 103915460059277)) (node (lf 14430134423) (lf 7674692288364302270476) (lf 14430134423) (lf 14430134423)) (node (lf 7986667575) (lf 8560235117180634153034) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393365) (lf 119856968712216) (lf 12416393365) (lf 12416393365)) (node (lf 1515577) (lf 747678908379611156) (lf 1515577) (lf 1515577)) (node (lf 139103053766869) (lf 9002956945263654748180) (lf 139103053766869) (lf 139103053766869)) (lf 139105000128732)) (node (node (lf 86441664369572614215221262) (lf 117659019165736) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 47834057990151) (lf 114355585286192) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274535) (lf 1098968476817391652) (lf 7047274535) (lf 7047274535)) (lf 3490079))) (node (node (node (lf 86321394720907) (lf 3375457) (lf 86321394720907) (lf 86321394720907)) (node (lf 128104447402149) (lf 8855419035764380090414) (lf 128104447402149) (lf 128104447402149)) (node (lf 50033618231379) (lf 1099000919389798492) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991998988336) (lf 990906273405468720) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 46730922074131) (lf 8855193839290336739344) (lf 46730922074131) (lf 46730922074131)) (node (lf 96218677297294) (lf 138552827412566) (lf 96218677297294) (lf 96218677297294)) (node (lf 136354475983060) (lf 1044912086612508684) (lf 136354475983060) (lf 136354475983060)) (node (lf 13872496543863466164280) (lf 1044956067077619804) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550627475) (lf 92369446043676) (lf 12550627475) (lf 12550627475)) (node (lf 136901614182553) (lf 1044916484390510612) (lf 136901614182553) (lf 136901614182553)) (node (lf 778327) (lf 6567806592340562624548) (lf 778327) (lf 778327)) (lf 2056439)) (node (node (lf 2214797329) (lf 7822347321140702724136) (lf 2214797329) (lf 2214797329)) (node (lf 50033081278475) (lf 97863783407666) (lf 50033081278475) (lf 50033081278475)) (node (lf 66528037642281) (lf 8560090982201348735014) (lf 66528037642281) (lf 66528037642281)) (lf 3244331)))) (node (node (node (node (lf 1105927) (lf 3506487) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 100067101294636) (lf 125905692598437) (lf 125905692598437)) (node (lf 893021) (lf 122608163848252) (lf 893021) (lf 893021)) (node (lf 7315742763) (lf 846770192460939306) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301985295) (lf 3457393) (lf 5301985295) (lf 5301985295)) (node (lf 837765199746654346) (lf 131953878499386) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1089988771796639890) (lf 738667311950757900) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16577880243) (lf 8560199078488010473528) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 123154966773776) (lf 1237015) (lf 1237015)) (node (lf 32439284424723) (lf 1004384090159480844) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003407790235) (lf 9002776801278559600660) (lf 138003407790235) (lf 138003407790235)) (lf 8255266875)) (node (node (lf 86322065875085) (lf 123155772080156) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126003273486450842) (lf 90167202013220) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 942187) (lf 8560118002699601379364) (lf 942187) (lf 942187)) (lf 3326211))) (node (node (node (lf 1188972293469110278) (lf 3342661) (lf 1188972293469110278) (lf 1188972293469110278)) (node (lf 100616656707719) (lf 8043735273822407524396) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405532717199) (lf 1004418179181199434) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211047) (lf 936842188229836842) (lf 7584211047) (lf 7584211047))) (node (node (lf 5436219409) (lf 3375485) (lf 5436219409) (lf 5436219409)) (node (lf 33538393350181) (lf 123159530176596) (lf 33538393350181) (lf 33538393350181)) (node (lf 134704470319253) (lf 990868890009862156) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664461525) (lf 990895279363031100) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1253401) (lf 92369177608216) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 945832893937762316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555767837) (lf 828743702544842772) (lf 53332555767837) (lf 53332555767837)) (lf 68727329366077)) (node (node (lf 6936696433977169445004) (lf 7822194198753371848744) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1135011022429847708) (lf 122606687453222) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7315693605) (lf 9002920925262728740900) (lf 7315693605) (lf 7315693605)) (lf 3408153))) (node (node (node (lf 13624270987) (lf 3359063) (lf 13624270987) (lf 13624270987)) (node (lf 57728185999399) (lf 119858445107246) (lf 57728185999399) (lf 57728185999399)) (node (lf 62128917192721) (lf 1099000918584492112) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 1044938474622779440) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 6198808649475800924176) (lf 10134659219) (lf 10134659219)) (node (lf 103365704237196) (lf 117661569302606) (lf 103365704237196) (lf 103365704237196)) (node (lf 135804116164807) (lf 7674755338759085572108) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130743) (lf 1044946171472969802) (lf 16712130743) (lf 16712130743))) (node (node (lf 1946378259) (lf 100065759117336) (lf 1946378259) (lf 1946378259)) (node (lf 66524279021593) (lf 122605479002132) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709890928797) (lf 9003056024455457079316) (lf 123709890928797) (lf 123709890928797)) (lf 1056891)) (node (node (lf 1826977) (lf 138549740404776) (lf 1826977) (lf 1826977)) (node (lf 1468229559387742214) (lf 122610311200816) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 15638257863) (lf 765703203366191142) (lf 15638257863) (lf 15638257863)) (lf 3227941))) (node (node (node (lf 95117487743109) (lf 3490145) (lf 95117487743109) (lf 95117487743109)) (node (lf 127554691580068) (lf 9298239972726016966702) (lf 127554691580068) (lf 127554691580068)) (node (lf 12470512453668972429395) (lf 134148204101727) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 132507124957392) (lf 990907372917112880) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1243039678253408274) (lf 6715389541134645952528) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 26941189365801) (lf 138554572243056) (lf 26941189365801) (lf 26941189365801)) (node (lf 136354475983000) (lf 6272631656766815633428) (lf 136354475983000) (lf 136354475983000)) (lf 16712130805)) (node (node (lf 14698373275) (lf 94568469331996) (lf 14698373275) (lf 14698373275)) (node (lf 67623924949019) (lf 1004393987374891044) (lf 67623924949019) (lf 67623924949019)) (node (lf 1827031) (lf 8560054952304818077732) (lf 1827031) (lf 1827031)) (lf 2023647)) (node (node (lf 10805813393) (lf 95669054717996) (lf 10805813393) (lf 10805813393)) (node (lf 119860593516682) (lf 1004411580903374904) (lf 119860593516682) (lf 119860593516682)) (node (lf 136905372803303) (lf 8560136018197622521894) (lf 136905372803303) (lf 136905372803303)) (lf 3359023))))) (node (node (node (node (node (lf 1106053) (lf 3211569) (lf 1106053) (lf 1106053)) (node (lf 15100813465) (lf 9150368781461153497132) (lf 15100813465) (lf 15100813465)) (node (lf 7315529803) (lf 1044936275599810616) (lf 7315529803) (lf 7315529803)) (node (lf 136904835899561) (lf 8560199068592405823526) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 774698310208405636) (lf 3260771) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 32438747504683) (lf 117659958689846) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410953392339) (lf 666609717912698892) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990771) (lf 120953527566384) (lf 1990771) (lf 1990771))) (node (node (lf 117108525670547) (lf 9297933711458680799248) (lf 117108525670547) (lf 117108525670547)) (node (lf 62125695688721) (lf 9150566958536455831630) (lf 62125695688721) (lf 62125695688721)) (node (lf 104576584825608357357961242) (lf 8117306064141126238228) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16712114409)) (node (node (lf 33537319477269) (lf 95667980976156) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399648939) (lf 891802892548751396) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450695200) (lf 846766893926055972) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8658067553))) (node (node (node (lf 2617368583) (lf 3391803) (lf 2617368583) (lf 2617368583)) (node (lf 125355601207428) (lf 8855274919476792344620) (lf 125355601207428) (lf 125355601207428)) (node (lf 44535523139655) (lf 1004418178912763974) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250155) (lf 1044928579018031146) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745222795) (lf 3277173) (lf 11745222795) (lf 11745222795)) (node (lf 1417261) (lf 1785946) (lf 1417261) (lf 1417261)) (node (lf 7852433491) (lf 7674593209172499939340) (lf 7852433491) (lf 7852433491)) (node (lf 2007157) (lf 8560280143281303289912) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 116557896908816) (lf 5838921751) (lf 5838921751)) (node (lf 102816619585683) (lf 122604942131212) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956382669815962) (lf 945837291111579668) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 16980598971)) (node (node (lf 121508719730843) (lf 119857237147676) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860077) (lf 1004400584578973734) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925351) (lf 8560136017098110894116) (lf 1925351) (lf 1925351)) (lf 3293449))) (node (node (node (lf 1138699) (lf 3342663) (lf 1138699) (lf 1138699)) (node (lf 127005875298439) (lf 9298140892434703007788) (lf 127005875298439) (lf 127005875298439)) (node (lf 8781650092016033906830) (lf 111057922941002) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110620845065368920025317422) (lf 1044932977064558640) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 936836693155233932) (lf 3539325) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 59926672416781) (lf 138552827412566) (lf 59926672416781) (lf 59926672416781)) (node (lf 1098999269653364884) (lf 801717706734059532) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1135041812513980628) (lf 936857581392625734) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3825475609) (lf 95667712540696) (lf 3825475609) (lf 3825475609)) (node (lf 101717107859607) (lf 1044957718492545036) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820701) (lf 8560199058696801173524) (lf 6241820701) (lf 6241820701)) (lf 114852675792889672658288700)) (node (node (lf 8117414157133615890572) (lf 95668786282536) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12617973920) (lf 1044928579018416170) (lf 12617973920) (lf 12617973920)) (node (lf 15638241445) (lf 8117513238520078680100) (lf 15638241445) (lf 15638241445)) (lf 3391773))) (node (node (node (lf 15944059559947) (lf 3359067) (lf 15944059559947) (lf 15944059559947)) (node (lf 57728185999397) (lf 116559910174766) (lf 57728185999397) (lf 57728185999397)) (node (lf 131956429430990) (lf 122609640243282) (lf 131956429430990) (lf 131956429430990)) (node (lf 70926084186161) (lf 1044943972181000240) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14161207443) (lf 6346436645261274316816) (lf 14161207443) (lf 14161207443)) (node (lf 91277957943850287122169870) (lf 123159530176596) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16711950551) (lf 7748569336651822268428) (lf 16711950551) (lf 16711950551)) (node (lf 16577650871) (lf 990906274479308880) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107127819) (lf 123155503644696) (lf 6107127819) (lf 6107127819)) (node (lf 16711622839) (lf 909808494965243924) (lf 16711622839) (lf 16711622839)) (node (lf 9298167940976811344028) (lf 6936723459416915230756) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 1007727)) (node (node (lf 1826967) (lf 116559507521576) (lf 1826967) (lf 1826967)) (node (lf 126457663250566) (lf 134148203995184) (lf 126457663250566) (lf 126457663250566)) (node (lf 16577781927) (lf 909818389160394790) (lf 16577781927) (lf 16577781927)) (lf 3211559)))) (node (node (node (node (lf 1204359) (lf 3227955) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 1409068) (lf 1351717) (lf 1351717)) (node (lf 7315628107) (lf 891816086688284732) (lf 7315628107) (lf 7315628107)) (node (lf 1080992019110461608) (lf 9002947947960004640806) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1171471) (lf 3211625) (lf 1171471) (lf 1171471)) (node (lf 102816082665643) (lf 138550679928886) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410819158163) (lf 738667307924226060) (lf 120410819158163) (lf 120410819158163)) (node (lf 8255332403) (lf 134148204101680) (lf 8255332403) (lf 8255332403))) (node (node (lf 117108525670533) (lf 100065222246416) (lf 117108525670533) (lf 117108525670533)) (node (lf 62125695639569) (lf 9298239996915272777818) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510733439131) (lf 747678905225494548) (lf 121510733439131) (lf 121510733439131)) (lf 1121531563521933496)) (node (node (lf 51131384569877) (lf 100066027552796) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001394393259) (lf 936838888822538276) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101304993) (lf 945846087204601892) (lf 15101304993) (lf 15101304993)) (lf 3162371))) (node (node (node (lf 11208417415) (lf 3350935) (lf 11208417415) (lf 11208417415)) (node (lf 56628003282983) (lf 119858310889516) (lf 56628003282983) (lf 56628003282983)) (node (lf 131405666967755) (lf 108858899685446) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584194661) (lf 828755797172748330) (lf 7584194661) (lf 7584194661))) (node (node (lf 13892968591) (lf 3408249) (lf 13892968591) (lf 13892968591)) (node (lf 59926672416811) (lf 2064508) (lf 59926672416811) (lf 59926672416811)) (node (lf 6241820693) (lf 6789167508031340363788) (lf 6241820693) (lf 6241820693)) (node (lf 13724936101522781798484) (lf 7674737350748855124028) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14429659287) (lf 131951059927056) (lf 14429659287) (lf 14429659287)) (node (lf 133053122240658) (lf 1004403881369075724) (lf 133053122240658) (lf 133053122240658)) (node (lf 53332555816989) (lf 1098959680723877908) (lf 53332555816989) (lf 53332555816989)) (lf 16846250171)) (node (node (lf 103914654638221) (lf 8265096193911231774748) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107357) (lf 1004413778718703654) (lf 12685107357) (lf 12685107357)) (node (lf 1876069) (lf 891802893421166628) (lf 1876069) (lf 1876069)) (lf 3457297))) (node (node (node (lf 5033385995) (lf 3490127) (lf 5033385995) (lf 5033385995)) (node (lf 1035927981128999046) (lf 9298276000423524368428) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5436465169) (lf 945870277333106768) (lf 5436465169) (lf 5436465169)) (node (lf 16175194287) (lf 936849882931986480) (lf 16175194287) (lf 16175194287))) (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (node (lf 59927477723149) (lf 131956428636256) (lf 59927477723149) (lf 59927477723149)) (node (lf 12618104422856248573974) (lf 8560117989505461846028) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147495) (lf 8117504252211544850506) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416393367) (lf 113259898847256) (lf 12416393367) (lf 12416393367)) (node (lf 1107986675685277846) (lf 1099000914021089292) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 123709890978005) (lf 9002947938064399990804) (lf 123709890978005) (lf 123709890978005)) (lf 139105067245757)) (node (node (lf 778267) (lf 1376296) (lf 778267) (lf 778267)) (node (lf 1507488) (lf 122608834625584) (lf 1507488) (lf 1507488)) (node (lf 7449944167) (lf 9003001990056021557284) (lf 7449944167) (lf 7449944167)) (lf 3359007))) (node (node (node (lf 3020038157) (lf 3539291) (lf 3020038157) (lf 3020038157)) (node (lf 7046897705) (lf 131953073193006) (lf 7046897705) (lf 7046897705)) (node (lf 1080987069898670224) (lf 120953527591004) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 70926083956785) (lf 1044946171204288560) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 7748434236364146507923) (lf 7600815242275805528080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403384971431) (lf 119861129461846) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101239449) (lf 9002947933666353479692) (lf 15101239449) (lf 15101239449)) (node (lf 66528306077753) (lf 990907373990936658) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537361547) (lf 8043708241229526974488) (lf 10537361547) (lf 10537361547)) (node (lf 12416524441) (lf 945837291984273428) (lf 12416524441) (lf 12416524441)) (node (lf 1826911) (lf 747687705345048612) (lf 1826911) (lf 1826911)) (lf 909407)) (node (node (lf 2214830105) (lf 131952670539816) (lf 2214830105) (lf 2214830105)) (node (lf 6107553867) (lf 936846585403932722) (lf 6107553867) (lf 6107553867)) (node (lf 66528037642343) (lf 1044926379994775590) (lf 66528037642343) (lf 66528037642343)) (lf 3326247)))) (node (node (node (node (lf 11074117765) (lf 3359031) (lf 11074117765) (lf 11074117765)) (node (lf 160535408869413) (lf 123156845821996) (lf 160535408869413) (lf 160535408869413)) (node (lf 893009) (lf 990895278490615868) (lf 893009) (lf 893009)) (node (lf 1925227) (lf 9003056034351061729318) (lf 1925227) (lf 1925227))) (node (node (lf 5301739535) (lf 3285391) (lf 5301739535) (lf 5301739535)) (node (lf 129205167038635) (lf 117660227125306) (lf 129205167038635) (lf 129205167038635)) (node (lf 133605361344659) (lf 7674584201973245181964) (lf 133605361344659) (lf 133605361344659)) (node (lf 16443662547) (lf 846777892263657528) (lf 16443662547) (lf 16443662547))) (node (node (lf 954846693886673028) (lf 116557896908816) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11216124826914795094032) (lf 14965792816) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 138003407855819) (lf 9002758786880050085908) (lf 138003407855819) (lf 138003407855819)) (lf 8389615707)) (node (node (lf 85837127663781805736280084) (lf 116558702215196) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001260044443) (lf 990882084351082532) (lf 138001260044443) (lf 138001260044443)) (node (lf 843877) (lf 1098968476816900132) (lf 843877) (lf 843877)) (lf 3260675))) (node (node (node (lf 1677860871) (lf 3227973) (lf 1677860871) (lf 1677860871)) (node (lf 100617059377319) (lf 138550008840236) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405666967695) (lf 936859779543466058) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389500973) (lf 846770195682263082) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288473613) (lf 3539321) (lf 3288473613) (lf 3288473613)) (node (lf 33538124898317) (lf 123159127523406) (lf 33538124898317) (lf 33538124898317)) (node (lf 14295916693) (lf 846753699786522636) (lf 14295916693) (lf 14295916693)) (node (lf 139104664576213) (lf 8560226102284798001212) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429642887) (lf 85772107743256) (lf 14429642887) (lf 14429642887)) (node (lf 31339772796967) (lf 909804096918732812) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 7748461254658811691028) (lf 68725718605853) (lf 68725718605853)) (lf 68727732084845)) (node (node (lf 121506572181645) (lf 6420241649148895789096) (lf 121506572181645) (lf 121506572181645)) (node (lf 12684992669) (lf 1004423674323501094) (lf 12684992669) (lf 12684992669)) (node (lf 7047258149) (lf 8117477209723059650596) (lf 7047258149) (lf 7047258149)) (lf 3293461))) (node (node (node (lf 11476770955) (lf 3277139) (lf 11476770955) (lf 11476770955)) (node (lf 3288670247) (lf 113261375242286) (lf 3288670247) (lf 3288670247)) (node (lf 7584096337) (lf 114356457824336) (lf 7584096337) (lf 7584096337)) (node (lf 16040911023) (lf 909830483788398640) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 83572547584016) (lf 5570207763) (lf 5570207763)) (node (lf 103915460010125) (lf 117659958689846) (lf 103915460010125) (lf 103915460010125)) (node (lf 16577650887) (lf 8560136003903971360780) (lf 16577650887) (lf 16577650887)) (node (lf 16712130803) (lf 8560280153176907939914) (lf 16712130803) (lf 16712130803))) (node (node (lf 12416458905) (lf 123155503644696) (lf 12416458905) (lf 12416458905)) (node (lf 31339772715033) (lf 1004393986301149204) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733455517) (lf 8560280123490093989908) (lf 121510733455517) (lf 121510733455517)) (lf 139105000128700)) (node (node (lf 1319067) (lf 119858042454056) (lf 1319067) (lf 1319067)) (node (lf 1468229559387799623) (lf 115455096930352) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 6912794663) (lf 765703199339659302) (lf 6912794663) (lf 6912794663)) (lf 3522847))) (node (node (node (lf 95117487743115) (lf 3408225) (lf 95117487743115) (lf 95117487743115)) (node (lf 128105521160359) (lf 9298140893534214635566) (lf 128105521160359) (lf 128105521160359)) (node (lf 63227757764691) (lf 127550597431391) (lf 63227757764691) (lf 63227757764691)) (node (lf 111225898279995991730552880) (lf 1044949469739221040) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 46731190542357) (lf 9297915697060171284496) (lf 46731190542357) (lf 46731190542357)) (node (lf 130853629149350) (lf 123159932829786) (lf 130853629149350) (lf 130853629149350)) (node (lf 123159665344664) (lf 9003056020057410568204) (lf 123159665344664) (lf 123159665344664)) (node (lf 13872528070710259417144) (lf 9003056064037875679324) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14698111123) (lf 6715371533333206204444) (lf 14698111123) (lf 14698111123)) (node (lf 1116994424628641944) (lf 81371108990996) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 778319) (lf 6936741473815424745508) (lf 778319) (lf 778319)) (lf 2056431)) (node (node (lf 6509830169) (lf 8265069178910537269288) (lf 6509830169) (lf 6509830169)) (node (lf 129207314800843) (lf 122607492759602) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282196226605860044900) (lf 801732000385220646) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3260715)))) (node (node (node (node (lf 122887) (lf 3522871) (lf 122887) (lf 122887)) (node (lf 125905424130181) (lf 7822239236948668891180) (lf 125905424130181) (lf 125905424130181)) (node (lf 761869) (lf 909835982755938374) (lf 761869) (lf 761869)) (node (lf 7181262891) (lf 891806189405732906) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731956875) (lf 3482023) (lf 9731956875) (lf 9731956875)) (node (lf 1053944579064430763) (lf 138550948364346) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1089990970819895442) (lf 9002749775282748817420) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16846315731) (lf 909828287046959160) (lf 16846315731) (lf 16846315731))) (node (node (lf 1677910035) (lf 131951059927056) (lf 1677910035) (lf 1677910035)) (node (lf 63225878470707) (lf 738667311078342668) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029675210) (lf 828743699055116308) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8255135803)) (node (node (lf 103914386186389) (lf 131951865233436) (lf 103914386186389) (lf 103914386186389)) (node (lf 1126003273486385306) (lf 122606553235492) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1594336947366314084) (lf 828752498637864996) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3350935))) (node (node (node (lf 145137145610246) (lf 3162439) (lf 145137145610246) (lf 145137145610246)) (node (lf 127005875314855) (lf 8855392013067104190508) (lf 127005875314855) (lf 127005875314855)) (node (lf 8781650092566125297862) (lf 990902975072010314) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211023) (lf 990885383758381098) (lf 7584211023) (lf 7584211023))) (node (node (lf 82209907429036952849072140) (lf 3391869) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 26941055082509) (lf 131955623329876) (lf 26941055082509) (lf 26941055082509)) (node (lf 16443482325) (lf 1044912086343614476) (lf 16443482325) (lf 16443482325)) (node (lf 9298276040563618513108) (lf 1044938474891575356) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1677910037) (lf 94568200896536) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730988573316399126) (lf 1004418175020449804) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389402717) (lf 9002839851673342902292) (lf 8389402717) (lf 8389402717)) (lf 68727329235005)) (node (node (lf 8117288054694580748428) (lf 8855211866882985787432) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516155) (lf 1098969576328912934) (lf 516155) (lf 516155)) (node (lf 958565) (lf 8117504231320823922724) (lf 958565) (lf 958565)) (lf 3424537))) (node (node (node (lf 11476885643) (lf 3408215) (lf 11476885643) (lf 11476885643)) (node (lf 7046766631) (lf 123156980039726) (lf 7046766631) (lf 7046766631)) (node (lf 132506252353743) (lf 990907373118521426) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946281) (lf 103361341259824) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403094675) (lf 6346382602065745772560) (lf 10403094675) (lf 10403094675)) (node (lf 103365704188044) (lf 123159127523406) (lf 103365704188044) (lf 103365704188044)) (node (lf 9076798001593970114710) (lf 8117477196528920117260) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 9003056054142271029322) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946378251) (lf 113259898847256) (lf 1946378251) (lf 1946378251)) (node (lf 1405154423445192728) (lf 801722103908155412) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 139103322218653) (lf 1098959680724369428) (lf 139103322218653) (lf 139103322218653)) (lf 1056887)) (node (node (lf 1269911) (lf 6863008542915004121128) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 127550328922160) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257831) (lf 801731996492890150) (lf 15638257831) (lf 15638257831)) (lf 3260709))) (node (node (node (lf 95118293082253) (lf 3514795) (lf 95118293082253) (lf 95118293082253)) (node (lf 1044936279962468516) (lf 102266795671606) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12470404365078758055954) (lf 134155384815724) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16175186152) (lf 1044950569250865200) (lf 16175186152) (lf 16175186152))) (node (node (lf 1243039678521843730) (lf 6862963493724590800912) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 26941189365777) (lf 8043735292514105196622) (lf 26941189365777) (lf 26941189365777)) (node (lf 136354475966616) (lf 738671705970737172) (lf 136354475966616) (lf 136354475966616)) (lf 136905775554745)) (node (node (lf 8043618171440365453450) (lf 6715389547731715719196) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 94902964506261946789871642) (lf 122606552743972) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827023) (lf 765702103854563364) (lf 1827023) (lf 1827023)) (lf 1958111)) (node (node (lf 1319069) (lf 6715398563727063498796) (lf 1319069) (lf 1319069)) (node (lf 128656686538890) (lf 936849883938816056) (lf 128656686538890) (lf 128656686538890)) (node (lf 132506789404841) (lf 846767996659007526) (lf 132506789404841) (lf 132506789404841)) (lf 3408175))))))
set_option maxRecDepth 524288 in
private def p33992 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1332267c575099d10ae2bb842aa11315c42c345838ae2160a2c2c5710b093f3e2f48fce9fd307e47f450098c3e40227ebc6a31fad3e962bd8fa49e73006479c44478afe111a28fc57b0a3d11062bf8440887f15fc21f44458afe111226fc57d09bd149e2bd85268a4715ec29145218af61482292c57b0a4916562bc8594a10f17247ec4fed83fe3fb2842c5c50d81420e065802b049942060a488790f7f22cc3df507f8492093c2f182f8a0fb193c17c507b8b521b0283cc81d10cb21fc432481b9166206a83bc02b03d541d6327867ea0e7080c06550718492092c00385a1044d41be35688a987a220ec454506d81aa4112835c4c1022941a610283cca0cf1edc45442f38f020bcc0f55065806617a41f550638156029c00950619a52396c0c58cbca0bf028c7ab505d82c2065a82dc78b0a7a412c82cc1f31102065c3e6c8310f99415e0b4871f08ea141a82ac20302b1162e2b8858aa0a715f42bc84f4a0a3177c308504f8c9619242d6504d90f222c645988b0a09715c40f9853d0b0d41262ef860c99cb102c2108ce49de3356c2548ef0a08f1dd43aa504581fa41067fc83d098d71a8c8204b7b96f612a463550439a5e12a4741504181da127281fc6290b5940f630e80490b3e0a2c44587fb905e1fea81dc1dd03ce056281cc0e3093d40de2be857909f140d62bd857d093140ce2f385e30f01323e0fd8158859f0b141678c8ea063038c24e502f8e4e0e72816c5d3004a17ec021902b91221e9e43987a6a05317741f3483f8bbe092a3fec83f0ff9409e393839ea04b05c40e150238c52018c151502183fe0f1a658c5c9045132b66568cb319620abc66c4cb39dfa0aac6594cad995a32dc15c8cc09e2b0b0c78a501f8b6a17ea80ec2f72037195c32985aca03301241464cdf99be40642058cf0a033102466f50178b6a0f4280ac27320270d3c1284cdf99c6107466f501180320442807c26d04ae32a2806c7850e8d402e34a869907414026028828ca00f0b5c800483b90e620ea802c5c90d813da606b84ab1ed23d8407e47b790e61eda801c0170441400600b82289fff1c2c2618155022a0eec3614ffd8ea63fee25f86c29ff320f43dcc82f0f713fde2d385a90e653fd62d185a50e653c962f48f249fe708341e54ff1841a0f327f7c64107860c1c04a82e69fdb0eec1e64feb8c8218cc33a4fe98ae21e3422e85889fcf08241e64f3f80fe01e479f802b00253e062dc8f809fcb3eec3c04fe38afe15f41f54fe184163eda7efc7030f013f76028828a901b22e44064fdb8c6a18c45254fd98032089a7ebc0ed09410cee1e0833a9fab1e8c41a4fd38b8e08927e8c02d015e0faa7e7c3411e493f362e38fcb85a63f2600b82249f8f01641fe4fc58afa3cac009816d03d53f0e46587fc9f8333fc12a8d0e9f7f15c42c481951f7b21dc3e3c8c10f8d3eee39187210b593ee61048fb78146032a046cd8d04aa37a2044c089001202327dac05907fd3ece73c840b1cd53ec61b383ce99bb3374206840b19d93376769842119b93ebe31283fb0e5216b27d6c2551b853eae2e287090c19033610480cc9f53190411682e8888715fc05784429f4f01642004fa58e5212342914fa3883a107c6764ce999d21084773487d90fe21f27d0c20901953e7e1dc87569f3b00547a180129f371cbc7ccc6490f013e5e2bd87310f013e5610683ce9f271a8c076832e9f23028c0e3c209018907160e281d7038d3e3e25880d501fd3e362db82169f17175c01483dc9f1308547c3c0411f0b1f6c3d1c8bb0f453e0e32786809f030b2c10c4f7f804a3df609e80429ef71c9c3c04f798376022a7bbc26904293dd63c888329ee7020c0ce81a903d53dc61c681ea912722ac4494f6f8e7a1aba3ccc799114e1aba7b6c6e702720d3a7b5c4ab01ae03fa7b4c5c104313d9e0f981d50b0e1f3c46588749ecb035c2414f6381fe3d863ef87b5912e1ed27afc6fb0f011f063e0887f11693d7626181149eb719343404f5983b6076417d877b06a13d5e32782fa9eab0f0409186d3067a3d4e37b8817119622b208dc5c70445045608d800b02293d4602b80829e9f1c043c04f4d8bbe09dc7a5c3471e9300bc1274f478c52018c1ff4f459d2e09cc6ff4f4381be03740f54f3984e608823f2cf390fc9110e32c84429e8315fc32c84469e7f06740d4807903d603740428013033a06a47804f3d9e5607aa3f7c57f08851e7e3cf87ee908b21cc422483f919622623c8c791107d3cee41f8f39917222323f9c8b90fe53cde09781ea90af1e6442b4f358ba60f6a447c5fb0f2b1e5444748118f322042420c79510811f9e45d87e69e6722e43f247f591561fd2798c0e3096e0462797c87b0f5f227c3d74f2d83fa01ec0df4f2b826604dc0094131826a04c40094f298af602940508013091e148c290862507fd3c9e095812900253c96019824e9e470ebc790c1ff07993c7e41288cb11791b26070832e8d871b242d286c29e3b3c6c65682cd1c513c6e16082bf055232ca78ccc8f1b2a0aec6b94f179baa365c1638c9e9e2b0b1c1568e369d5b19b43348eac9e270384788c699065d3c3e0b7817308013c3620684211d3d3c2e0ed81e103853c262d4832904a13c1e2268f0595f21164497444d88ae113456f4f0380563c0601781ea9dff005408c4efd859e0b1415c8cac9df70ae416282cb1ae5) (ReplayFast.packedGroup 6 0x10342108ed881cf03ac07381eaa2cf121c27e49b58a7e150429589b4a2cb0b1c6e651638a7e150429c89b0a2c3001c006808aa2bf0d8c7ca515d82e207aa8adc5530b2945660b8839ea2af19640578444a27f049c89f50bf8542016c02b80c89e5f1c7c85f49258896116449247678d321b1230ac54b0c621e140f9845721f21d9c85b46138c26168430a40bf9e5e02fa8aac1270daa075440e833a820b041408680128f5f1ebc05f4fdd8ae204947ee858a832705841df81f122aa02dc0c951558f8a02d43ce514fa29e05dc1955153804608d28a0c6592281453e7c9914f0659454631382a28f931c5c3a4419b8f92066a3e5c7cb032d453e3508522a29b10a48a5c84d10f5452629d81f7211d451e070832aa11f42248478746a28b207c3b951438942131a85bc787216d090e17d823904860dda8a0c0af05f544fe36a833aa27b110c8119098a277003c08847bd8f7a064a428c7cf10a144e61b183cea26f231c0cc47cb8f9620aa3ffc8270ffd43060b0871921820662848c155022932ce319830d08ba1e1c7f490910ecf21ec3b38cb2a26b231c3a35133802a020a898c3832262142208ec3bf104a1e741c0811d06360d3a898c82f10553f161d68fc4a25f0a3c84cc0af213144b63cd87f8a25708ac2f68280a253423c844512783c2032a892c03109b217941f4512382fa0e72890c5a30b561b1288fc5c90445447611082230012168c1504327852a0c9a3d6c7ad0851446e07b8194a23321a443b51178b921b1288ad0e107a1444e04b87b0a18739e41658d8c9f8b0a3c1e681d703b6430a453c85d10ea162a193c32700251ff62e38610824301ec7e2411f8242047c191879790221e5a3e8c1610fa119d632088a70ffa19d287ac16d02de004a3e8c3a921e9070e0b981c28f5f1ebc3e8484b90d2212a888c7750eb1443e65e84091971443636f8780a2170fbc884c64508511a7634e8780a20f07fc8125105803208a2881c5fb22031e543ed50ff883e103473650fd8c4e0a923d6c7ad017d43ee0f890f9219b0ea486650f98a861e1c2c450c3a1861ddc1cf50f782c243d638c8382a1e7149c7c9839c9e6f15f479b50f18212040c00950ef815e11a2848c78d21223fa2876c22b04f943ae2a08071214143a617a82fb0ca60a8a873c16121cb06643e388770b0942d62be90b4a1c7085c870c7e31079437e10190cb03ca056286ec71f07de142286dc07d019943660988350a1af027421541cd8a86073286ac7310a4d22ae102836f079d07360f9845d061a01ac7f488ab10f607343d780bea1a701f403b8012a1a3149c29284870ad9433e16b80cca19b05842a181f310ee1f1c0368198a197080c06250c980160cba863c0150109431605080caa1870a3c17c509b8c621e142a581630e2e0fbc3a4909b0a111f263e487bf029143063a488c78f9a231a85fc1690a1142f614282daa1770a841d050b98f0e14fc31b90b7a122162285ac6e70f0142ce2ef824c8abf08042af8594a15f05cc292509d8bd20fa284dc82f118922ae0f990ae9133427433a42e78e3222ac320828711323f0c412909b05cd1d860be87310a4919e607b81968ce719e43b08672a163028c17c50af9fd242b67de8198a157028c83e50a98b8a1842853c1610331429620c8cbca147016404550a183323ef42c4509f8e4a14923dec7c70f794276450858aa13707341c148a190fa22823d6c8490f59426632c82f8a12f1774308509585ae400a849c857107142463a4908f912e21da846c25f1b25422e41d87d28ff71fec3ea5057803240562e382269fd7221443a4fdd8f3a21d27dfc1ff079d3ea610283ce9147075444447b1817e19d43d888a29f4716fc8374f99912a167a7b9c64d0d053d9e2df8d969eab1e1c79fc54321113ca665f8e8b0576389a674c0a705e932ce44e867491a7193c17b48d1905a2202467c0ed0d460cc2466c7470b721d22465c0151e7d232604f8f28918300547b948bfa02a093245dc5711ecd22e60f98fbe91670b0c65945878f16161a455c7851fd5229e1828fa8913f0d6c7aa487f9f4633a2439c57320ad21b63918f98859f0b2c16748318c3e3f72173c3c305cd16262b88588867b0f0419e42e987860ba219fc3c1067d0ce61e0833885d70f0c17545098ae61422214c57708511f3e41887ce905b20c4416481f9062207a401c83110051ec641887b083ab21fc0ea47cb90fe1f2a427c87f109d20be43f886c82d720bc0b54005905e00123f1c82f0fc51ea641787a8902b20bc40a479b90e61e6a3d5c8730f5521664398858913b227c44e484d913e2132430c8b310c1225e46088be90d3230443448279182209a442c8cb11091e76465879c90cf232c433485d91962172424c8cb109120964658824902f232c40b4895912e229a411c8971045202645588088c8f22ec323482191762082403c8bb100d1f5e45c87d68f1f22e43c748539172214a3b9c8d30ee5222e4668772911323443b94887919e1dca442c8c90ee5191e44a86468b3f221c2cf4883910a167a3ebc8830b3d1f56445859e8fa722242cf41d58faa07523e8c7d303a91f3e3eb81d48f871f440ea479d8f9e07520b5c7c302d500163ce80048f371e6c00247978f2e00123c9c79300091e3e3c78004870b0efc1c2437f877e0dfa1c0c3bf07010e0e1df83828a0f15cc28344cd8aea)) (q (ReplayFast.packedGroup 6 0x4c0638784fca1ef07dc3c5908910df413437b486b8af620b67b586af0d1f060497040058d161ee42df8f8f01aa1abc35681ef02c61a3c19283230a6e141c1d4812310d621bc40d882d0f9e45dc00290f6a5ff15e42be856f0af615fc5868b05024e463404d92fd90c21f0a63cc68b0d5d31162609036968f2d1c622840b18f14bee16b92daa5f312dc96452f782aa1c3c82952f5a0761c2c82947998f3220e2979c57d0af615fc1fe83fb00224b8e2d584a0968f15ec2bf92e31f8e2d1a978c00d117d4bbe16e92d2a5db15e42bd8562930b06444c252eb8e7a286a974c57b0afe4b9e03186290805159e3a98566a5cb1a6419852e3884231e2970c7350ad14b7e25f87568137026404d878ea5bb22c437b52db8b92400296cc57d0af63f5a96bc7790eaa0ee49695067a0ce1aba96ac1dd079d4b4e00c8cb08cef19dc2c448a1a09a160a33bc8a10ced4b46059846ea22720f43d4911324654b3e1718232a59b038c25052cb83ba0f32595c57d0af6033c06b80d5167e2cac35184a0a59315f42bd92c0a58f038480852c5894612c42548b4f167e4b0e34b9034a583038c24d526f8bf249bc0205113906a1e5441e87a910661e442e99259253600942fc80410c7e0c340fa9112966b2cd48328b22a21f1cc40be839ea1ff43fc887468f8d1e1c64192509d840a0dcc1e745878066427229dc5710a761aac2c3904d0de5490e0739242a43309b490c52bf86823c2419752bd8bbe4a6295dc18b1ed54ae637185aca56f0a8495ac5a704994ace3148400a563163423352afa54a1e02956c1572557053c0f552a98ac605cc2b652a782e6149a952c4ff0db613da951c335065d4a861348f8ca53f0e1c198529d89ce158a94dc5d3004a0f6a929c5d324a54a661a0824ea52f1c9c3ab52958baa454a949c5d30bf54a4609e84f6a51f0d04197528d8c622ba2945c4c909f54a2637584faa50f0184031839ea2d71b9c8b552858b46168421683e7250700341ff52818022022a93fc50b207149f61928f8f07521aba93dc8ad0ded49e60088086a4ef17043458217064620343ec52758e163ff2939c0db0d22120a938d2111111000e0018324a4df0c1c119526d8e161b12935c70b0d85205619288150fa9009e2609090800b01340138004a4d3168c2d586bea4cf1e7c41e52658b360c8a931c145208949860068086a4bf002c0088084a4bb095410b4f6f89561a247b7525b85c60c4a92cc5d3004a17e4020845507b5494e0129252a4af010492ad02b0bf1494e21383daa4a322342fc524f8ba617e2499c4271265493634b849ca4971a043055249836a022a923c7070c153f567ea83d0a48b0f447ea8040a48712d424e47fb827a411230fc61f0ff64022920c26f107a20d43d4879500860d6c80f523f8d8a1bac80f48638f4e48ca426c84d10c548f609291690f831f040a4523b8cba17e291cc4c902aa13ea91bc50b093148d6258906ca45348a410b5233804a010a918c70f0dde2ab2917c14504ca46a2916c5ab0d8148ae34b80e3097a1272914c7db0f2a4782913d115042d1eb63d68216a44b00940a28042a4470cb419585a9001e0942910c0570549487e2c68470a43b169c12847ad882e108420585d3004a1f643f087db0f221e9c3ca8f35008601042fc81f5012e199432f87aca43718a403182a4a43319942fc521784e63f62881c5b722063e3290acf850085484e7c28214a42315dc04e81d4a41f21043c9520d81aa47a2905c8590fc148263cd87e0924b249456f844f1259481e2f4803304a148160a291e8a40700340425201885a3d1a1ebc5d307ad47fe2858fa6a3fb199431c51fb8d2e1afa8fcc783113d47de44986389007200c3b951f588c6032a8f9c0fd20ce1ab28f8c5c50d8947be0db8efea3db015c14e51eb831a03fa8f4c0fd1ec23e328f3c5d323cb00941ee51e381fa3d8410b51e18ba6407a8efc4d12061477626891db8bba0fa28ecc69123af036c24051d581c6045a8e9c2190d5a474644a87dea39f16948e6c00b044d472e83c84cea3931a5c81c51c78b92089a8e2c3bf0e3222128e1c993155e0ea454850e1a1c208528e0c5a907ce125624a84dea37f182433f469d8d421a728dec7190e9146ee2c68468a37301b40f88198a36f082c2328594a36b1adc35e901aa3670be417d8293047616b2884c09d221146c63bd867ea35f1b4409284cea29b07e404b914d0b1546b610283c6a35709942e091a980863e1410b51a782fa1cc4291508f8f0e423a8d2c09f0142004a8d1c1610e320e028d0c20d0b29467e3728352a33b14ac1f7844b1d9d466e1db83cca3331b54093833ca32f08248cac371079d464e79190e8a3230eac14390f6944f0eac1d48a26a31f150c0cc518d824a1b44266518b9b52098472f518983de461e2a590c0a30b3a2c1308dd0a30709946c951818b860f42860c3a9218145fe8bf8d9d04c2394a8bfc26d04d236128bec87910f622c444e86f70ed619c240fc58b22ee207c440517b896a137a8b6c00701153e7602b8f9c9fb7015c0454a49a2da3f6c524517983e6058c29790ada15a42228bbc35b02461b4c19e5175a2ea0b341638d92a2eb32fc1608c9aa2e745cc65a82c1192145ce16682c71b0945c666882bf1b3d45be6e88e8b057e33d28b6cfdb0c6e2c428b5c13909bd42de38b90b6a2d31b443794ed999be) (ReplayFast.packedGroup 6 0x13f2618c5ed25f2291a60ec6170c3629245d74beb81c204625d5c5ed00e62cc452385790afa15ec2bf84a325922da45d59065094a2ff46154bab8bda291c25192c916d201cc59885790af612945fe8bb696f31a44191848123321b548e545f181ae03542f88b690d46165a5abc57d0afe2eaa58cc2690b6e4814000922e962315e42bf846890cb0e1c83f45f18afa15ec06780d709422da22e8c57d0af61a243458b691fae165e2be857f16ad0d8613482168133174c2ea8c310132128c19ec4b109524c549618b68813330c42e985d506c20d5458a85d10b2e166c2e6857d0ade15fc58c93150e160f44419883d10a61ee42f890651fc6007419e8ba725b22da406b84830902411407f878f02c60494267814316f2026497e45f19862165c1b085d30baa2c6498a870b07a220f43f18833101a0d542e8859b0b9a2eb460e833d17d61a641978aad001e17c4127821704e62c4219ec3d11066214c40685790afa03548228323027a04fc19e84f9103a12d44328b69099e120260ec33506822fac06a8322963330c460e8b110ba617541b085d10b9e165c2cd85cd0afa15fc83786ed0be22c641f18bac96330f4441c88950d5e41bc1aa8b150afa15bc2bf906504e62c64443881b18c22fac19c8341139531861e88833101a0354191917720892c66139857b0e2e275a58ac57d0afe2c648328b14983b165c2cd8c1c9863174c2ea83610b2e166c2f68773148e2c4497c8a7716d24c542538c1da0de0f442f890e29823474410b4bab982241945d54bfd836e15925abcbeb20ca2e9a1b0c5d50ba62cd42bc857d16ae4b641b080f120762da406b8bfc96d315f42bf8bb520ca309a1b0cc1d0baa174c59a826f16ae165c3bc85ed00e61dcc5238b3116222da40708f130986005409e83350232085c0da81b70fbe208c1b086eb0eb21b0a60ec5d50ba62cd43be85ed24624c525e1c5790afa03c481d84fc96f315e42bf8ab1156e12fc297931096af2de481d8b570ba6175459a8bc317d603542bc857d17fb13dc2cb84a324c52f0e2e68b7296f3079c3be834f0baa174c59a85970b9a17b4078840f1622099c5b4813d042e1f843d38b73175a010c00e8283049d2dce2be857f07c52da62bc857d16d2130c27b4b698bda15e42be877d26012cd62be857f17fa41945d44b318afa15fc59a4b259e661e82588c57d0afe4c72587c057054129de3858a7694fb1ea44234a79804646a253bc155098640da523ca4716f129d62bd857f07e60fc455a4a4780e62c742bd857f148e101c9838b6c949315ec2bf80590805291e7e38b688ee7103c5bc840f0afe1dcc2bd8fc708162da23e6c1b70af215ec2608564881f103c3b981b70af215ec2b284c1081d1eae3ab85688ee7103c0398b1d09821dcc96a87ab037242423d5c7790af215ec3ab85628ee70774993440f8ef21dcc20792d70eb1103e3b98073081e4b543d592cb0efe1de40f481e305ae06d480390951e720bec1de85a30b4a22ac1b190110d92004485d47ab968e1dfc0f485790af62d0c5a5873b0e822d3c59885c925a60b4490b82f9164a19fc5938b2305c6199453a852d14f1140e19783a0881f1dcc0398b470efe077433f87cd081e1eac281861f16851eae0ee857b161e19945a5861f85ae0f32281c40f054e15f42bd8a470cca2d2c3d582d705a64c2460e8bc91892140c7eb92cd17ee1a1c1bd85b50c3d291e2bc8a46881f15ec2bf8b2717ca2f742078fc717a11f363bf867f168e1f3496a4a478a562c423e6c01919621dfc0f48f39220a088417d85af0b46169412992cd0f9a31c45ee8c75176e31843328023094e293453e82ff24891f360f4877f05f615e42bd857f07f61f3452385030a562922281cc490a06319a523ca47161e0c0453b47cd97a2103c5f2477396e62de40398b1d0af615fc7e3840f16d1159e25a92c2883712e49614073884201ca05dc7cd0ee501ce5a385b5168e4cbc5bc8073173e4bcc63392e917921eac032857b0afe0fec30b85a3017620cc1e8841f094e31c463f856725dd02ee20d82a7220901ce9978b4700e610845bc87ab01764bcc63347ab8afa15fc2ea85d3186102ee3d592e9017616dc2bd857f0836185c1fd47aba5d202ec3ec8f7688371fcc3eb90190d221a241bc8bf7261e31fa039d32f25d201cc5e140bb859a0acc5e44073a65e1dfc2bc857f0cfe01cc5bc841b08ce2db2039c0730842107c63840738efe19fc5a384c126521f7444987e10f560afc2db85790af615fc1fe85650ac60fec02381810e6a185c03980b3017611b48fe8c58a65f1084996c40d18914cae0708110a65316dc15f82630429109e21383daa64f159c1e6532583021592991c5d50046097c1194f778b6e3dda990c5b7042930c661890651779159e0dc85790af613142b3531f89764b2298ec5d50ba62e265be906517114c6e2539016988b05546224b578afa15fc2ea85d316ae41945b2531984da2f62428c851085111ee23d83d50f1d4c5e2da82690bf54c562be857f1782419461a52cd8afa15ec96653138af215fc92285f90166197423652f78efa4bdc98153118afa15fc2ea85d3176e419461552f5a5ea4c0a939c50324e54c3e34c930d81c20cc2985c5c304314c262bd857f1f8d0f6e01485d707b54c1e3bf85790afe19fc2335305893640d400785a91fc54c0e2bc857d09ed))) (q (q (ReplayFast.packedGroup 6 0x20f43d488330f2203c435380252536496481d83dd248a18fc81b9169012e12fc45a8185109e104421444cb800a02642da85ed00e603ec1e888350f2a17ec2fc8789107a1ea441988530f2227e406b86a70ade2c545898025253648cc1ee92450c7e04fc0a184cb22d2025c45688b70f9e2214282868d09052c5600285b50bda01cc07d83d1106a1e5441e87a910661e441b08273149302642fd85f90f121a9c2bc8025246649641ee814322d222d443e858b13b127e621180050b6a159c35380990bda2cfc03980fb07a220cc41e88350f221ea43ca89f9149217ec2fc8789004a48cc1ee918d158745a453ac85d115929262b3931893f317b403980050b6a03ec1e8883d0f5221ae137922488470014211886b01f6159c4fc85b507a220d43ca883d0f5220cc3c88099004a09b492c931318a127e62b38bd890d716d42f68773148e4be453b8c67172a300413387ac884700142f6842310d627e45238a77173e30241338a4893f321ac2118a7513f22e7a53ac5b501f60f4441e87e3042e2e7a524c5b50af215f42f68a47098629d45cf49f984c62f92435c423000a16d41b085ed0ee603ec1e8883d0f52005c23c85c9044e094c9128c0888f31724435442386c2108c23c85c9002e21ae139822688f317b42118a77148e16d407d83d1106a1e5441e87e30f72035c385806525960e8c2f6877f0cfe15e42bd80ff08f22ab42fa8acb159e186e3c5917888f3026423c4423884609bc2f8c26d1799108e00285b5013217b4211877301f60f4441e88350f521e542fc8665244a2f32211c5b50132108c1e8883d106a1f8c3ca84798bf2199410b8b7e884700142f680fb0846291a23bc1b71eb9108e25284a30b6a026421185f10fae15f42bd847708f22b0a2f8c5790af61f6410b8bfd1731108e2da86170c3629243d68b8c86c302640f3877d0bda0d840398773148e2c8c5be92f90b6e2ed421185f114ee2ea41a882671e262e9c3488217177a1f6460e87d68be3129c5e044238bda0d84523807316461dcc5be92f9176a16dc04c842317821a241e888330fae30745de44238bda0d843b98b7d148e29dc5d4826709861dfc9838bb10cfa2ef413f866313f10d8607d83610b6a41142f88bc1084603ec00285b507a220d43ca81e70efa04f481b86eb0e1647845d4835106ae2a122f8c42301f616d41e88839112a17c45da83610d124114356813d186121960048228884703ec2da83d11072225441e87b90be22ed42118bb7097e2f04344857910d5108e2bd857f08122ebc7e38bbd08462c8a2f8c0fb0b6a15f42bd8fd7174e0d842bc85f1096a2f043459045196241ba2f8c57d0af213d496190350dd62f04343906e86c315f42bd80d701aa2ed47eb8ba6867b0d040f4886481f717c407d800509464b0c2db85790afa12a419e826906c21c2c3f084f90f4e3dfa2f8c0fb0b6e128c0788005013215e42be857b0afe12c45bd8bc11fae126c81a8bf9019e004400785a90d0e16ac2018c4d0be20c8c19a824f04a629d67f192288be3204453a859e81f717b42f880fb09622e8a07dc4a301e215f42bd80fb09622dec5e082730936473c81a482d8b4a089a07dc4a301e203ea2f8c4a9094600149618b95176a16d42f8833d980203c481d833c8be3128c96185c904e6089c00b8c670ba3108496245978b9249b219ed03704de0514375902c831321143f04185a44a301207dc5790afa1df481d870f09f100162da833d030a2da425a818516d215fc2be80fb20ca0cf425190171072225441e88330bda2eac5c48773000a12cc5db4185830a2eac5c485ed0ee60cf42519017107a1ee42bf857d01f641942e484a30be203fc25f8b31176d0616239833d0946405c41c8895107a1ee42f68bab17121dcc07885790af64c5426385d1105903ee19e84a3202e20e444a883d106617b45d58b890ee617c407d8005185612cc5b481850b2e41145d6833d0946405c41a87950bda2eac5c48773013204f40a28b3504e60d0479c8376830b405c4198853101a498c822813f16f1001698a87b9101a128c2f880f1162a15f42b7857b0a52131c2398fd70ba2165c7c7906f208a1abc1918185031200142a192fe81f72eb419e84a3202e20d43ca883d0f7220cc2f68bab17121dcc04c85c9096a2da425f90bb185603ec0a28b3504e6089c0048b57027a0ddc1a0859696af214c2bd857f0d2249cc3eb8c210c2e100a07dc5f101f62cc60c7818d16ae401c598433d8bda2eac5c48773067a405c41a879516e602642bc857d174a13e479cc6eb203e09b45e74ba58bda2eac5c487730be21fea5b9cbab171217b43b98ba5262a172479c9017106a1e5485d86c50b522dca85dc0990dd61c2c80f826f16693ce680c84a916d12e9680c8b690bda2eac5c48773095615fc2be90651e7209b45d250198afa15ec9824f398af215f479c8fe38dd613d279cc0990bf63ce44484b898afa15fc5c44c318dd640da5d5cfe317564c546188b6904d216dc2bc857d0bda13dc97b813d148e17c425591e29fc716dc1b084a30fc23ce641d9016975709a42f68f39148e2eac10784c314ee0a0c4e94f3981e23ce425192f49e7309a42f89205166a1c2c2bc857d18ea09a42f891e8986330c42b39314986315f42bd8fd70b2e30c425882691f1a1f7c44a868b0b6e15e42be86ad241a32c63758c75827a) (ReplayFast.packedGroup 6 0x16942d188dd130633a4155910b1afe3a4602b89f90eee0f34790836303ae082404190c9073933a61998cd30eee1d5c46e89830b4a33a2719c6710dee22c444d4d6781460bd2674c777079a3c841b181d70412472c1cf839d065e002c7a891a91939260e3bb87570b8e087c4c182c3055633d472083cd1e4208247a849838b8e087c1e68f210412260c7a891a919e9260e0eb8777073e466a46ec7770eae0ccc66988dd0666334c4c18dd119ab1c3430949838eee1d5c2e389b91306095c70a4983930626e2669cebf0b8e36a2199c33307910eae177865a866717b42d1833307563a4416282af19a6442c6b38d7699a70eac1998e91058a0b1c2d1877704e6087c6748cd521f2468c2058cd299ab38cc20b8cd49c67456402b808701160a84718c0a303fa032a674c2af058a0b1c2d184171c6633a42058cd313f238c264ac421081632521d5c3330bda168c50783ab0b9236a488582ab1afe359e02b82a105de09f21d5ca0f066617b43bb87570b96094c1aa85a304e6087c8ba8f4521f2468c6b382c3075632ac186830122893d1612987771e8a0eac336830d060245147064f45843e094c2d18f451d7210648c78cd8a2eb09cc12983550b4645d416182ab07560c34180918313f245146555183a28a37728bac2530b4616bc7a291830baa38dc17191749c6738cc4fc8cd4a39f015c04351cba33636a28e4c1d703c203128e0cff108d946ce770840d19f1468e2d285a30eee1dfc8ac80570542022c04382f102e2030c8d151a9816e23ea8c7d18f22b133a62d185a1085e408c32d8ce907fd468e1ce915d068603941975159873e45640bc808aa337286c50683a91e4225f28c7c0570542021c17080b32289460e4fc90231acf33642068eb486670ccc8c18665231e096450c82c5055e359c47b8d76a31f168c4df910b058a0abc6bb840b082e27e46d190f91b49460e13683331b52168c2d789b922160aac6bf88f700ae35bc15085d505c245d6991916fa28a3ccc1869250a28b008c9918b25964a010287cc777085e4a1c1ff49fb83fa06f2199c3330cca1ddc2e487571d2209b431b89fa9d23199450c4c19885e3ed2199c7770b921d5c8b7833311bb237418583aa91bb0eac79088dc866745542e485af1d82350425883d1106620d4799879504da0ccc6ff85d526460c042fc4333a2aa35042d785c91d8212c41e88839112a20cc4068c1b183218ec11590f906663a4434580d5228945be13689b8930743e44c151459f460c9419186af0dda1b4c63087192289456e34580d5064943e62d285a30eee23dc87c839f068203a419743ab95a60eac790899ea217442c16282c31939442e64982c71b5123de2d185a12215237618683cd041223dc1d588dca2ab0064110514d83fa03128a5c0d50a0945260118833107a20d479987a90f2a49ba66accd5058a0b0c6764cd599aa0b1c75c510b85de093400682a0a1f31ddc1cd839d05de438e02f82a0949b0bbc14f4983879a3c844c1830f041223fe46f88ff0752241a513c3051465260e4c18a2714990cce2d285a106824a6400783329c6738cc16282ab1c7938ce75c82af1c6523260f088c8a1bb16d493145678ace490a85dd01b236542de2ba9154a0df1ddc3404fdd83ee3f72121c0ab048540f615d903ca0771884200453b8f0614ea81ac5b12431407e29690b69fc709bc9024f6388a6453279cd17522dd355e0f9918e874f1e1c8a442e7874e0b9a598c1f3166102fe0fc80be8d1b14bc3464cb187864842626c09d221530c60b490dc839b0eac0e64bf985762fe25bfc13516fd30ae12f9294892b1b7c24a4c1d8752468a604c4b723bd3016100915a97fb07cc87c440f81e2103a5ddc4bd23910d861b08bba97f3012430e828a97bb142c2004bcda1d20a725e0cf4302312ef62ec85db0f012ede0ff919a976b1b4c19d4bb184f6171c1404baf80ae014c17c4bad8b12452c2154bab8022002c06181b101092ea60b98522974f1dec3bb86a5209d2e96007813323812e662f083e6971300b40f54b7f847a0d425bec26b04de460a5bdc4ad0962355a5bcc5d504652dce12a9213007904ae819824f025641da5abc69d06612cd62bf80a503d52cc62979088965f18a4031855908012c8e1dc8fe6962b19442d64b138b2a075c0ed85250eee1fba05fc307012a117405f8fe894ef1a6435f4a4980c2144c20049f980ae0a8a453c7770ea91a360b1868c8f5b07cc0cb468d83e606622f8c78b22d11416345832289971e2c0fb88a72319108e0da805708230b5489943dd8d321b0219ecf63042d06163d287b501f903ee0c28423067a0f7400285b50bda03ec0398b210f5a2d2a07dc0050b6a03ea1eec33d030a00142da85ed0ee603ee07d83d1107a1ea4912433d84de06161b0818504a60f7438592cb1ffa17b453b8a470b6a03ec1e8883d0f7227e406b8423067a10441318b2723d62f72208c26d16fd0cf619e877f03d2079c3be85c908f2088c00382d107720be480285a9117d0cf634c8341065e0cb4007833c87bb17c40c2c4230b6a17b40c283dd165e01cc07d83d1107a1f8c9948bcc87bb06142da85ed14ee291c07d9226830b108c00285b506c217b40c28b21165e1dcc13980fb07a220cc41e88350f221ea43ca8a48830b00142f6807301f6132c04c85b50bda01cc1e888350f2a17ec2fc87890dd6)) (q (ReplayFast.packedGroup 6 0xafc66c479b82be1e6a4dfc7770efe1dec7a582f2926b24d44df8935061647aa49ac93513b5281640d8bb4937f4b7450c4935a5fa26ea481c0250bae08ca473c8e911ce26fc4818303140924361f380ab05e923d64b880330cb22e6246dc4c909f90cce27f84fd0966137a10fc21f141e0ccc2d185a10ef645d41e78a4b03b2081446d8bb111ea171c97a82ef149a0a841c3800d202523d65d8877b0506172438788f5195e243498e823724612436186830111ee08dc48448f7955a235c1ad890e91eb168c2d0877b05de38bc52648db94963e54474865911b6171c993826b11ee23d4237926e91ef09ac18688f311de11442378c9691b7292c47482e10b5e236c97a8f39264e09ac47b890d264617548b748db949623a432c8f950b9211b43bd8a4b079e081438788db1d5a3f4246dd2ff1b4e23d449a835d11b538be1c392f1054132be6578cd1055a38ba993d1731b3d32be16382af195d45d610f83cf149645d298ecaad151a0d6c4ac4ead9d5a3a8c3328ea0a60309b412b8df8a5eb4bd498053198c6e407a041c05501054c4e02c8086a623233c1a94fff82de05e41de4c8b993a10346dd490d9ade0b1c64548e9921a0c34180830b11d1325e6e182c7192d087e507821f0cd729541808aaa843f087c889866b1f72335413b8d670cb2119c7a38ffea60f498c537c9ef05fa29ba931c3010616271a335d113043e283c199866b24c62aaa982c0a51f41498e13e85a30b424c1432d83c514430d8c9318a20a60b27fc13e85a30cb20bbc98284671f6a27fc7ffc58d1af936de0be83a095fb18dc57e4d7d9b6e36ec2048dcc8cd719ac555497180660932335ca0f06160c044e3821f22260ccc50783c5144235f42d0897100ca18d43354d7d93fe168447b920d260a01946be866b8b5e172c93a8fff0cd5444e97b8a0e8cd70c2c6e88daf1b9a342c33584af2226405a982cf390cca4c066bf82ad19394bfe18592fd861a23b26bec665055e35f28d1c0a723451f962ea93230fca17e297cc0bd125d4bde9658aaaa5eb0b1c1578c8ca5e74b2c7e84d799b860abc6bc4c9b8eee326a977c6d30a75477e0f091df05e927260be8173077924364e488f505fa24324e4c2ff06122722975c03109b20fa2974c38906614b76184892ea52b01d4921cf2b09f9087e10f8aaaa463247c17f8a6092e348c44b84fd1925e369e18489ee92e319643bf83eb1fa20034921421f8666283c94a821f04e6168c2d083c52596288496e8da712e14b761808a551d224b5e32c8466a59b2aa44c9861b154d4b2e1868912a46319643bf84d91732003405592309b4f11846d352c996f63572961c46701954a56185830d20060f1451088eca50f1b4c09188a2a4e73d340f5526f817a02dc64b526d8f1607dc2c5526384a2001c017920516694966933901682571ddc3bf812b2452093a47cc1b50111020e0d1808291cf239c182830f11f1241e00a8906a4a326e418289fc9d23168c2d08e90a48700c4918d0e91ee20bd2914c007240948663f688451f1547868f08940a42f260c32c846a936f1c2c2e548e791ce0c1c4db49ffa42e19a44ff52179ba219b46e152118b1a1d52906c43300660f9a902c0550346022a4ffc6651b8123f64ff830711f947f632c8982a3d70c3c48051e9804a49128f0ca35113e28726d3c20b0b4616847f08da6a3bf0e3402f90e8a3a30e34151497192e2196a8e5c631143546a60dc811491ff07cc47f51a380ae0bd28cdc4730995463e840858aa3070f3c8bac1ff011145660da8114a1f31dfc0da90c99e860442510ca211fd707940624e919f72369e06580a50cb5334e81580409937156c3aa4a4f89da11ba525c209079d281e38f8fea920b24141838a06930b02dc676498393fa0c1c47d49719ace27e402b83af0115241e0da81110022020a0cdc1ef0335237e0dd808891bb039c25043338666237446f83c891ff21bc2c548df920e17142e48da7058a286448385c90b8a369c16288ff11be0dc41b783cd1e4208240448c9b12e23fec35e81151a12062c4be49719b4e1ddc3ac89851b95237e48388ff0b8a17246d382c513061af47f383cd1e4208140448115193634240c58971061e237a510c5a30b4247240628b350146196a47fc5c50b92369c39a87411b9623fc1b88ffa928712fc27f48ff8b9217146d38735058a0f3479081d70412022464d8da70eee02dc47388ff04ae0e7c47b8d6c920f334c1628a330eee1d5c4838cd312860b141aa86690cce0dc47f883cd1e420d8c0f682092192293c5258a211d22162a864c2c50e7a02248d48c9e9e8b1b4c37b4db7881610746db4e9190f21b4c96e4e1781ae1e3a4a1c2c51c2e26fc1e682050412250c01d89029c2f0b143bb89830e7a0f3479081d70412022464f80b711ce23fc12b839f11ee35c2669c90719a6442c1e68f2104120222669ca190cd23694504cff1079a082423849839fce260a483c7770eae16942d185c719a6241c16382c5055e335c7488e34920f1ddc3ab890725d6282267bd04d0b1528262e383cd1e42082404491a919ed241e669821f04e6171c1e681db041228643348eb70c62241c18380b71412335c17a85a3234627e2669c5c719a60b1c162900319ad33a612b8e1699a728641e682090c62260e4e1830f120d2376199898311ba0f224c1c5c50b92374246ec33319a6) (q (ReplayFast.packedGroup 6 0x4cc43b2820f115e3f9c104864d0c9e16942d0897f0d0a1814841931109f91d9692888af1496083c7f3833b0c9a1ddc31d84490eca26dc8cb83670d764cec7f683b10eaa1554512877726761d5429490f913bd26de50892510b421694107864f0c9a22bc7f384490eca25fc7f683b10eee1af43aa85551496082431d89b7144b0f0c55b8a8b15362b244ce8577013a048c0b083ef26652846928820f0c9a22bc7f384490eca25fc7f683b10eee1af43aa855503ee14a42c288770f8e21d44338a1107462ab45128991132a30c44cd4a2580e233ac30d8a98942314a45088a39144a2914425cc3110963132508c52913bf07dc2c288751092277a4dbc4fd096626da4efca11189a28524dbc363027229c48b5497f86762aba4bbc52703be137a3b2c8af089249441e18a4b06aa3f9c1d182090eee4cf47f683b109fe465c1b386b90eaa14a43b282fd136e400c062808f13b215c40fb858510ea21dc3e3897702461e744e6816112e925de4ef897700e233aa3b2d167142e07dc8f585850396048c43b876512fd4cf64579251067613fc8cb933b946e0bf44f953118412292c3bd83b106ee04e4538931109bd38f61608e3c918f03dc4c347ad83ee048c8f547658f8e1eb23a5c7650e95065e46381968ecb0b043b2433b841e283c327833b0c0a4cea71ece3d0552370a3a5c7830e961be219dc8af041e0cec99bc4650d094cd61e18aa115022a9c4c98577013a048c99a512981ee1ef24afc44b12bd0cee107833b141e494499b90f985fa273a78bd12923791d9678b82af161e360219dc94d0b5e083c327864d115e283c2248fe7267a465c525836314960d5452a8aa9074618ec0fb863721721d9438987150a7e07dc3c3858b10f221dc40d8897237a2ab45508a81013a048c664833b175a463c2eb90f8a5eb13f497a84fea67b083c3278f0da676283a538c77f0ef625c41f38353001e00b478649f193e20bf4538533b939e4ce617e8a54a66f1814342533587de058c999c1ef10a14cc63018684a65f2c3c994c2a100b60312993d20501894c7638a92ff8462205297ed20d04f94bd6243916aa4df09b412b82611ad915163c186ab0a893c6e78d92f48a771af464d43a783ee14ec3558765074d22be93789128e9722bc3a547c18f821bca08ec1610e32047297cc6d323894bc63268468a5bb11a4342526f941e0bfc928c20f0c9e295290cc78b0b15485e0368980a3fb004400780b0a3ef0d541e451eba10216128f0c13906a5475e29384b30ad946761308d08a333466418482fd1211466647582ff138945d609384cca1d3468c874516f933e03dc55f516792fa03dc50950f981aa205282cd0590b11429e1b3870e9f7b3ef48445079a4c649427e8c02523ce3e6653e80409e1b4ba40f54903a432240a748caa51502463483c9176950f1b445434e39954603dc5488a8102c2048c3de4e3383fa2cd245cc1cb1171339e1368ce69c5b048c5da479380821e8c3c94cef86362ed2675c1f3074a429a673c2611b81336e3c58cc8915f225c4574cc983ee207a3dec1ef0f7a0522662c7891c65329e7cc86ae8cdf1544292421f91562532109d1df03d5083e10f821301663f44129820f0cde0b8418b88070fb6094c2d7821694330094338ccd3249d19be3358a0e841f3f4433783710cde283c10f82a90582084c0598fd10ce2083c50c4ae19e8604ea107c253041e168413e917505de48347208e391453009402087a30fb64a8250cc21f041e084c50c8fd08ce308241b183550bda19c4748489b802a43e2338c4490c762ab43c48671113622c47a28a809443426c5534a1984fa168c2d0865b041228841e649858da60d6c37b45458a8a1d2a4c1c0e903d524167868cd10816332247ec7371109227e8b384fe8cdf292c109433d82fa05d424f4213843e3f4419e8213113e1964918866e913f087c7e8833d0426227c16082bf25f211ac67648d582720d42336c66d0429227e10f8fd1067a19be1098a188cdb1f74404831284274b2c10942339fda1b0a109d1fd08d616bc1298213042a1f7440487d90cda083c8fe82328ccf13048d442338cce19a412985a30b42196c1708311016e0b8430385ed115608cc13d822b046e4782119c5c519de214c79982530b4a16841b18277194e008c119859b0bae336c81483e3001e1324268832f19ce331425391d68cdb094c2d782150fba202433691fd04a6168c2d0889f0cb519b6336921719d919b605e89008427094c2d7866d0cd2199410987dd101219bc4c1889f85c202dc188466fa42e33aa336c20f04fa08ac141837106c622ac46a866d0cde28a467a8659016e227a46ad217130a240219ecfd1043e168c19e88d505520b04918865908d61964570892f01123c8c22789f91c79235650c833d867a0b040448fed2395227e47e8905113e235219ec2530b4a168c2d7916f05520c3404481811e423c8c7f681ff037606d44fc83cf1a3638fc1b1832d1c5a03544908545067945d613e82ef1c7a19b4720516fa42e022479081ff0376068c2d187770b2a47f47da8525142a285c8ce8a10945328a422a8900a26f47dc3ee4f539ea64662809c0e925d13f4610f8261139d26fe10483cd00ea068c4df49b78e1a26da7a5c163226e1f22756c261137126fe1048a4b014626fc8c94e2f8ae202ec6ab4da78396065a657c2bd0582) (ReplayFast.packedGroup 6 0x283c17f820f0c7624848cc89150a86413c04e90890d0e21e443a88b1104a464448888e1121e1b4c0ae8f4491c31dec1b18329079e07641a743178df2297c18b8fed0df2261c18b91290df223845088a5786b62942508ca110c9a1be4894831711c2296c0598a4b06ee094c52b8a510896420252dc64b0c9a19243c5820f0c764b2c129890914ae294422993570b5a025c664887910ea44ac9554a118df244a453048e18f1607dc50788e11fce0e8c1d88a610c9a295c5298161089643aa502c5412141239e67e82af1a152386530864b0c9a19243c5820f0ef64b2c1b18b7f079e0f240ec83b1069e35e44848a5714a6114c04b83bf02c24ce47ee8a5a862f1be452f86f92252238418b8a61141e083c27f8a6303ee192c326864904120f341d1877714ae261c2d6916714ba112c98c431791c208241e68a4b22521be453088e703020e8c1aa80b322521be410783bd06ee094c18b8805101a297c1bc81ef0f16298c5288543209e048c8448da70d0e21e407983251409239e10483cd14960d5499888e714bd2636841835291cf298c0f78a0f209629643c5864b0302083c3bd8543138a4224473904f10f222c48268a5b0da22842470d1290df223841aa835b07920f3c0ff81d9141e083c9188a510ef62632473d34f0779238689486f9141e2384473923114be298c484878b0ae2193431d89871e4629443698a5714a64d5c8e2887491cf2384507820f11ce48c29b3c5431f7a355a473ca5f2332094c4848a630f1619340f7863b0a86294452b9089209e114c04b8879225633244818bac91c34d9c4738a0f11c207fc1e7913986c64662470ca0f041e1dec89c88e0a6cf25cc0c08a0f041e1dec8cc913986c60f3c1e481d9131b0ef49a7834e92e748c450748e191c20c244b948e7931a239c0ff9138a5974664507504b8f16412a894c6f9141e0c0452a51138c460a7a825c1f70a7a416c07b904b13be0b0c0cac87703961f1c0ca4c9b81ee151c0cd46f9929a2ab432786f91555221e546899f15a62afc3afc78326d91d1616082bf190d1be68898a0f041e4b2c1048a4b079a0d541d18c9b1fda3c8c37c8c4d0f12196431d8aa915022abc5488aa107821b4c3198719203615dc4458887112e15143a28aa30d4e13843af8aa48df3195c37c4c9ba59608241e683a314960d548898a0f26ce4da41d88aa91502264c548812302c2326c038912915454da69b392cb04120f341d18a4b06aa083c1de93690f1219645408aaf13262a8480d936d1546426c9b58aa6a6db07bc07b86ab26a14dae2a7848d234d4da68898aa8a6cf4b2c9988a0f0616273a9b2c0f713a54d8e2aa848d229e1a924dfc9bf09bd33be0918ceea227444c7dc85810c9e4b5a889c64f222524d63278934a5974b2c50751739f6a149a840c1f7243221e4458878b2102207a78acf1519593d661778f58a2e345cc8b8536185de0e828b4c2c10552346a82dc9df0396416a8b3c55722cd132e0fb921910f222c43bb877b099643e48b4505b81ee416a512c35b14494aae42492aa90df4864368886ea6bf1dec5bf8f6d02722e646bc84dea6bb1ad42d64d6984c235a2906c5e124194d6e2ec860ea4231ddc908535989221a929abc1f908a6162a9aac6c5267b16a42d5865a82bb1bcc2d9815ca63b15dc618871f26790576369812307861e0c0f788170f3a22148bb8bb502ba4c729a9c4650c221a129a8c1230da61f029a7c329209d0d361a7834d026a0932871c3290736438c1ce47c3940a1f0a9a6c1e50195413609c848906a625c48b54a2583ee48648268a24a1f311cc87c4a258f1628929a5c25104f54d2609784f4a68f22ac49f5345841602949a24f3d8efe031403d81a300ea3cf29a2c46101954d0e07b87c08f7f07dc2b886d302460f043c48543211221e443a87bf103647144428149176a45dc38980f3064a008c02087a710254d0600a8110a67f188c5874da783de422443c88770f7e1f1c6d38148a67b21a4445533ba34a07aa99cc3e722d54cce2ec860aa6630d8c5254b158caa2c52988c58b225621e2955c903085549463c186ab0de546d61069194a2cf12345d44c9ba36a326a895c8b10ebe1a9c8b44cc5891a1a92317c5f30c5e331287cc6a70d4942068a28f449c7b40040664d798d4616b2626c363227229c611b8f58944b33248958f448ebf1b5409387770ef6218440d875e942309b437b49df83ee03dc840904a90bb217493d49bf891213fa095c12b23be4aaa1eac1f7243221e443086d1024a133c1ea8040936f459c49f475f899a44fc239831b0d491be64df8f908deb1be43af86f492ff1d4c361495f8da21bda47fc26b22fd22be71e8d788d1b1e1c346433b82e606fa107ca0f041e193c99c833b114322ac4e7468d8a7e160a2b0c8a11e8914ee3c588fe867725fc457853b0676259c4bf8777115e1af43ab87550ac2155429483a3041e277c19d864d12be255449b81f30d1922be4bf820f115e193432785a50b421ddc508846504161a142e286030c0a1d5c4db84fa9423083c45789df0676193c4a282fd1276465c27f49df867624fa346c58510ee01c43e3868c8ecb016c150433b915e083c3b284652662083c457876508ca46dc1048fe70c9a193c2d285a10676156c34284fb0c0a26de84193108677083c457833b24a21d9423286850c0a4cea3b2c20f0eca))))) (q (q (q (ReplayFast.packedGroup 6 0x1ddc2ad93330eaa12d410787770eb2283c99883b122261234114900100124724291903b19be0ab4163840d1c75123650787770efe09f4819871282bb05740cdc3a1091a2ab20aec6f902920a1c10583cd0762444c52583552662083c1d09129141e1ddc0ae84610b1a4d543aa415d8746082c8b78e3d0b2a3c6c2948065151a048c0cd899e82930e84507823105fa44a44ed83a1050e1be410483cd2662052479191130ffe057414386f9141e083c3bb877f0f92157499988651e3609f406081a320663c0412848658452400443247ff8ffe05760ae8aac8fff1be40a48f2322260a1c10483cd041e283c3e48287141e083c27d858d0ffe3c6c1148865a20a472479647ff81823cf23e4ce3d0f9216520a4caad050e08241e683bd14960d54998820f07421be4507877702921ffc99988650b4e16ac311871304e6221a432d33104120f3410787770efe2194230865b0b52178c44382a1071a0034008805b03d6138409d488784fa08a4800800b2392140a432c20f1c7a4d1432d88158bc609f23ffc3a12252221a3e4c1bb1e351eee07181108ebb45ec27e47139e3609f48b0825087432ab41d08fed0e251d2e00881128e27192c143820f029211943428611050e05241d08713041e283c37c8fe70762444c52584651c7a3c6c03283a306aa4cc471c89928e3b19343bf877b209e3cac5d2933a8e3712fc2598ba687431c6c1d08287029246dc2ae89928e370e843248a0f050e1be410782090292119485f871d0e36268238ed1b708ca3f9c0dd8e3d1e351c6e5258fe7236e49d4294864908ca0e8c1aa8a0f041e38f438d86850bda1d2a38dc6ab132d0e86324864b050e1be4507820f02ba082c23291b7217e14a41d093530a9e1a145258fe704f20e8c78d8065155e07bc5078783154e18dc7a543a183020a1c0a484650c92083c7f391b704121be485f864b0c9a283c3bb856b077a272471e83a11e3635e48b947138ab646da1d3cf1f23790dfe29e91ea8653244c18bc2ff14a90a1e507823105fe244a118c6f914a90526507863b062e0f0c17e815d0e6a3fb4246864d06fe292c7f3835507460ec4194899d156e276454d81ef0aee0274998828702c22a2c0918cb10f3a20ac3dd838302921d7407b8230865305741bf8fe70762292c1aa848d1fda283c18b82fd041e1c4c99889930c76193454882870f1607dc2b8873507861ddc3bd904b02c21c6c54086d3074e1c7455a904f0aaa453c194471d82461e2c0fb857104611c6e542871b15611c4e3c581f7139a25d403885411f7a33aa1bfca0f062e0bfc48e848d0c9a05747f68735141e0c5c17f86f90c7615c40fb878b06fe1c4c1d888e311ee412c38e47139fda283c17f88e307920d541bf878b03ee15c43268735141e0bfc31d904b0e261c7648a8911121e0a1c0b0871b824608c2389c3cd03ae193432483c30eee0e7c8178915121e0a840318f93013a048c29388bb12350dfe3268fed141e0bfc107863b0ef61c4c89c83cf079207641d1834f06a224544718911063608ac04e828702c20bac3ff837e8e2719243bb83b121c6413a246c15d141e0c5c89486f9041e25cc5678fe70762292c1aa8fed0e6a0bf41e187770c761dec2b881f70f16267c4ed8a9d20964cc41438161157e2a34369812304622ae458a86b7074e4d8c56543a78ae2281c59842318da60f0c04e8cb1100222d444482eb1e8a1bcc38d871d046216cc65343298d6e33120aecaa902ba0c5c89486f906521924326864b0e26292c7f38355074612341de8815155e192c32481f7141e083c3bb863b074e2a8c3c585710b5a459c29f908910ea21dc44b87c915324be454447c98f1618dc3e448158df244a418b815d06521924326864b0e26123450782fd266227749988fe7074619340fb89cd13a21c6422590b8891b1be489483290c92193432587131fce0e8c5258355141e0bf410787770c763c8c43289a106f21e2c0fb857107860e9c4cb8995131e027436981230b5a1a1c246908910f221d440d88b1110a1e748bb8e2d1e8a1bcc38a80d9046216cc40a448d8a5214b44cd817d091a148a432cf23266225d2389ca0f05fe083c3bb863b0e2621941aa919906c624843c581f70ae20bfc1e188e31222243c48a87190da6048c977809d0b5a222448b81d522ce05a448d4865879e0f240ff83bc8e270bfc79188e28653283c17e83c312e6267c79189db26622b4c3c581f70ae218ec54e8a8d0e321b4c44288750a7e42220aec1810f16283c18b82fd078644a437c820f0eee05741048a4b079a0d541de904b0e2619243268329209e23845608abb151e027409188bb159a05f424685271f6a3d1c1ff88651e3522ee2978163117523863c58181077a283c1d181f70a86422443c887510ee206c42487c7112e2384508815b1aae01948e44a118eee4cbc1d0831b142238b45414a1186363e4c7168a890a4e0fb4225910891c3150c3c5861b058e1f22194c64b06aa1e2c0fb87770ef60d8c4ee89d30a86413c844832910f2413443088b113aa17c487c918c8e27060410483cd077a0de41d18a4b06aa1e2c0fb8571078618ec56989db0a864cc48448da7151a21e443a80f30da6048c40d88b1110a1bcc8bb8bb50e261c5435492fe82bb060450782ff22521be4107923102ba0d5447b83c923320ef4470904e82bb19343c581f70ae2) (ReplayFast.packedGroup 6 0x114c1e482d7176e17641d08e3d156a114c7ca856118e92ad67cf84531f2a38e47cf8453079e07b409583c907720eb41d18bb700ca2ab438dc78b0e362b4c54e8ab5133d1c6e183845d130e294c38d8a629f7b251418389589f3f114c7ca83a1123a0e84032812b176e114c1e483b9079e07b455683ad07463dc63c588e312222ad4490486f8f1621ba79ed25f26813cb6076849e9e3f15443aa4e3d998a4d2a3afc54b23711c6e2a190e68ac3176430286490c9a4d7a229c3a102560d5471e86050cf60d8c1b78bb71226114c8d08ff1075a0ee42b084e1155a2a045518993129a1d7c557456189f6497c195871a88a704ac5db864d0bda13fc78f8aad1502264c5508aa9155e1e2c22985430ac13c7e1dc88ee9e2f1e1c5d64f0b87721d62780c1d70b2900d61f080349d230c1c52a4e3d9b4e35e271ccaab060e29b26d3ca55060e2aaa6bcc3a1122535863bb8f9e9aaf484c0214ab385b20f3402b81d7156533ae1e781d906a13316003920292ef1ddc3bd897693071dfc3bd835303d6260c9744ca7898e13fa618c5431e2d260e3bf80e513052e9e4ce8a5f15a22adc5458ba71535032610580a508c203225dac05f14c92e9e0f783c302c21c64369857724e12dfe09c84fc9663038c0894ad78eee1d5c50386c495ab2b3455d8a9f0a6a30c2565cacb0a4d1106052844090bb1b4442e918c95971494247856c9573028401a4ab582c24d9a559c77705aa0e745324ab18ba640d2537cf87042129a601786f894cb188c1524a5b966a119a508c16302c22a624f0c5c5266525ce0fe807f018922b62f083e2902b07647f54135814204d401a471d8b4225ca1d0c71d025622b410583a114ba066c0658b35014227447f39331219e196e37c827c874322b4105871d115604ac3bf846113a2196c1d0881504fa0a0c311822b05b60b6406080e721a600bc11e81eb02b60e8c03f806506aa11cc55689e109c23a444a649e1929a264c4f087bd02462a024f0c0f715450e86456812b043a2844456812b0436196c38e846113a21634224820b11561ddc31d877b239203140f280a1013e469448d80ed01c614940df83a104e60d4c7f383a31646296c4ad894f12b2255484d893687431dec1d088bf0501226e26384fa8cb7196c38e88ad08c24cf42c6820b115604ac4f088150b46188c16d82d900fa01dc060889b14ca13ec2638b230d81278632d88ad041622ac095877b13c213ec26f81e5026604dc86980c493c322b4095821b0e3a118499e858d041622ac3bb863b13c20b5c8e48bb72662148c224894d14b74cd452a49e18eee1dfc3ac9005098e278403f80c1219127863bb91c9018a0b74785809f0c464b1c4f0465b8e3a22b423089d104161784246865b25fa03142d18a11a00e3fc2456c8ab02561dec27e84ff115a01dc5088651014a296c5348a5d0882137c243840094d33f9c45680c314b62844095807700fa01fc45584ff09fa0eb453284d50916121c0bf8b3494cb1dec79584de94b7284405284331f412846508812b115a01f445584ff09fa1c743bd89d108ce09f452e8a5b09be122c8d28fa094b700cc5cc4a11825622b410e90071fcd26fe3bb86b70ead22b638e812b115a0b6c3118815014a071a456c12b019a22ac27e871d043a119c066877b014a10cc06281d9137e2c523aec12502462b5a38ec12b1422193403b807d0c9622ac7f3820914964cc459183ad05ae0d543ae86851f4218140f0848d14ba296c8db86850bda1c7427d854f09f614a4326863b0e360c6c4a68aad14ca2aec3c18ab30aea1b4437b88ad102e47147168ad494cb2a943688a81154e2a4455783c10f064c7252dca5b09f91d7632584650cf609f497e86f9005e1d7252ec1d92699296e3bd89bf209d132e3c584ca942304ac066867b08ca22ac50881c68ebb13fc27e877b0eb9284627f84fd0c9619343bd81e5091a1d764df875d209e08742e548158cb6274440a4a078eee27c62aa875893c30b741ce82a493a31ddc3bf8bbd266625ce2d1865a926b298c86b8aba8df31ddc3bf86f8923718841ff48ef8eee1d5c25f875891c3015402981ea8f93116422588ee850f464c044412b850e04ac49a87c884271dfc17782f1042522ee7f6808891131dfc88987651ee11f26095828725950e2607483890655123601683e68293083c111412b8292123410182870efe1f2432b80a3025603123e4c287141e4c1c143820f0c964d4a095c12b149512363e4865d02921234143907882570f341b2812a90cb188c15047ff84ae35bc1578d608f931f240a4848d141e0a1c53747c9841e0a1c32586110c9e052450789f10f9204bc3278fe7041e19241018a0f0ef64cbc43284df11121a1410783a30446193c1018a0f1e3601940608f3703461ffc827861b09222a9a432c64b0c9a080c1f38007001a0284993871c8f93193c52583651fce083c11186490406283c99787c910ca222434283550c9e080c507820f0efe112478d80c1029e07ac0d1904f110e1ffa444c9ed05fa29b2443c78b03e64c42432c9e105fa29923ffc97905fa26223e4c9e905fa29a2389c05f03d51be68198250891b028c96b9072874317642f18280850f22ac0a44231833a022a0a4c1491299066e0eb912682bb18847da41498742283c11882fd2252276c0ae8fed029105760cd815d02920e8414386f9041e)) (q (ReplayFast.packedGroup 6 0x1d5c16e8ad7176a1a5c29340d98eee1d644df86992246159205dc11d099603640b5915f1fe20e8c09583ad128a02ec49b42eb89aa04ea05dc64d0786256c556863b0f06253c4a4894b0aee152c369871902c202ec8dc4195843a0b7a08ec11d02d7264c265812b01b235e45568aaf1fe20eb48af864d14aa0f0c04a8aa10aee1e0c0fa863b1522058438c92871501036606c895701b2132c326816b032a113c55b419581b2267426580d902d619341cd8ad1155a07d4095863b0ef606541aa835b07920f3c55b8a5f15160e8c1d681d90aee0f0c1754195899603640b58ad10c9a0e6c55681f502562adc2bb87830c761dec52f83c3032a0d8c1e483cf07460eb40ec82eb95360d3c0b087190636233c1c0882b109e0754215812507a645ac562419594be0f0c2bb87770c762a2c0918ba7075a0f340eb839d06363e4c716881d109e0754214816307da149c564416b81b20e8448e40d9899604ac06c811d12b61164326893717fa21e440d85430f0e07e43bb863b0ef6253c8668097175a252c1e983ad07920f341aa836303ae07644a4839d06363e4c89f84df12a504761d088d681b30474556819508b204ac265864d05d607dc90c887510921e2c2b8863b130e26541e180951ec610ac1e9816b131e0d6c06c416b8c761dec1b183c9079e0eb40ec8991069e471446786d122d6266206cc1f7243221e4458881b10ea1e2c2b8898f20961b4c0918cc91c5a3d141bc88850de61e742ea868b01b21c5c38a86a9009e05ac3ea42eb83ee486443a8849104a1e2c09584cb0c9a1ddc31d877b05d60d541ad83c9079e0eb40eb81d920760f0c04a858b1ec610ac1f683d306320fbc1a74319a19a29fa175c1f7243221d442488250f1604ac26587770c761dec17580971ec610ac1f683d306320f541b183c9079e0eb40eb81d920760d3c1e183ef8636233c60e916b0a4e2a5c5088fdc87ab18ec3c58f6307da1ddc86683ef14fe2a241d6817d21e50c660fb921910f222c440d88750f1615c41e086d3024638b48e286f30f3a00dc34580d9064a057c3cb42eb90f2206c3268777219a2a4c1d683c9079a0d8c0eb8a8319de0e720cac11d08b22684556811d0256132c0fb921910ea21243c5864d0c761dec49a8abb14c60f4c04b83c3032a0d541ad83c9079e2a3c1d681d9153e0d3c0b088cf1fba45ac56341958c761e2c3268abb1ec60fb404b81f7243221d42b8877700da15041f78195159a04fc3ce815b21a2149c8cd8ac6823b0e84556892111c6132c32e825302560a9c18c880b0f4e20143c887f3074219344848915089602740fb878b0ac221d44248fc30a8615c415382530c761dec78b842907aa3e2c40f82eb121e40241b183a902391e6e467916a805300a411a44cb82562edc265475f898213fa265c3a102561dec265836307920f3c7ca83ad077207b40ec834f06361e6c3af8987060e267a3afcaad0ebe2b4c5678a9d219a15823afc30714c638e43af8a528f37238c5568911124224743afcc1d11a2158233cc5490cf115863c18f3e89970e8409584cb07460eb41dc8913155a3ef42b08a8d060e29422b0ce91133e298454e8ad302c215843e2875e8e3718c48de4561902e20948bb82e30fa10e9e1d387d089973fc48fb84cb1c72132c7de84cb155a116409581f9243221e4458881b10ea0f340eb878b0ae21ddc3cd8a8d133e29841e086d3024638b404a86f3231e02dc18d879d0d4e0e740c18d610e35132e1d0891d0742277c1d0812b11ee2ab412988d7123e0f340f6921910f222c43c5863b121e238c36987bf0de5114e2a990ae816b04ac5db80b48737025c04a8a72816b114c1d0812b198a132c1d080b50c9a114c96e40b582562edc09583a108a602d41cd8cc51c72132e7ca8ff106c60b5c32d439b82560e8405a891d1fe20b5c7ca836308a63faa05acf7108b204ac2298e3d02563e7c169877705ae0f340eb839f074216041cd8bb708a61a142b08649183208741b183551ee222ac326864b155a02d4265458ba19a2a4a265c06524be0cac2d681f90f16162c43a88670ae218ec443903b0786412c26590cd1295132e3c5858b10ea1ddc2658ad4a097263c97c899095ab16042b88543032a04fc3ce8a1102c2434454b48878b021ddc4d08a8f15aa221c8688ac69f3f0d8c0958bb708a60e847f54f718736114c7b884490d093dc609584531c7a04ac5db839b155a160422983a10eee3e7c16b82d30d0a0f342b081ed03ae0e7c0328bb711c6244449083a91ee13e7e1b188ab155a114c1d088d71f3e243a81dc98721f6294a1cdc8ab073518be3bb82d70ead0e6e229812b1c7a18bc1aa836307363ef27f5ccc50cb50e6e0958bb7155a114c3bb845903f2486443c881b10ea15c43cd8a61151a267c1e1809502463e7c716879d05ae0b4c18d816107362a723cdc1f9243221e4458881b10ea1e2c2b88307130e29441e08123199238b47a2918f016a00dc99180d50f3a1e6c3f6462f82560e8455688d70c5e277e22b891e8c5f0d8c1aa8bb704a618ec31747bf8f7e1a9c6b089208c5f1e2c471890f123e1b4c0918cc90c5e277c01192449f3f1e2c8768cc88ac3192460c877705ae086c10e87570eb2021482780550ac129a63bf8a6920ee094271ec3c9156b0b5c1414561937e1a5c2938564832b07dc2c2819523d5114e455894d0256) (q (ReplayFast.packedGroup 6 0x39c26a4cd5908123522552c00d014e093c7ab48078c9e468422f84110b463b143028f95236e1c342f68ff11cca3824403485d8d562ab2403c7350c9e468422f85a31d8a16848db90a1100e3e542bc82f705f20784055824f06ca0d2405d878101123f147fa852108e6253455687830d560d5442e8aa309c22a92762cf471dc20ffa732c0bb21022aba336c2d5011110468d0845f21ca3e548db870d2142193c7f88579211a42e47ab8f4703ca029c33685a90c2222ac48184fb0d36131c83b84110175382685780890175104e7438e6d082632f234dc69f0d361e02481c6df0f021a7c26f466d8af23fc485091a10c9e3e5485c870d211a3ab422f8f4721ca201c17090d70f022ef4308825306c61ba4264866d1c1239944818dec9c131074704466d8cba35f42e0866d0582382687184091d8a240c70450e39d92240c70950d79fe246843278f9521721c348468f57014e117c7a3838f0c4e0a8c857c2d5017542867f88f950c9e15e484d90750e1217148574ee1814e0be2403c80720e9327e05382a2900f201c8508ff11f2a193c7c1845f08ca435c17c90b9014e168c2e383ff1baa327c77050d79e8e3b847568c9f1ba93ab616890ce993f0b8432e85c31d5a0a9c15f8cf911be102477c48079f06117c23290a11fe23e5432782e10cba435c4039089193e16ec75690e2993f0b442e390b8900f42847c1845f08ca435c7f88f9505c219748678807193d439681485dd091a00cc7ab4c9f8b763ab42108c9e9d5b09843364807a19e16ec327865d11be201c75690e3883a373a403c2e104a609dc18982f7100e3d1c3ed82151af9435e7f88f95054e0b1c15782c1219e360464f8f4711be35f2867c279023542fe2ef824ea1730bdc17c802b04ee177c8468367049d4286844907521421714747841d1d11428683a8ff11f2a193c2bc90a10e12426c857c6c10d8a1d3c3c08bbd09c218441b186e8a1433a3c20e90891d11425e3869096a1371a543498780a11b09dc82850898b1a3e0a840cff10772419c04450798b921b1a83bc107021e418a833c4651f051b5e36c86d70b59413610583cea09707942224f7388be3dca821c5bf1f1e1a2c833503b955a1aac55748ad87c622b42f2c5e50f0140265de860a900705547ca46458b0e0bec32c88ac85d315dc1e1864510060ba27f5c12d02b13d8610b8f6101f13f7673a84af1a493f0e2d4860a9f7b16a42464efb9df63a242588d289f5b39f42548d289f3f1ddc33f4f878eee3d9c33f4f71a4420b627b7c6030bfa3eea7b3c5ff0c0a3eea07dc0fb168d3d8e2e184a901ae478a79fc5dd0c1d084690482108ce309dc66a45b1804a19942d8826d0ce13cb61e781db1ead19de3c681f30ced34862ec9246832306340c88d209e3b12c46d94e2d8b723dba173c30105cd0ace78d82b28757188c1d54cdf8b86337a56bc1b715ad19be392866e98330d6c7164a4d8c4629325d2c6df1749235637388d492e317a44b844958c423062099c133092921462bb88508ceb0f0c33a411f8246047a47ac5e311e93c662198b9899c7108465a4cdd99ba105c6714ccb9e32105c2108cca9e333a8c20c8cd09c3b082c2ca42b39e32387478e82b31981338e20c840519c53c5e4f7845713d93bf66d98d8c959714d42a08b0a8d6316fc25888a90d6110ae565842b20853bee25784ad1a5d3b6633d80cc9d4b028c0624e918bc6092a56ad26f15a9296e06691c9102a296a1d5c5e3075538f6729825f1bc1387e137825b1c29387678c82b51e39380e700918486ff07cc07b837e9c0309a46ca4df99f5a38326e9cf2720a936ce9858d9d8b8644526bcc5bf1ba529be1308a6e9a6f34fc2538d369adb035c25490449aa3129c7d14d279a4e09bc12d82651ad9349e6778d6504be3672677c26904aa37e266fc5bb0b6a3742664c4051c11326e2f1824c992f370c2058db2976b3a3c2588d2c975b170c7b34ba784be45125b9c4b109523a924cfc255133d2b5e00a84bb16612b5656a908d1ac52b5613482551bdd2b4e8f48d88959712c48214abb80164a02549c6890d5d2a3673c82b51c452a0e2a08a7383e64392528d16b09f928460118b72940b13fc27a812f09bd11063288fa70881277e2ad8594937f1c2c27f499f804624d24cac2ef10c924d67c38216922b00940118e02921312c47d148d1804a008c6f248998d463cb2443c5bd042d213e01280231c0121260f985f0903f325c1608ced057e325a3eacd8d059a32ea158c2b10fa920766c98e27056a3a2a40bcf1b141d202e6c482b51c3d0ac677d8e2905623652402ce1d0576397a15bc2b71dfa38a23eace1d1cbe0ad46c347c583e6439a3dfd34902b11e5e1ad93508be31e342f847498efe1c56073849a8be3115c31a88988b17129c6a8456189be13f219cc6d30671132e0918c9a8857129c69343ef83de446a063c1d903ca031a1eac4ff091613f21d0c28f07660b620cbc1970e910e6e5fe88d10fa10e060bb8aca86331e2c67b85f0832b188421783fa816b22ac05a416b8efe188c1528bb500b607aa08ec5550ea903660fc816a816b04ac5db80b48177337c20f8ed8816b132c05d812b016a0ee416e81951fe21ddc785864d0c9619247a380d9023a15944df85ac81b30ee47f880d882d701b450240d98c9619243bb83b3032a1d5c06c85ac823b04ac05a8777032a) (ReplayFast.packedGroup 6 0x24a600a92489187035c25588698d12120a42fc469014e11aa3b6c5b704d23ddc88092928ed325c40578ffe8cfb150c0f9908e8cf305cc10085530381195e1d8902e8abf21a442f45518d764d72103c6570f0107460f990ac839f11242ba876303a207240e785730aee1da43b68b130d4e081c33e855116022bfc27484e712de2c1c2af89ab26860d548d086791fe61d4c584455f8aee154410385730cfa15d458084e709c22c4c224855e8f8317741f1455f8abe1b0a2a8d1510cfa081c2bb85750aa2139c56e45518cfa15442a7921882f705ec884467d840e2b7a2c7c209078d13762e2860a87f3138436142078ae20fe41038b1322a212fc573443b8e5216b41fb852487f32c4c92084bf0aea081c5719241162612fc9208b130b1e139c4bf83cc840f10ec22483f909ba1bac251867d0b2a081c27d467d8cfa13741fc85730aea154457746e3918622c4928467981ee19e43e083a306aa3fca33ec43b0dd649ba0bec17d0e620e72337c373235913761fc9208887b12a4632443b87f248241fc84490876301458986a70ed2073c0e487630aea2bcc4d284f30e16258c07b843d0cde2bd42a88928887b19e41d18ff288770fe48e944398ae615c457b43f9954e0fe40ed84a31626112421c84e70b2a15443614439887211241fc843b087a10fc1fb86e30ade2c4c84d80a5162615c422485ad0b8a19f4496845b15f110f63ba84dd1e0110ee0f2856f08921e0421e843b227110f626f8517087d10e61fc843d22710fe65538b13227210e437e916707f2105420b91348873128c89c90e7154e13fc09792710872142c8a85271954e44e4224844509ae459e20a9166a26b31bc28584391e563194254841916ee00545a450e789ce128c58990e70d8519e62a491350cf1439e553844921cd459e2b787810a22459a937c4a324331b0c5894aa78ae62a9a8fbc5c50d7d454620b9150a273105c89c513fa51a2bb2884c17700253c060f0843b0a4d2c4e58985730ae23c0457b504b83ca137a81cc1e10a4d3c0681c904b162647dc884913f1e024822884c5750ae2112421f84d1158943560be90d4a0732c4c56f4f0189222c52589c5751e022c4c276910915c519be224866f20714426589910909e6412c9374b139e0215d458991d30aa2153c571921922121aac81c52198aea2bca81cc57515e92c4e78085730aea2bbc825844916264864780d03909d249c2337c5511e0219ba938d04b221249be20a84a7083210142588c3f166e2d9c56b8c3aa4971ca4293503989ce1384825913f0aee15cc2b7844915b62b9481c843f09ae0f7c3c087298e521cb42d65039a07244fc2b787770c9a402420b8c76a09710548259166a48311248d049298ae615d422485951c3a08045778929134a0fe403685471682431c5b85231840e165290cc5770aea2b72901c0a50889412e82585730aea48249018aeea41315d42b88af0a407412c285854f221215d49188ae2a3a715cc2ba8aeea097412c8e992092406484e0308400a41315c4825858f0ae62b2221cc77b0872137a901d20309aa474c2b781eb00ba2f72901d1092096474c9014aff8aee15cc2b88b0509c22bfa901cfa72126106459e504ba3a6142c28892192096139c901903918c6424c8845203a27e15bc36f92092011412e88490932406138c27292190a22142c8e99039227e112463186df2426182c99985dd2095480e884850b240648c6253841718c948668e98fb5082e10645a4474b80121d2a90bc6df1409484e36f856f241319343c046df8bb61b7c2d6504ba0960cca901c57115cd474e8e9850b23ef105c8fb4adf8aee15c456f51f7a2123194849c5bf2125474e31085730ae2105c8f5913f207231dc2d391090892474c2b985711616159420c84b1169206dc5bb51eb89c22bda8e9c4e7249540e620b9038a3731344259850b17ba16ac24c519ba5422e5a8c8c0f7032d453e9508b9ca073106488485b3212640e489cc405188d40e620a83ed18ca31bc89c850b0b5640e48a78b76a31f134461d518d801e044a8bdc0e1022d45ce070929ea2cf105c6375151882a31ba89fd109082e16bc849913ea29f12c4259857315c940e625d9038a28b12ec93f513f882a44fa849c4a7212544fe20c8405227d424e1e89093225544fe2d1913998de2d2462391ff18c944ae2b985750d1211f21ebc5770aea0f5a133c267042d446e2bb8575223544a684991278ae615d406b847ea2471e448f3511b804a0f6288ac7e31eed442620b8c7ca1f31a4419150f38116021415380b31f1143ae2ea80231066490479991528f871e342c440d38e7a16e431c40d181a6034406a87c2a1cf15448d050e38dba1e0286bc063256542e623180a31eae3ffe0198ffea15f180c2fe85aca14319342ca81db0889422600592789e073c0c12840a7814e41d2840d08111f601c4471508180de485a83bc94d0076244a7ffc5e907cd3b861c79150993f193c7ab8c9f05ed3b162d385a30c21399634e832c9c132abc42e8aa2900f17048e947cb92f200ec49c441182c21f2c3e840a7a1123e547f8864f041a15e48d091b708be10442d185c70c0a201c1dd8bb71e46382415180a71ffe38ee9398f569c133fc41dd85a31d8a16847ca82f705f202ac12783651c122774490803b12b538266be8a0f0c6e38242048e3f05523a1a704ce3b0552)))) (q (q (ReplayFast.packedGroup 6 0xf729e3c53f0a662b229e2c54b13394f0e6eb8d63056a37c29e0c70d15a94efe2388444a6c707c42a59362a70f15049c353bd87fe2bd29ddc5c50d8d2e260188b88a77343d40df53b780c618a415053b5815a004a817c07500f63c9a19ec7530d2e0cf481753b384f23f6225ec5c5097a1a5c38486c4a763000407e521584ca48549c153af89ae4e129d6c7250ead08c602a8230a73f3ed486a53398ef61c3a943c5ad10da182a2f2c5df0b8a3d7c84d85e18c4e16b223ac5e10bc90fc61f88474a407046c33f481785de0b6c40b50eb8e1a292a618c1f318612b7e2248adea16f096c875411d8e4a0472690c5c51a41084e109888899df12246774c718d3e31c25a1c5c316853fae1b28fea84cf16dc13350a188be4282839c057273d2dae0e78b6a97ab073c5ea4c55839e3152629c1cf18a52fbe0e78bee97ff073c5ff4b8f839e2e3a59cc1cf1671315e0e78c56986f073c61b4c4f839e313a62dc1cf18b5308e0e78c22a0b70f049434c318f0e30c233ac3050ce9110622092029113188c4444e2f8f16416a677c5a92671159e34b856699270f0485b4c1584ca33ba565c547159528a61348a2894d3178c53448839a6e358c12d8d8490e72a346c647b188b601bc31a87b090a307641a948458f0e38ba3f3c1cf1829190e1b883c8838707fc0e1455f83b60f3a282c70d04f50fc62af8872855b324c1568d7686430dcc3614165819a41cc05090d2828f08042ae81be82831a2c2eb85bf00460cdc01487ed0fd61f9c42287a71022220c1ed923300821414190864307e2113c04b81470282059442851f589a2161a8d7c39d0732189c5874a75814a47d24afc95f14ea46ba37ec6fd0f014eae0db93a980b2431a857c5c30b6a364a830d061082a101473650619cd6102473a472f8e561cbc8574191832241829d3c5270a421c942b653a582721b9c19946bb9972108473846b58d6a1aec85d53a38b7e0f429d0c37121514e7e16a8ee088eb1b5423a539d89e611c29cdc2d3050534de12a8d36a7331b741a85397875e40829cac72707661d5a08ccfed023146ce74386e3881639b22a2c6e30a89339667291b28f2f07d43cb484b89b61ba223ac47522e9112e225884aa7273cec949508b8b6a405c2e9908aa723193433f538fa08219fa9c6ce1b1b0a0ad472a406b80d6186a1aec35d15594e2e2328680a0bb0ea482e4e4d9c9a102c72a45038a060ef29c4c2df05b60eb4152538780da02fa9c2c1e30f014e0e2e18216890b15d42b98484a703170c10a40298bae00a29bfc70f26fb1dd43ab45f18c820c042f8484b8a56212a9bdc2a505b94de61c383c6a6ef13dc95284dea6eb01fc99953738692093a9b8c1ff23294dbe0328198a6db0ee47f8536b8f16160a1e5c1ff07760f2a767c40b1d9d4da60ed907ca6cf193c42f8680a6c701b40cc535f875246f29aec0af1e814d5e1b383c8a6ab0d9c36e834f03b23ec29a9c5a10b5217f457f53519e4a45028aed327079932560fd915c99173254645534f8ed20be29a6c20526970d941e7433b83f60cea28bc7810a2e4cd29a4c3a9074d4d0e28a817ea67708247d8490b860a242a99ac69b093d27264e483911fed4cce1db82de874b128c27f41d188c61a12038c1610a820e9403881d0a0b307cc2979058935b14ac2a0853913594cbe313838f05494a3628b84c6a2df4a341e650e18b8643824acd16f12b14c768a0891b263948b62d1922ca64f3b843c04e9988163a6298ecf4705ed4c6614982d8a6231a5c24f52ff8d661ae42d652fd876e4082870d0e107a14be68a08f46a5d31b6c96ec6e706ed4b5e3a99078a56b06d49a052b3877241a2454c8a90d5d4aae1c08568a53f13148d4528d83b60bea4fbc44f13ed4a06052809f07fd44365d7808aa083193c05a48b385be015c16c484d85a62c3a001c37b00060a32266c5c3244d115605182fa8853058c88642cf8da2049422a863f012e10a442684cc84bb1a2c12e4101a082040215bc3a3195a22cc15b42c987460b2415e910a85930b3c6ca82c9198149fe4dd8901920200ec4a051e18dce478293cc50b113149ce7478cc3057638aa7f5c2051fd544e625c9138a4e3100492492b4a4df18942888400a4a310b47ff5249a1ae42641fe524180ba10c41fe52198b52169430551f38a2606842b251d3849e20fc01582f8a2cf10b41f3486390c61f828a8c791253544e634b91358a16127a88cc36f235919de22b8676833305841d481989e9714dc7a5479b8f363db2886c1f30a5e1f0c88c85069777142c5dd40fb81f6426a884c57d221943e62d485a50c21439e26986e8a15b0ee41e647438d12035c8f946a98782048c3e745898d5218b43a145098b124464284468388d21a0a06cc45901b142a61dc83c88e371e1438d508fa0063e42780c5b5248935e6748883f0d051c4e14e805b0e2534de1328de098e3143424c4b7396e634da620c5a70b560cc41a64c1181b643e2570cae103d52b7e20b8ade968716d46bc4b138b4e168c3064b098b4e168c3054b078dba0d3a57fd04f0cfd2bd666e858d01750446008800902212bce2ea85f895bf21fc20c841519e12a9e38390a883230644641818f196d09762ea833704ba17ec4468f33101a08d40008322935701243c749a598e226942058c40934b4c245a1842118e125fe2be857f0f8125be2e08c111525) (ReplayFast.packedGroup 6 0x27b44f1844b13d501ce0028b8907cd01a62d485a50c1d00f62eb87d6800b02640348005007a09949c187e10f4e01cc981813d24660d82039c005007a0994266857b0af24f344d280990ac61cd42be807309624a449c187e10f4e170c9e689a50ba248cc5b4931f20322d9204cc005007a099453c40738d1222a2034c03d00d203c42bf93d1168e01cc5a5877f082e2cea034c00506aa057a01ec0d1000a01a401e81450dd621a45a38707013100f603486eb01a22d4c2b7803d168e1c1c5d18c3d1aa101a606893cd134a15e43be8069168e25fc0ee8b53263e130450241dd800a0d545e1406981a2001401e8b53028a21a201ec0d10bda03c4039857f1641001600280d1007a2c840ee80690dd61c34385807301332e8c61e890880d3414c068803d03ba29bc5a993cd134a15e42be84bf09662e8c5ca85bf18ea35b201ec1dd013200f45a3877f0842106462c403d874e29bc9e689a512fe079c0129053094612fc25991811b6620cc41e82cd057e1ee45ae803d18ce01a470b41e7a79a26940f38b65096212a461a841b184d026600281dd01322c7496284cd04c22c9a1d3c6eb0e1a103a04cd3cd134a15e42be8155098213da01ecc671ed631fa002c7ab0ff6077406883a7168e0264002803d172209a495084cd22061f8425186eb0f4e3df481b403d81a207743d587fb074e2d1c01e857f148e1dfc9e689a50af215ec2da87cd094612fc259901717462e5441e8839187a035c3dc88950d5e1a3c07f47cda79a26942bc857d0af613e42b186eb0e161cd43588ba28aff4f343e689a4807b2d1c00281dd01a215e42bf813d02aa291c434826925421f843d3803d016611a2434d3cd134a16d46b68b9508364b645d1837517010e9e1d3840b173d0e9e2e1870d14de21a41d380b316222db4451813d007640dc53cc4a3099929be9e68c451349228e9e689a51ada314420d92d918ba0dd45f848698e1a25fc2bc857d000200947eb93d309ea04f45b284a320890e9e2e1893504c21c3498493cd134a15e42be8fd727a613d409e8b5d094612cc1d390448ff74c2406885790afe2e3461c877f168e25fc2348c2117a202cc0128a6f058231223bfc5c3000a09a449a80b30efd1eae2029309082e31223bfc5c30af215fc04c826925421f6c3ca923b08d91de63ed8795249d1dce0b190588adf4f344d28b95263e2d4a1b0d3150b8617420f3c4cd04c22f3a0eec1dd03ce15bc0788159279a26942bc857d09ee12fc1b0456f81a22e149e689a50af215f45b084c10ade13d22e8c25514f115be9e689a516c24c7c60086eb081e1c1c60686891aa1103e5a3809904d2440a1bac5bf24690d8660693cd134a15e42be84b3098213f46008b610dd61a2448441bd8b7e4112068c0d125a9057e0ee81e702b215e42be93e109ed03460de80d10af215f427b837520a503460de825304f21dcc139836101a22d1c2da809909460962068cb470b6a02641aa93cd134a15bc58b8005081e2fa425893a3248a20cc41e8839106a3ccc42987b90f5222543ca8b791856010c2fd85f90c820254369813d028604fc37586ed01a240dc3c780ff0966057c5ec88a315261c5c434440fa79a269420d84bf0e162f6481b80d709521fea0f1c2d3161e168c80041bd8efe1dcc5a393cd134a1de42bc857b0afe06f400b9095238e1d5c0f184a309663f1c2b48181074e03fc3da8839202d0e9e06a80d717da102c63341e985a6400a0f1d3cd25da26920dec1e316964cb40f18b4b037a1dfc3b981e903ba0e9c63f84b1018a2f9405b8916874f15ec2bf91c70b2e00242d5840283c71dfc3b985d10efe2d1c3b981bd074e02642be857b202e20d43ca903503c6033c24d8bd883c7405c41e87b9279a26942bc857b03c50e9e9e689a50af215ec06b84a9202e20f43dc81e3a64a03fa0dec77f168e1dcc9e689a5094612fc25981bd16562d3c59f9017107a1ee407f81810f5506f6251877f168e405c41e87b90efe1dcc2078b47279a269425f81bd03c6128c06b80ff03020e8c9e689a5097e16d40029017106620e440689ab112a4b8463f8bc90d122a4c16889090e6a1e0c1d383bd064a2fda970c4a3202e20d43ca80d701fe06049e689a5097e026481a8be90f57405c41c88950b6a4f344d285790af64b8454941e3a79a269425984a30efe2d1c04c8c67202e20d43ca903517b106f69e689a50af607740f181bd0af21de43d551498b521b123bfc5c7044e005c38681dd03d203149e689a50efe15fc30991bb0d01324e386908c84b309648a4416782ce324a92cd25900514f869e684bf13494f7e011825500854af613b92bca293452480b53dd84c2438289dc00722754f6e0dc8026a7b3001c12653d1a79a4f444d253d78e0e1d9a9e8c4bf27a114b69e285430a5a266a9eac5df0c1d103e9d9840ea5c74b8c20153d382aa3f5e2bc857d0e1a13f263cc5c118f130f6344868b27a62e525f6c57d0af62fb47eb8c3ca7a74b645c053d18e0e414a5fbc38717ed0016011802500094f3e9e28ad0a4c3001c93053cda79a10742048c48a79b15ec2bf8fc7083a107c5a5528d8ef646fa288c51125194f2e8278680a2eb1b548ba53b38b8e4eca001c68b0b721cf430e86af114a1fcc4068002a56b038495a5393a3ce09bc9c953c9828a1d0a240c0d709521202454c5c3094e22a21eec5c50e12)) (q (ReplayFast.packedGroup 6 0x33d4655830196ba0c046244a479bb20abc6ff49ff994a0b1c6ff48e9a67246fa2bdc5a1049d0afe2f39372857b4e9c2b242ad841e4002154c2a7057e30f415f8c5d05520ab4474857b1f060af415642a9855236941628dc291d30ab47c1857b11d24bcc497c277079123a62bd82a913fe08ac15692f3125e08dc1418ff106e2446456c8af915f625a405e8cda8bcb07840ed81c08af73ee41564579836206940af455999fa36045908d748a0b134483242bf8552442a15ed14111d10aa615682a71676156405182a920be0bec107812b0a0a4d6a154c2ad0ab22cec16082bd055238dc15f8cd9054e0bbc05180b30b86462c2bc80c30bca3ac40129245094615ec00a8a47005e2c5a2bdc5c31a8215ec9178b2e8bcb177c17780a3217200cc523857b0bca13722bcd18b0bbe0bbc05180571d72066c06581fd0af244f43f7829b01163e9c00a87310af60e742e28699207d15e62028f471d69156659d82c1057a0aa471b82bf19b20ab41538559228215e48e0864f22dd15e675c8057080a4c7475a455985da0bbc8c58a77099a128c04490890af235042bd84af095217942e286931d7a3aec2ac8902965f17942e2908d1d2d29de17682ef23163ae402b8405082a022475a8ebd0af218a47d390231e1e49bc597857b0aae0e742f285c514ed2cee16082bd167637fc1568ebf05c22d76624830d174d2cee59d82c1057a0aa471b82ad057e336415380b305da3afc1318fb9018631e400a8b5c98f335042668a2909523ac48fa8eba96bb291c1188b5696770b0415e82a7057e33641548e37055a0bb475f82631d7e02242bc8d410af63e3426687d9095e12a43c88ebd1d7606c45ae85668af72cec6a0457980ae15e40d4802f0af5319e0fd8f36988b1b5c1d348e99fe23c1a156c2a7079231144748fe7079a3c840eb910b055a4cfc5878057053a3d440f591af001631661a28bbc855b3f9c7908c45054e022415648e991d231141e482a72216319c15582c518b235fa633cc45221623a41e482a71b520abc6bb8c59a67e2c3c2d385a30c4e103c30549338f5616b2474cc4507920a9c8858c7f05560b146bf8dd1267e2c3c02b829d04da169c49988e9018619fc63c8c5891d30a9c99f867f11d124ce622910b054e31fc15582c51afe2c3c2d38dd104da015c14e83c90d0a27fc499819b235e27bc633827c98ff31141538da9055e35dc9db840b1b4531e613e836304a21dfc0b8916091d30a9c58785a700ae0a74474827d06c609440038f231ea1319e1a0877f04a207f48b64933988a27fc34283c9054e23a413e837106c604ac9038c6705560b146bf8dc31b5e4edc05e8dbb087e24ca633cc45054e36a46d282af1aee101c6334c7589b20f92156c2ad05560b0c6464c67a76e368a624c0230baa09b42da8c4898bb030c1e64c59a4c627ba622cfe7188a32ba628d20704f931263f285f905fe334a622c2a7187b3c840444c398046175492b4c35915a3b12613c44b04a130863e68086981b0a9c600d02101112fde07080128e831cec3a08e6094af245c46b80f711c5207e5568a5712891f5640f87d51cf12fc664c91651b212fb6394851e97d31dec3404be582fe057a5ecd39906a2176c3054bd185820abc6bd480b901639a25e7cd911c4a0ad47434bc989c6137c3ba877b0d0221a25e1c5c1042d16762de85c11abd120e2ce8617090614042014bc1a34e486a072c0e502bd2e063698b80915f42743094873915e21ca5dec57d065d146e28d938497471ca42924b9f8e4a05fa5cac68f0c21113639781dc82f31134555417582f205d40094b918c9a4d6a5c6cfb31713105c2028e70970b118c7ad4b81845a0d647a94b79825a057a5b6c2030146057a5b4c3f70e5a40e42234b6589ca4e925b0c1dd000a3c625aec4c909a2479c7584b57805e00ac0af4b538b6612c41e8495f8962170410b8f6312de1f643c1885312be2d1a351c0ed0d464a3a59fc4b1274620e444a8833101a03543458b3f18f247e41914b4f84d213325a5c2d325b512ee25d92c0968f1a242404b3f8b8641b259dcec1165712c42664b278e160dda590c4b11f1e3fe49d14b1d91ea4d3c4b84b178d3a06740af44c5898a47ba2c5c58b094a12b46aa458b8b16356a588c64f0412292c0518b110ff619fa588d0ab14963f9c327838d00be237415190750e063b1257ec349068e2374570c05f02bd29e636e90a6946729e48e58a3294f318d457e4a6f87fe0ff43128522948f030c2bd469585de29922f0d3550efa15f42f046938d7e291c34986950cf60772523cfc30d7d00160028b888bcb00142f24475800a11d24f1c005250d1bf600286fc934b0014732497f800a432228bc0050a2d240e002933491c3001464a48dd800a4c9a465c00522b923060028ae0915b00147a748a9800a4ab2389c0050e25081e00282068e2b001438a48a3800a240a436c00516ad21a600290088ff7001471d47cd800a238234dc0050d351eae002909a8f030014456477f800a3c0a3bec00521c51a760028bc08d1f00145de45d1800a3dea2bfc005255d15f6002869c8af700147ce40e7800a039a179c00505e515e600288c08adf0014436444b800a40ca20dc0051195103e0028fde874f00147f24361800a3d7a0f5c0051f35079e0028f4283bb00143c0415f800a07aa068c0050d36237204cc9e5138e) (q (ReplayFast.packedGroup 6 0x3122038c0710cd70dbc525407181f601c48cb8a4b054e04ac13b84550cd5231e52c88c7128932c62df85c30b76375255bc5c50e9e21a245ac5c50f561b02038c2a7232e04ac0a48071037646dc03d81a300ea1a0427e86f59e560b02038c2a7232e04ac9c580fb232e13fc0a48a4b054e04ac71a83bd04ee11548f6820914ea09e41aa868111ce112455d8f6703ba24ac1608dbb02b60474353894d01f617b40a1813f155a01c437a88b510fa32c49368ab69c6b03ec525820914ea0a9c8cb812b029213f427f8c0d8c0a17fc1b182090d02030455d8bbd181a1cac4c387751c693b0602c84469d7f29741074ebb8b8e441275ccbb1200e09ea75ac5df0efd3a5e07d86051d2d3ac62d686e90ade1cac1de4eab858208c600a82309d2f401c0a44e65828a3d8a720cb09161d38ee58788729c6f0bbc13d472b83ba07ae0f5872a981b41cc02b8c0d03b938d67e3862b0dbd0b161628712824301d40904ddd87aa46926dbc6271c69261e3988db6841f1f3404540fb9bba03ec15389871c6e19fc1078e3b06e2088a71dd04f26721a6411182290502001c9aa86f8930f261c07d8e3723320dc41414e379bba0a9c095867e95f3003457c489b8d36442444d4a6785fe299a038caad14be1e2c0384e35871e0a7a712c69b0939385e21a815e9b47368c5de4987930e385a444c2091111385e15380fb1e19261e6ee82a70cfe465c095407194be294c038898694f73e54233498b936a262c2a58a7a9bff00141f44ddd81f619aa6eccb57049137461ea8dbb85821f340bf4da983fa06fa6d1c34b068a0a026c0c44b0efd2bf653780ba86171d440ee428783b60a1a160c0c30182057a143c7650b4e1dfa07dc287213203ec32790ab058103ee07d89cf06162aaa184c8d7061224ea4f9c77507160d3a319c02b049d0a1e1438205269618cc1538287213a04ac33f80fb25e605248398057054e0a1c84e812b01f6028c57d8da305f527ae8a080af12790a1e14386339f2203ec83a92f2892f00141f2428781f605241539073050e125c4f5812b0c6527ae7d883671eb21df249ec3c515f9125e1438149054e028c104933b02560bec57e8a4a850f03ec24b828705e218ce33f92f2850f3604153849700ae0a1a24bc149054e36048ef914100ae019407d83a30146082482f908f05f6464c874815f15aa083c32983b1203627bc49e89f312f21e1431981ef1e9627ac9cf8491092e458409d4d8181f60bbc33f92f305da052483980fb054e08246c08da3a2c21a0a6c0c3af034627e40af85a71e912bee0d1807b15f515ee1108223000e15ea6bbcabb2681217e8a0885e9aeb0bb41a946838896093a2acc34903b90b060538682855f0b04157855897a312bc5e88d5589623be22c5c4af0b1535462c584b11de11cae39585ac9a83442495c4cfd951e0d6c4ad4cf58b560a8a624d2a5098e134c27e40fba0ea03ea5aecaad150a336c55e48c1955a256c8bb8a8e8587236416181f71259157e2c9858d09c22302156c69b098d03ee15380fb16ba157c97b80a321620ab48a6455f96ba03ec0a482a718920a0411d855f232a075c0ed82f9041e4ce480d8cf520160ef22afc2a70256157c17c4cf58256194c66bd2ff2671334e377939296bb0a9c07d8cd302920ebc5ae8f9125ed334e669828101f64bdc17782a719ad1a7608a82050d39335e7c880172219334e1538371025603ec139845525ed32be2d3829a994b1ca49ac4c95802e473a646c4b50b2d2d765ae90069903039c24e4c7f8d361ba263cc4af09623aaa62ec4ad1a713126139837102560bda61ac47507cd1b9637286e10b5903ee07d92f6981b134c26d815f071a0ef40bf90230aaa147a473d16911cd2cee31281dc8e8b0f5407740fb84fa08e411b823b02920a9c8cb8f9102562ebc85888dd01f6082405183af024227e414dc5ab0dd103ee13e82391f22028c10482a7232e04ac8588149175e3b8414188dd06de3ee411b823b04561d1455d829b01f61ba42708ba69443264c5578aab14422a8214dc5cb05360ef42c690468e8b09f47c880a304120a9c8cb812b216205241418baf11ba3ee4032836f046e08ec115874501f62cec3744ba78d861b141d88b5d8b4627e259dc14907460a9c27f894309a6136c0af838d077a408c35e8bed165f4b34556474582920a9c0958baf1dc2172c27e84d7221240fc7a0846685370a6c1c685ad02be442409d42c78e8a32041638d0a8dff1bfc0ee46a581ce1a9257cc011027523060af84fb118204ec523c0e7098d24ae26d84fc858b0e340af42ab89b604ea154c70503b9052615382a9055624ac0a485c71fa63f240048f1510ca0a843138c3482930aa415382ab058a052433f42c592560b12426c84d0b463f22495c2a9054e0aac08d907505560aa4153908f25e50b161559306858724c4496901f12550aae15482ab04f20f22155c2a9055609cc1e442ab85860aac1628c0c86033db427e42c58b1e0aae15382a92002168c57c8b0f0b8e09cc15582c50602291a57cc2a7055240041078017175e2be40434afb9e4e2db257cc2a9054e4004107845504e6163a53bc5b5143115861ea856093ff05340a9815e84bb1bbc2d9825c93f747244fd42c3858627fc53b82c706023afa162ce35055e3afa155c2ab058a37741808e4095b33d1c66e4a778602335a161c2c50586) (ReplayFast.packedGroup 6 0x207c13e852308ca0a0c10390ab054e13f437a91610cfe0d8c37c46f580ea068c03d86f4903f207c291889b80e22e1442fc6810c923ed45c6481f949617fc3028523040e0a9c23184650cf613f427f885f116a226c0dd81b5103d226e60683bc90bf13fc27e80711fda3eec88485ad0c563f1c2aa8bcf1097264c2a08aa8903f068c26384d50581140e55d85028e5701c49c645cd8832101465c4523840e02cc32e825300e20acc066846308ca148c8d88f290b9a04f486580a10e5609cc20985b50fff4954022472ba196028404f828121be3ffc00c810521e23cc450245cd8a4646c406684652392205403882090cfe03143bb864916c24a0419990fe8a47081c1598487854e433c52544138b9a17542e983e71bc90b0e0389272855b01c470d8e55057632d2103c20720be193c52582770cfd081e1538a4b06c6081c99f8b0f1e0647b434085a70b560e3442582c0840f082415382070cfe2054109420794960d8c10482a7276e36dc03886050bfe3b6440a91c9018a4e2c3898765075e0ec42d58eb121a215a42098201936a4f3a0a4c6e5069d03ee2ed85df040e41cc469407181f608041568071115d04ae0f28f4d05f501c60a482c3055a427407d8201054e04ac3408ec5040a0f3c24380a700e243ba243c8a9058e41f2194caa7116a0c263a7868e858f017c8e842ad840201c497982c705860ab410080fb02920a9c32786030bfa046c78d85e1154a0bf2163c20101f6184c15683291e360a9c09582c3040201c40a48f83014e0b1c1bb89eb08d10b1e15683290586029c07d84fd040243e40388f1b029245c424382c7028a0c22243c3cf03b63d5c0ff913b217e45cc7b64329854e080408d80fa862f3fdc44f84de855b0c5c07d870d05590c5e07d82010c260b0c18b807121324d9a18bc149055a0a9c09582c3175e080403888dd25e6029c17fd2dd09f90b0e0388328855f0e1c19685ab13f10806100807125ed080610080a7040203ec0388f83055e09dc42f42af84023e0c2248c4d115603ec304831712990ab67df87fe85571eac156420191560abc15380fb0c1204ac0a482c3090e3c6c6db82ff0402457c1d781dd053a1c4c006801105550bfe0a482a71e3636dc09583af03fe0774495871285870b0c15382af090e3c6c9db8af4858703ec30484fd054e0abc2438f1b276e05246db812b00e20e8c29181dd1256134c16183c50e260ec486a8aaf12261e1c17f80b714d645e44c442c382920a9c1578f1b1b6e03ec304812b22e242d4161452380e224b2243c0fb04ea0a9c86786091f2a13f446a812b0d02112424344a189ae1cac0ee8f870779121e07d8609128e0c5e5568aa9144a2a02161c07111ee0bfc40f42af854e03ec304812b0c0a17fc038814911563a5c157915f120e022446f908903463fb41d788b523da239c5e882c3062e299c48b431789c2131c34d84a085871ca429181dd1136439a157ce9701f60a9c304812b0d021124455807102920e8c3ff8181035e06ec0da8fed075e0f3c45a91ed06c613f44d284ff098e121c15783170585251e03888d905fe251a496c92d05fe29b275ac15504f5232e75a827a8fff0a9c038808885fb3b84456407185fa3e4417e807101f605241538209149603148678703013e3c6c43288dc80e303ec3ff80710c251ffe3ff8071054e2c423ffc7ff01f60bf40388149054e033433d8a4b2406103c6db8f1a8fff0a9c09582fd00e203ec762820924064ca478d42fd81f601c4465909d05fa184a335cf2705810bf603882a71622292c46582a7213a04ac0a48681018222a40d182a711964274095807101f619ac525938b1d8a2c3c1b2883f0ffe0bf44ec47ff84c21ffa17ec14900e2292c4658203054e4274095938b0d02112407d80c105fa0ec455d8065074622a40ad81df1b761c943479385154e411c294898b94e625d217ec365213a03ec87c82a715760cbc3358ec5161e20fc0a483bd130e3c344ec856905fa262c78a4f0d86ca427407d90f9054e2aec1978149077a261c2b4812b116a19ac03289b51e2a22a4902801511ce2f447864f1584c2095c6b54f0da13a03ec87c82a702560d940a483a31152056c1c8868f270a1ba453984e512f5232e4658a4b054e03ec03881490e1a04ac5d780a302560ddc17d90b106922372465ca4b01f61c344654f0380ae4cfc46e48cb80e2232c30980fa9d771a3c7d54e35a0a2467a465ca4b01f61c344658a4b00e2052471a8075034601ec160813106ed38d6465807101f643e423282a709fa03040618a4b02924584859837702724784809815e9197292c15380fb0d021c34095466b8b8e3f22038c8ab01f60a9c3358f91041205245258279102a01c41d78713056501c6465866b00e2465c7c882091d75232e52582090cd603ec062809f239203341b1814904f20a9c8cb812b1f2217fc2328e35056616ac31488cb1b6e0a7437483b1075e43442b480ba9d7703ec1538b091d763c6c1508765001225fa335c66b029201c40da82a71aed25163c486f680e301c44a2836f21bd2516038919701f625147818f95161238d2781c94500e23bc61048a5a9c6b03ec1538f91041209e499482b2928b01c415391970256082407d81490bfe1814525933104f23e44066881523920314232809f1e36232c6db93b705421c4c2d583b1075e3ac436090d10ad2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a14325870d0ff9081e04c846520ce35e48db820701663f9c93a938b0d0a192c3868377027a13bc30885af1c1223a470c8a111ba923a620b8dc5133e383a335c09908ca033204cc0991551118e1958ba506590e063ad93ad0ac902664f58b2301323f9a0e8c6f503b9026604c858113d6118c03f807700fa0b5416b90ab070222ac10483ad170a13fc27e81d10bfe09dc47480c10cf625fc45a866b12f60b0455c86f692f7160492148e993d622ac5c2820900ee29745f48681146a0ccc05a891b20c11bde0bd80130ad2291a335d02909a201cc26b800f098e4d0c9c241d189fa27ac03e807700fe1a140e891b104fa030c7ff8f2b09be227c6e8446381320dbc04c866b019a118c4f5827905b63d1c76c91c904ee417c30485ed0b020d5427e83b71972077486886cb136a2ab487b894c8cd702641c0836f0132160427e82091f2219fc0668463239227ac0628a6904fa086c10e91a5174a2bfa1c0c371013327ac591809882cb3dbc384875681333f9c04c8cef040627ac1d18a750dee019403f807700fa0b5484a8f27215620fc0b284490582056c2c0866b070214e44c54381936a0e048b1466b8ada15a41c0c4e502f61f0455c4165813227ac37b82d5215620fc3358cef212a080c53a8ec51f6a01fc2c0816520de4aac1c089b50a7225ea37bccef013219ac76285ed06aa27ac06690cb08924a045db88e909ca1bdc29480ba8def2ab43c5936b10f222c47a28a870ded23a62c0856d017514e678a8ded04aa364204cc8e9090e33bc29c89eb11d201dc03e8f270406139453a8fe713d601f42c082d50d0a42ac7cf82c1075a19fc3c08e9115722b540bd809892f70eb404c48e993d633bc8e490cb013e2edc1018a750b023e7c33f891b196d14e6474848711d214e47f389eb05aa42ac748867e8a731a14677814f11d20b040ad858113d601fc2b680c1089246c433584f504062b5429c8d3709a23f9c0328155074629cc4bd83211aa134de55c8a0501ce434a474c58119de080c53a90cb013e23a42b6867f123602ea677c3770cd71c343354cb993d60b6c0e3809f265d19ae47485810cfe3e7c324866b090e47240e39281196f02ec656d1d70ad131d64f5881502d60b6a61cc0e7120530d61308dca98634cbc16d48e9976e27aa2b7c60923624d4c474856f25fd28964a08a25146128d68629028944b28d45128a1c981b35040ee4bd19ede103a5d7c19b16ad2df6386837696a70ea46184b2f8bf244049c04a8d951a361412b8d649623193c7484a8d84c234da536cf6f115929ae1c5832c94cf01841fe4a1996ae0932174c07500f6004a116c38b10d902763698783013a08b438c82e893d7081c507450d8a1a158a4c4c7ab23e1260e39281dc928f1ddc3ac40c782b240bc063492d8896092a495c4751bfd23de0bd852091cf04c4009815f01d20d4a457c17b242514e62a0853912f51afe5be917e8a4f1eac35f45258a4a149c259849c913712bc6aa42318b6e08c2448d3a509f9222612f8c38909b088c11085a127b108c61348a18840f08c4103889a903f01c45464805881638123ffc3ff19b9148e2d686e50afa0d32161c62703b908c6066820784624cec10382a70586400c291866ba0ea19fc74885f795aa273a291d0eb0461104e814922900e50b0e11886eb08c6081c03882a70cba02cc291866b044608842d085af0b92001c00c824f07ce417c88e82c31e52234420985f711221e9c41d804104be2d4c687466b840e0a9c08d85238566148c15382c9102a41d4444867e8a47081c1189353054e0b242918ee1154a36da291c67b1159140e0028c7502bd0ca69d6856c8463081c153823120060ca2243d0951fcd0eee72e825f1bc50ca61dd90ab06523e7c8d8820708ca118c038865d0166472440a8f290cfe08245b086490c9603140509281049a104c243813d066602ea243c5b50ffe097c6f3840b1be10eee1948231040e0a9c1dd907510990eee1948207054e2054588867f11123f9a194c48704610ade15b8071100a32b2118c46508c6081c03882a70cba148c06180c104623e7c19482b1215619fc52583bb06ca13f427f8139058248140038c9b19de260a1ddc0710562207406182a70166140c1bb8ad50cd6458461a880b19be2862194c2312362148c10382a716223c0c7f342318a4611941038071054e43e445782b12156292c118836509fa04e437382c1202648141a98007216508c610384630a4622bc525807105620a9c1bb866b22c240a429188af0cf60a9c10380710562119452583770cd62aec5de82310762261c2b4881e8463148c1038071115e0ac452583770cd60a9c1de8523115e081c855883f00e2234433d8a4b06ee04f415882a701660eec55d88e700aa08c40bf83290e4a00fc5d687550f52143c41e842b07a1239e06088a8915f081c76282a716222c3a335c07500f6068c335481f84022f3a37ac5db0dd1148e10382b30a46188c762867e8a470acc10382a7162208249944207840e3f9a164c0710592361c65b82cd1cbd081e8cb88ab040d140e61392291b01081e40f86850dea0a9c1038523103e119400b9205058222bc7cf8a4b200e16941b192950a0522be29186f5002e0a9c40f92052362119423192fb00ca0e8c2b7867f1f6a1ddc45381bb165e227c293481f8a461bd400b82a70c0a08a237ac81f0d0a) (ReplayFast.packedGroup 6 0x11a422383f700d6051415d8d2c80d723644b5896712ca01ac49c42bb9a320aec6414a259bca36dc0ee84d71e3512263f28bb104f613fc27e8229000e0f3c3408f5b03b2413c5cc8488920b02648c147e586ba04d236fcde11ca6361485785d5165d0cce12b8ca280c7018c6c340ad85c61f9201ac0ad00690c5e63c8c5d1a7d0b0e16189f8826b026409a82ad8d0a4bc433f4135879e076c7ab81ff03b20f2404c81350cf60ab41dc8a2509fa11a418b8bb1120a3334216856906660fdc36f431789fa0eb41dc83cf03b23b1418b8ccb85b6379448243178b8e184460686df0bba0c5a512c3c9055a0b5c75c8a8d139d0ab609a8449079e076c7ab81ff013213f446a8089055a2894656c09924fd0ab603882ad276e393209ac6811eb6192409a8cca8cd732b433541359f6a04d2668c05d08013336666841f08423aa2666ccd1083a3332335ce9f083a19aa74fcea908123a7a7aac6b70d7a16b27a9c7cd01093d4634d84989e9f1eac8fb4299853202126fdc9d913ba25d41cd89cc8533016414c862a93ef005c80a48f39bf6095c72a47c98f9227dc4794f4ba26e08527a4c4091ce13d0e31387329e83112c50c4f2981ca0cba793c09908d13c6e22384689e2b42fc4414f0da19a263261ccc3902bd3c0e6c682651c9d220e441826b1519333e34785ac9953333c137825b19513bde2ef91d29db300340bf8b569d431094968460d8b8a1832667cccf04be328a2e6c5cd20c9366675082691b313ac65ab90b2988342cc0078c408df71bec1d387ab27750d764e7835d12993a8e4dc835d127d3a6e051876486af2a044a68357139d3a6607283309d2f116c22b891c9a6f12fc2b64adf82be039c69b4acb898238720d9c1b307d121fe56f887e935f2b2c4d741b39fee11d20d3c1b3034e057a74ac1af0346057a725c5a120f538f604292fd010d3546198933d10d9162e2c58d5094c3273453089d89c6b256c49b839b1295386e5578a910736264a707c1c512f938161dc82de9bff01c413190e087f72cec1fd417782ee148261cc51b187103a678880e581d203926fccaad139e17d45554b6996d2276a6f6cb3b08012f961e283ad17c935e66bc841d083e33026bcce87084232f235dcd790d75256652b830f12b11b1e34c86c69bcb4edc1d6921a9bc74cf43d54b3b8c422cea6b2c91b1ac93746285849a9b971c2c7fd4a6193ba2d4c4ba49c59b1a39ec78e8d24923f242c4ed88eb060e2712485c90b06060c3c530490b9216247a63ac6dd18e9284650883308dff189c31186fe96f74b245bd84af1ded361e98e8cea9af3102c2068cc09acb3ebc0ee4d5592360ffc1fe872d0dfd35069a891569a6f143c24f4c9585263252677d09920464d7222ac1dd08aa4cba513ca27243533ae86b817d2435289e0be92e6912316344484a0180e2280451389ba99932c542224cb9a0360bea65bcb211b05325612285ac8dcb1b9486c4c7586ce33aa5e7c071179d202e038880a979312ac9e4481d80e220725b4c63523952bee038925a855f0b541574a6b80ea2bea143c2ed050d0cf625c833c909301c44244a478962410a158c07105610c460388310862b01c418a431380e20c4a4f5c6a114d526d61698c94931b07cc7aa46518ca22da23d8c5e703b90c3618687b091d31e248be474389561d0a2c4c7890b1119de2a0867688230ea420847e584be1f92402c4b523f51736221897088cb01c450744058b9a39ac2068cba826b04d420b8e98826b3a7c2028ea2813302642328685013204d43868f94826b0264105846501964e2c324928120ce04d405a8b8c826b02649c5820b08ca032c32492810bb2419c84186110b8e2e3440289ce813326d404c934d026a3f9a45fc67b27090f5620e8e74826b27ac45f82d5215601fc09a88e901320eb44c683d50d09263610489eb075a026445f82d5215601dc03e807f026a23a40988a730b420f5409a88e901322fa44c643d5818613f409c91e112e20f545234ba582620d3a523d2f51b7522fe40a91c9148e04d404c91b11f3e0d4c5d282091f22112c5ab88be974b291c4f582df04123e4433f83ad18e92e163c78a7590660f42523c099269a02644748135102a29cc2e38a4694e738d43084a47813227ac16d813511d23e4476c82df09fa1b9c8f081dd2166003499749b5a67602624c5c2db14220a9209ac099267602649a68134900b201420b8257199120166fc8257100904d65c2813492f725ec6608417197525ee20c88e7884239e23c0c2611b3104d65258135013227ac4da807700fa04c447488e70f020b02473c9eb1fce0eb4467813516460f7410489b500fe01f4995807720de032c34091a512364aac6534781a1f2404c7f34135936a02641a0834513d601dc03e86850182030c473813502620b04074815b08923e7c03f806511d23f9c243867f0f020e8c1d68ad5092a25ec0bf851f0a52262c4ec49b5936a292a508c2db070e0b7a4dac8e9013227ac1a2834120be3f9c1d680cd136a19ec0ee886d0016405465c49b593d602641048fe7075a233c33f864b239201cc528497b89a203b409a90d291d34cc404c43d589fa0f548b5448989122f2204cc099149519ae2058e9a8b5f3a541368e4a840f4c0471e409993d62c8c04c820b08ca27ac3358077040e4cdc3868a752716246c8208b8c840f026423282072716)) (q (ReplayFast.packedGroup 6 0x16fc3cc40eb81d6408a81bc4ef2067080c52dc09914b5408e030851925c530d67c48c350b7a3be261ac5c11f1127ae1368c348e5b26842a08ad08a6b27ac29a451fa34e408c151872d0a3d2b268e48f911bb12a0e1d189d9150625d2320c641109128de6fc881d137114ce5178533146d14d64ce8535159123f632f88fc9e1f3a3c7248b211a5932be2668d9482df05bc7878caf1bd9377e6ef8df11be6000c6eb4f97836a3cf20becf97068a05f2812c017044d407e12f8e8c9c2309b47084d45883a102c6a25019846e4502468c8d12489404e1d588dc9843022400a8c20996f133465b8d9694df29bc290500b955a24fc50b8cdb14153a0e25684a51d05402683e863305ed37ae12f8dea9a7f097c6504cb7899a32dc67f452b8a5634fa581c5710aea15dc5814f039e061e061358780a003193c64d433f82460cfa12cc5b504b114ae9e3852b15991ec61258e911fee1ec27fcc53f2789041e083841a86732ab47ac837b06720ea43c58ad09fcb39f42538e889b33366413782651b813f7e3d3800100850ae62e0925c80070ae40014fbd80563ef27ebc3af220d3f4e1d89296850f078414342f18c460bc22afc4ed0abd104e2ee8412974f0b545d34dbb818636ea58bc015162d1a4e2e2869284b3175412c422d8eee08b2782c4b71e0914be2978acc9f93043c08380128dc34be49db42f185e21d92364d30d0d9204b4470434d8b521b841a64fc3a0c6371680d82f89b6f4544419432b9b6637120a0c25b02810396072832a95874acc1bb49eb8a5615044cd46f985de42ca1b5c36b04fa0bbc37c46d184be343a267cf2526ba36da1c4c9eb07123602092c6d1024a2b0c2674fbd85da09227d9d28f0b524a62528c4b714a1369e6d389129f5f13b42384c3989aa134c61c4fab9b0e11127cec17b24953e6e6958e8d06ea391a575cae90bea2baa7c7cb35092d3b763229206950f1b4c543490d85f6076c8564645a1322432055c645015602bc1f24e1184ae3842486cedd1ffe168448644b9897247ea7c6cd9704aa37ca7c3c4e122853df61b9836f0c252d4e48e892111c62d4c4884f7b800e40527afd2f924351dfe1b1877f04f93d664c7893719b626724d1cde904be39da2c1caa9129a2ab466d8a8086f729fc4a58cdb15350ce619c899d07522b4219ccaad0b06268c43c887506f6206c4128339118230744c74b5d96ba2542628cedd12e1269e1b18c509347160c71a887519b62094547898f0fa229fa32dc3630cb51bce3c586f28a6314c45728535134514c62988547134d3d3e2c6858a9e87082c7524f2d955e152c4c94f1ba132435c9ae4c4584760bbc6224f0d84fa0dac9034d19834234624d9c34124451bde06186f7058126be9a08f3d01ba037c16049ad935a26cc4d74da99b5202949584f0589a231aa76ed0991ffe40747de82f49d8309cc7e74eb982aa45ea74fce9f214a39d274fc41f082a32ea74bd26718553986128836b0499394e6738d8d04d239da726cd9104d23a1270fd1a5219537864ba806d11d536de4b882491d2200ac2234d8781524ed246cc94d122600ec4e741ad949223620d0c1ad0342057a6c2caab08b6244a6b8c00f253126be4d689ae924f25844f3803b124d07160fd81c48ce717d433949b38a62151c4d94d3fa78e2b42693c5f511d13466003918c9133346444c41c5838a40949864d19a21e233a67bcd7107b636c2671c7750ef6303266bce971e09333620684211db918963128fb4991f43c464741a7834e15b2610c1a918412e7e125844b0e4e092c1248dd9089600340078b9e99974e5c0d94ca989a60772651c15f1c4a01745374c798012086c76284008de31e2c67b878b0de1228e09788a298eb45048724c5d80b627fa5ccc309154d2cbe58782b095c33eec3ab406b9f5201aa546c00502be01cc0548012944b016c570498d93722ab41ac8a0a858b1d94162496b8f9a44ca436c0e110d925961f183e50b4e4a0a482cf670ea91f9626985168dbf16346bc406b9f2a01aa335c4bf1e9d0cce04c82ac80d71b7c3f28bb707920eb41dc8333050201ac135896480d701ac9a9833323621c3c33f86490aa2193414083cf03ae1f945db83c9077219ac97d85c9044e41e400486971a6e2bf2335c3330d0a19fc7cf83cf03b63d5c0eb87e5176e0f241dc8ccb092a19aa3f2c3330dbe0f3c0ed8f570502026496546df80d60ccc8d8870f0cfe1f9448282810cba0f241d68bb70dbe25946938e1f25f61084654496581320d5a36fc2a71caa081c36f92fb19c52416199806b23621c3c04c93530cfe19242a887e5079e07fc2b688f3811235e246cc43102bd1d3e3a786fc8fcb19243258cd68f930e547a1433380d631d419944a1889a21b21abc4a111d50cce035860906ae0cca250c9dd139a27647868974866701ac1e781ff0792182425089cf151a23cc84a84210665128630487010c0617f43e4867b115a0e9c39484a08f93395404c8f5b1c9e1f24546909519c5128672a841d0ad23942244ce611cbe1cec72d446996763e9a01ac13700690fde21680ba80d701ac1e483b9075a2edc04c89131552264c557898d10ee1f1c9b18a90826b014c760406b826a01ac140835c857736345a78e7680d71f942ff8905091219ec5078bb104f604d404c807109fa0f2479683cf1f7e0e8c88281d903b6289425088a30b5a) (q (ReplayFast.packedGroup 6 0x1d04747416d9d0e1cf474441478afa1f240ee4105820a08247f88a5a820b04148e4816d028e080a10dc0250f2505b68e4881504122cd40628f9106c6465408282730eba05b42638f9314b6138410d809f077a11544c387be8437027c10d88c90f7f0ff457a416d8412472440a816c8ebb0824062809f2392205459a811d07fa2bd452d43298eba258c093895c840707f452d416d966a033404c92b082b32cec9404105a32e03348e480c709f613fc230820b018a027c2c68af515fa490448d84930fc903b61948564818f0564082820301da01ec457815901da238406380991ef903b604c80c71156184c3868159229a205404f80a1191d031e0b68159020a080c3df807b01da031c457c103115d03b60aa810501da1c2c3618fed02b103b684e81590f7e01fc1b7816d00f60414101813d0132032c7db8aa3234a280421580ed1bf23e6a3dfc0cd02db1efc0608159020a080c4d6816d0f7e0564470c07500f6374a0b6c16d02b204141b6c70b046505b650a87bf018205640a788a906da3a540ac80750182053c470807f02da01ec5d88bcd06de400c56a82b1137128563df8159018201d403d81050406374c4d6d02f162d0db60a787bf02b20304454816d05d22ae40b9857902aa02641b789ad09e60db4382846708d2133a4d6c1590f7e01fc08289ad06de02647f68a14935b09cc80147bf935a05343df49ed955e18c455549bb8eee1d5a4d6c159013245348e48da8915f40bc8d28b16818f056410180c68f7f056408181090f7e3aac70f47bf82b201fc70f4455813e0a8417885a70b561ba422a471d84ae35a223ac47507d11b461308c8a8d3b027c61845f78b962b822a3c023007d0c8613982d305e9056684e869d0bee151c04c81590c260c8435f82d723591a76190904d0132056419085471646163c1d68a608bef033484e8321209a0c842a381050406026423387bf14b6029403e869c80c3111c0308a2f27090c861b983208acf1b4469543938e0a111c154806107250c862a38567020a2c8c19045678a8e1c742b382d71fcd159e2b3814f04062db404c81590c2617da38ec20314b613a4062836515ea27b494045678a8e159c8e482d71fe2066c2a381e10ace4724169807d020a02640ac861302aa080c27a846721320d94591902520e24aa42d18035115e434c0bd80e7135a162c38e8ed708163bd22b3c1050ace066c230809902b2184c0aa854716464aa450a456783c202640ac861302aa151c082856713763f842c68b23142b28546fc8b7a942b184c38e89d3157e2b043189184937702640f0856709d204140aa82030336163446581e11445159e10180992585056610191951376029405180a1013e07940f08547020a080c04c836f02b2413427a8567003208745fb8f311eda285414090291612485a50ac2511ffe179c50245678506159c5848f6d01c23bfc4c549bb8a8e432c03e807706de374c082869c9197162c551471d95d6279a320c09908cd159e46582828a8f4274525871d0406053c2a38017041d151e101854703363edc45585670bef0d946ec85f68acf22ac04c86128a8f22ac38e9003013222ac309871d0182053c10183650f9a151c32084611fe245844dc8ad5057e404c83f45478e3a053c1608365013222ac30980c102aa041410180710c8213a4230858d22c2151c56a82bf20fe0eac1cb454793ce25e42a385668c831c740a782c104061f341b28099115604148b0861308ce190479284cf057e49c428c8a048c832b548a086408acf3bec2b38fac8c372ab450b8a150c3625f238ec2030e3a13cc52d471da0663e5481984e9019a163404c88ab0c26055410180c5014a028c40a91c9020a02644dd82210446002c38e8ca3017526ee10180c5014633d456a89bb276e02ea4ddc2b3137533d610180c5014647247f58dd8872f0e5c9c24bd98e9a4e121cbc3970585288e0738a22976300cc0094ae99b9a3b245148ef494d73b1c6e18a291dd528de6d28eb714523aba517c51d080128b6515863515d1288e640933d1c491ec62d09148872714746f6405f80be0e4c67a8e9887e3288c5158a1d145a0fc451744f199c6137a085c0ab1e350416082903700fe13c48018105206e01ec085807506de374a278c105206e01d403d810b1ba60414790809909e20dbc309814f206e0414277807f04061394251813d0166068c53582c11f1e2cd40bc8a01215e398c012803e825b0eac0ee4105813204142788613206e04b43d8810501320d94591904d0b1e42541d68e4086d31dd496f9110825b1ec40969037040628dc7f587b0820b1ec40968203206e1f3404c836920aa041411e828117622f623d8c7b120d1390635f8a6193b627743188a608e5b3fe43964a83a3d2202a3d8c7b1149528de086820e807f3f5401f47b1840640dc51b82d701320dbc3d88fb7033637647be85f68f632c8c81b806505ae0b5404c80c108920eb41b784ef11523df4233815b21322a0c56a84cf125a14743d84a37946e080c81b81e109de028c04c836f1efa42546ec8ad50c8128de81b8a3700aa22a251bc20309ca22a40a784f1146e0b1c10985a70b561ba446e4a3786de40dc84a809909e2184c720800720fe2b5451b4e41811640da4f7c27d228239024f6c5a70b561ba459d4641938e25e44f789ed0c8226ea533c51314cd36de6db90168f33) (ReplayFast.packedGroup 6 0x8a42d18077102a4724104815f2502031c33380ba811709f403b8815239201f410483630a62057a03ecfe700ea031c03e83b7022901f603e809900ee3bc203ec07700ea01f406391c9102a082c0af809f01423f2480880e30cce027c06491c915f901f603b91c9102a082c0af80a11e86032404c827d05b61a741d5807b83ba0d2461340779fce01d412980c7036a04549a08d77022226bc07180df01ba0b5c10483ad16462cd4565807704ee06d40638d7705ae0a9c9a080df01c644ec0888099016605e4814866714de0804082407784122cd47dc8363018e09f41858d811fee199c53740759fce022c03a8209232e031452d809916124a0457a407580ee022c13b827904a60d5404c8209232e0d8c58480751fda0ec44fc8d6700f601f40cd8a5d166a039203ec099161227e455d83a31962019406380b309fe13f4251811d1b761364541861a80f7026490c8b091fda2aec10480650746031c9a28fb513a201ec4ef8b8d00e2260451589410996287203dc58d208e260c03e40758132465c5849219041201d403d819b14ba3e847dc8b350eca03960bc8873141d01ee04c80c108ce3ca44f780650746031c27e803502420ef44c3856904022f3c30d40758132465c58483a3268a01d47d08e1d1fc21d940dd89d1077a2aec5de8987144101d69a28099232e2c247da921904a608240609345082632c405980e500f601d48c9820f08aa128c5078071068503962c683bd15761d8403ecf87093e3d3c551407785aa01fc03b807d011609dc13c8253018e0264386921906c62c8c1d6832d03a213fc27e8f2b01ca066c7d087452349039604c80e508cd074604c9219065a2c8c6b3807f00fa4d144e88339033629747d091a1234a03bc25982af03a10ce69a28d6706710d0e3e088d08673030404c89d11646082403f8065018e0ce427d8c391e9e25445608abf132e2a54318878523110ce62c68099161201dc1ff857d098d0abe249856a83a31a6c63881d0820b36fc4278c3481cb0304082408b81ca03341578fed055e01fc0fe80e5011609f4065833906c60a1c1588a0e86730abc0dd80e51c62022c03f89a706850abe7f39197055d0c2e0cd82091f721dfa157c36301ca29740cd808b04fa0e2419c820907623ee43bf87131b02179c3a887250616066c52e8b3504fa08ac063809902f20aba1c4cb2306710c2e0cd820b1c3a3f84534830a86733f9c19c80e5011609f41a082091f720e2219cc3630116123c0728525232e09f41158a5d03360d540638099016608247f88fb9166a1cb44d391af02f20ce451b45258116123c0729197033609f41048ff11f722d5c4d38524891f0d8c1d180e50116123c1de82091f7209f40cd8d810e62032c05280991441123e072808b232e09f452e819b21b6031c10483ad1f723e843bf8b57184e46947fb80ef091e124c27d4343813202cc5198a6b082a2ba20bbce771b1a28a4731405f8686017c0af40e584120f34072808b04fa08244d38ea505d617a497580ab241a4ebc16040e586c60824045827d01ca05dc0628531850e09061598a0e82ef3f9c06080e501161124129824102ee022c5a183630412465413e822b04a6031c059900b00e217c42518efb085613e40dd8c3922c2196a157d00b0a6a2f3a120c0e506c608248ca808b04fa094c11d8177041208ac12082af21321902120cb430b96030422480c70166402c03885f109463bec21584f9037630e42698565194a406a0bbcb430166283c038813b0be103961b18209011609f407291c91f22031416f8b570d3a309a072c209079a03041b18209232a022c13e822b075a03942e586a502ee112437b417788c22d0c10480c100fe2c8c8ca827d04a602cc2c68177003a003c5ab82411db21d0429880b50ac11d067a784c715451a9616a823905d642c485d90d30ef61a9237bc0c70b0517c62668ad28afb128c25984cd1af9158609d92448a63146c2698c7f0a3505de8698251184e039c7fb862502ed149603e8077018e13f479590d304a2179c2b0445580ea01ec74a81bb1e56026451188ca85d71ddc83990b0841f01d40908f2b157104ee2c68efa8117022c7f341059e5600d437b40d19fe213fa045c105002e031c04580d10276131c104919523423774065413b81a2022c0638209232a468427f40d18116034408290070b4a0b5c00b80c701320304061813b098e039c1b18f29041e06042328a331e1d083e8b082eb041d04ee082808b200e169416b80170186030490282c109b6232a045c0d1020a401c2d282d7002e06ec1de820906c63afc06380c11e52458455d820f011604ec02b89870ad613842b440d1820a0b5c00b8455208e229c29284c70a62030406180e71fda0ec44c18dbb09aa0342292c10505ae005c292853194ba08247f6820e8a4b041406180c108aa401c2d285a305ae005c04c852508c248147da82c1213e136c2c58fed145601c42988a2d1d0d149606180c7232a13fa26dc4d51901115608282d7002e06ec3a884550ab6022c0298fa1020a005c16b808b04e6468c90280c705820d8c57c84db03ba18ec5078993013214940f78aab14aa17c45544525818e02644b4884912cd115622a8a5d020a0b5c00b81bb0412083a22ac751020a005c16b81bb2146401c2d280c3041e481455d858d0aca4e9c26a85248437035410d42038e7e)))) (q (q (ReplayFast.packedGroup 6 0x3e0c8348389075a42747d482050c22171c16d814f02d50e2684e88ab1f5202648678a0f1d8a104c7c18f5b0712244c2278aa0882741a484e88ab1f52433c507876d21f242147628071269a081409e80990cf61bd446f87311df61de41de832d053e060477b84128ef3026437a8f2301111bd633d8fa920d2433c84e88ab21f2283c762934d040a0acc163829f071e077437a812f1e6e0b1405780a7057d1db69598a0f1f5241a495990cf07623fb4455909d040a0264762876d219e0ec47f680990cf61c4c14fc29f054604ac512476d8d023e0c889871381120aca29dc4211d1d143628681dc8a33026449240619d8a43e42f682bf06aa11247a685df107e1c4c7de84cf1e4a289492485191492018436586e902aa13942c58aad132e14ec55e423f9e1216b411f832e8ebb22ac27e449f84f21d721d2d1ff0a1616ac920849f1756039a112c2251a9e105c6af42259abe16ec1128421081610746448d4b1ab6125402c858d24de17546a180250eda3574456921f0c2602cc0638253074a49123b6cd5f044a167469745d5885a0aba2cec6650b623a843b6443b8b8e1efa1edcfa5087508966af822508423222112c2251a96102c6af4225844a1a1424a867e846b10b415f4225846a34342e380170212089402c8099176e021211acd2f1abe105c6a780710b3a098410a840b1a96125402c87d91e661e4404c841d1ab649bc11a8d5d03ba1de468b802307b6350c1859125005a15e62bc8cc487b7175c1ed92cf0ba91de669780710b3a357c13082150816352c02c84171a9e10746ad926f092a438411a8d5d03ba128c3f087a7013200bc1858d43246604f42c692a4846b34bc038865d0ef208d49288d428edb16d4136929b1e76493a32dc269004a355c10a8f890eda1de40fa87d90f1248f489145d5884a3d1c68e42359a2e26f412f85d500464c843ec8f33046a1f6c3ca87e10f4e16dc98b804115e6196c3c48796937b01c4697497792ee4a9c2238775209500be662802b005e15e247cd0f11f9213fa1b6c4c302aa0db408a44db8d2e136a1a7c1e5069e18ca3ead0b300d5122624487311879122647c8c00840741f483f87d504a105b6244820302d926be20e8f48930f261c4d6c1b503520f324c3c0550111260671c891c8e9713043a5496b9c8e3a2c71380031d1925a622382be80ab015416b83c880ab055416b8f211e79014e863805300aa27fc0884967836e130492f91ee92c706dc00a8f3092bb13040894941a43a0a92166c07117e232f41668e86920f05a489848e1959e232e04c891c919327842e28697209d104e2098cb680b7016c178807d081d22be0559156875f05c41d781c08cdf0ebc337484f9922098465a48499dca2d3c6df417582ea409a2a4d36512e90e9e38c81ef02c215248c841498c4e4bac1d38729028e0522105c7750896082a2d7c26b0b5d00de00080371ec11f562ff828282a71afc2ef8882829b031c0a9814d1ea51f2625893a28f83031c08a807f05b91efe13a93d48f270994732426784d2099c0a287928f631714923461b8c36184a10bc5c104ca085a3c9cf8500890b3e949924f2536479c16792328eff1c341e447798b6e09a43bc8f768ecb16dc13480251aad1d8613a875d9ef642ca3a8c27920291d162e38279212d1d0617189c68e63241c0da8151029625aa38ec26d19d1118e467916b08c51c4e5ab90be8def171438384bf0d2647da368ce8b1b6e39a2364c7ab222d1a9646a89710f351a7634c86c922f51806300860715c11a4e3a687ab199d19d683787568cb7008c12a8d56821309e408446418b8a1ec4308461ba0a201aa2f8ccaf0816107473645e78b7a3d2a2e5c00b001e42249dc457d8eb61d643d885c91f7515be6a28d488ac33bec65b41258f1204922acc4db02bd15167418fe4806b00d423545318506273a06ec0dd0581149e38587668a4b031c03a897e89973efc1de44938b4a16846b8928e891f17140ee8f670a4d119e063939c88ab43e48424413975a04047e0435388be3d6a046c71d01190c163869050857f3c9c233419b86e215ba087c2eb1591034625b91d480eb01d406380152392082440a8b35022a009c00a8009096e2bf203acfed021e03448cb86c300e9034604c8019002a0c14068819b0c262b520cdd1c9041203147c88a190b4e4a0436886ba81a30c1400a80192666034410480c50016001c79081b903360afc0ac80ba833702647f68b69018e0ddc8e48209102a2cd47c8835507460ebc0cd8d5105660d4c4e089c30d961512182c01500324ccc10483671e462b240cd82b3278226e2068c015021e026400c9333229a023c06684491f223fb410480d106ce3c8c0cd82b3143e280c52089bd147e1e14318867481a3031c06880191f22082406380990cce0ebc1db819b0566280c4de8a3f060a35e2119cf5d098608ca173c2e715810eae2ee8cc8871338ec3ea4343883a3b3a19cc09925e10c2e2ee9166821309d403541038212040c00990f518b90abe2c68f2725610a863838692841f24e42a5896c84170d2412541d19e4a133c3f284de8337205406280a30e2504b65da8cae820b0d2409640e5a28219642ac408ba32e01d203bc04120564a4a03ac07700ea472440a820902be027c59a8a5b01322c249de4075841201dc03a8a5a80fb189c15040759fe201d4045807d0032) (ReplayFast.packedGroup 6 0x19fc23343dd855e10cc2ea858d097e134426c84d707ba0af420c89430e0e38cc37e8f9f08e1106625f858d0baa1344157843309ae0f7415e843518cd0f765ec92a887671dec2c682af08662812182d04f0c9e0d34588422d89a249320dec1450379086e8e3800b25c9015602a80c700fe4b1a05ec4bf0a4d02e61718a5480c31d4400582790236171c05c866b00c21cdc97283dd0766251c2e8406184f21d4400380610172002c7d982790b8e27dc38687451d5a08b43e5406184f227dc3a8821b000e002c05c8fb327661f5c20c841f060a02f473c80611af102f605b825701790c1670980611c1902f64ba89fb11d502e638682790b8e4144182870d043609e44fb8511016602f466080b91cf2184c39c8fed013a1de205ec0b7017a32ac309873904ae3fb44bc45118e1a09e43098aa70132197c72543058e1a1d1413c89f70b8e144475687cb060a08b2288c27913ee086c28887bf0e1a171c82887408f7f331c5908cf88e831d1448a827913ee046c288821b27660b7478780b70e82018c67247418b7e12c4590924504ae37da10dc21b0a234ecc3a0421b84f2046c3a8800b13ee171c3a2870d0a221efc75687cb1ffa0ecc82889f704361f5e6608cab04ae273a10dc18d1d9238fc7098e871d26012412b80b704351f2e67c8ecd1c863a3c05b802520a2386412b8b2505c91efe13c89f70f961c342e3861321f23b1482786810dee0182288c70d04f2171c82886a704f2046c4fb822d05a21f2c030870d04f2184c83787be80c31c343a2827913ee184c2c685110fae018427e47d789ca2d941bb45118e1a018427f40bd816e02f4676422d84f227dc08d82dd0d4e1c343a2875100164ecc30990f91d8a1efc116809d075a0ee41bb873323c24bd427d851115e91efe386868f0f051ce633d88b487674b941d983dc8e6f19ac34c83dd0e9a07748278eba8cbf3fb44724647804a2e1204dc4d1013501362dc868b0f161f2448487390e6e20cc02688348c3310b47da45cf89621e2a1c1c01705a63f6a172c0250bae095c96741d589660e9204dc4b31ba200448dc404d96420dd40f7880d22b605848a5868b01aa12c404d83830c3a1f5c02687bf0b9e416a026c01f009a1e3a04dc6d30782048c06a88291056209c40d88b103aa222c63089850136173c32f861905ca191a3fec161237a43049a488c51356007c0ea47e58cca3a223ccc4b10f311f2e3e5818f031633c23e5ccd9031a3af23dfc6a9116e26123ccc5bf01aa1a2c93e4797913e329a3c5c79927451de63e588e480ef009403b47418e1a171c13c861320a2345404c82791a5a095c47680b7190e1de468d88d30e811e0e13c87fc8ef309e47e641cb839621dc3e383ee88a3114493647738bbe40723b8cf9509fd1db612d8d0e89b716340dd84da8eb33eec3ac45478b7a216c42987e3114a151c10c472d9786478c7ef87e08aff021445980888a8f18dc549403f881600fc6668ce0807f105c768841d1dae00fc2c682af272211c226dc7531a6d00fe20b8ed1083a3b5c06e8d470186030401f84a3096212a476f8ed50d2e136c56f403f882e3b4420e8ed701ba00fa06fc4bf1a6e1d342bf403f9cde01c401f93dd1b7100fe6a385bb07a220e444a883d0f523b5c01f81451d3a2a8c25f84b31dbe022c76a8e2d212a3aca01fc0b30a8e00fc0228e07004a094c76181e91639037600a81b70e5a257406f80dd24bd1cb60db801502991c5e16b88de8df73edc84146f58e3e241a1a1c417068519ae3bd8c5886d70dac141429985320222334c5c50df518ee620883e8a770edc5f244598ef6368a222c9a7050510fe3f28e2483fb3c3414141978e0e19aa090c1fd024102a622f864d087e111485080a90d3637b425984d3246d058e2a1878d02c61c5c3b98669032d0e263928f1e86af2ff41cd8877050a1f1c9b782da8607116422b8913024f0264555409d813a19fc326906911564d3458888a115aa42543428099237635e41028127215a3ea404e867f0c9a1a1415f84ef24d622ac9a68b1111424274181871c824f4d34455809d0cfe2c44450906915aa4254232911f0c9a049c342909d057e0c0e27792111c1105ae79183ad0111049e29d8cc2813b0e245db934d213a1db483483ad02d6018404e84e911560b543c5883f13ee026439684e50ada14e41ab409da69a41a44558fa9213a1db41c483ad176e05ac03082d50f16019455685ed07460d5404c812706a60272093caad01321bd43bc876f0ee218ec3408449024e2a5c48c899921f62b12093caad0f06276448e8a8b133a297c09381f1060602543d7816115351e0e43781f303f2238a3bccaad150e1e0c2ba87788f17193c07d90088f072a5c4cc8ac5077e1c640b088448ef32ab43c18779155a1e0c54391c524f51de64e68a7f1702294a37ac09913422b444ee8a8f12422b1c0f8878b10de2e042248f8314c505ae455845480c301840b5838920d20eb43b6909d155a22ac9a68099014e117c04ec9cf155e2a045508a9114aa104c04e406182d622ac9a68099057e018426791410d76104e4e78a550606244a030c16b057e19ec1c4909d115610b403085c7044e3f643088c790d1e1444209406182d641a41c483ad269a19ec5db88ab213a3ea410282db00c23d7a227ce1b1551104e2e382270c22002c2ed8517140905ae45586810c96)) (q (ReplayFast.packedGroup 6 0x134404f426b8fc621c20dfc26504de2e6a0d9c4ad09622dc2020cc7d037e2e842108b4d002e16ec2058c4b083a010463981b3214506fe5f38c5b0816312c2de8189186610742ea8c72831301c42bb857504c2009410a818907b101061698c5b17ce10746398bcb002e16ec02c84950366021405990b101860104619842d0c32299c2d382c1000a3cac1f540418aee15d401285b107b231ec423879f0f520b940208bbf04d6127c60541b398b606dc11281d518d212a4893817190ae20e41e8416f9f2241c20a7c555066104a65db81b30676117c06381fb09de13a40a781710b1a1124094880309e63fb43618f4f02de3fac1d78a13037e4d7417341bf9f4e169c14d416f900606cc0fd84e9029e13cc2c681bf01764d340b7429b9f4e0a6c234433b8366031c04e846a82e31c547a8843708d6193c0b8414f8366163440184e909de07ec06381730cf20cec1f88401029e22a43e684331c4a0edc2e544338a4210c4537440183f60f3a1f8c777092a114a173ca59152a0b9c55f41b3980a06cc038880309d213bc7f68bb70a663c8c7f583f0836713cc2778fed036649a45c68fa712f506ce27484ef0366126c24c80110b5610045c641b3813a200c27984ef1fda3824747842b227d05c63a491fd093504a60fd84e902e204a47f68553000a3c8c0d94171825213a42a9880309e605c47f5816e82e304a40d28af4825313a40fd91a10252078421a8496825313a48d0809f09de3fb40fd817102be140c00288a9025210cc7128521199505c68d084e91fda05c40b981b3013e02ec0638737976e4982396c40f1d891cae82086808e3b1e148c3470996ae1a0a37dc0990116184a372d29b004a3e62358c2530c26000a2f5d1110bd61d62335c245233d198e43192a08cb7289477046258e4a1a3a2e8cf030b5f405400387d48acf1c340354527a1f247da052ccff1a4634ac052865a8a3300ec4a844dd8b1a3a1a262c26b0ed9121e0a28d2c88ab3b8c6e08d4d1ed23bb2222c0711b260b2c7454427965e0b220f5c77503d505e628c8178880f1c2422a43bb813a3df2198cf1b057d0c9e72584dc84bf426415f42278c9e3ec42f09368840f193c53641e98d7e0b442d741918592064470740d3892a10b404f8625275e140a04fc42d12c9015604e83768007015413682570006108470a40038006128c02a8ad504a6403c1368257002e42548e3871d013e12c4689400380aa2b54129900f04da095c00b90951bfa385411391c703d2168c2d2871d1bb6000c6fa84171c1600fc20e8fb51f4e097c708405595aa094c103805501a632fc84a81e9002e409474583bb238e168c2d2896b007e107420b8fb51f4e3a144d1825f8862443c74c8bab0661034e02a84211d15015612f8df100aa108469f405595aa094c0698567210e455412f8207212a07a402a8ddf0775034e1298ad5040e405c41b889304be109c1938407194242540f490031be20eec6eb82a70e7a187435885f501a5101e12f8406884f094c56a825f0b92409469f8407884237c21e3c6971919081e2518427040e2b542228567096212a419383c7080d111656a8427040e094c00c9087064e129c1a18406884f09bc12d8dee880f37ac73f43c78d2e165a1a1c15501a10c9e80f8df285e312cc89a429d84e6124c1134231864e08f411841e781c2131208bc3431da61024773409f802a261c063809f022e04540d481e6838b2fac0e2917a852f171c3a285dd04ea10ec47a85870ed24144792897109ae41f40a488ac852b09d48244231852e0a5437241059a1633fc3328d0881431c244f0407d80fa292a04fc1db078e01f61b6808b090d01de73b85d31cc5016e15380a3013e026403b82f11d3601f40508527020a09ec02d8b08820b026405182a700ee0bc474d809f00fa028429381e5050e09dc0828b071611041604c80a3054e01dc1788e9b013e01f4050852704ee0a740ed937881430a9c03b80a3276e01c406080a10cd63632050c071014202962de85b71d15028615380771d36169c03880a30182076c05080a5020a00940118e691be2111437d410584620282052c2a700e203040598105014a267c6f441058166198c44480a3054e4edc03880a5080e379a052ce9b0b4e028c04f807d014a076c04c86fb050e041414140a1813e028c05082a700ee174474d85a700fa0a7403880a501323a2c1658e5d070e109c01280231cce37bc1f58287020a3db22e8c253256e2b52213c0b3126908c60598269126901de03880a5014603040ed80b310e601dc213881d0ba21bec4b885a71016009439582690462010433187a10f22494c7da8e708e5701dc2e880c103b61bec2d3887300e2029404f8d95080e0ffc6c545d1818221cc213881d00e2197c2e884171b29174605985b7133d109e03b80c110e601c405280a3013e076c0f0809901663ac432f8023146a202c2e8866b04aa01043d08791084e388415a8e708cd736542038d8a8cbf01c49e145d18c4a0ffc48d8527915a2c4a03bc0c110e60ac403882a7014a027c0598253125201dc5c68417082a0ff46ca8d2d179e170c2858e8109521e4c922872b004609dc6f84077903a094c03880a3018e02cc222880b1fa242bc01284c9248a01dc251928886730ce423845118b821cb2233c6d30de5106634b8c0887bb163425f82af08660f7427a84f70e0e) (q (ReplayFast.packedGroup 6 0xf4c02e8005002e17240f38c3b00b21254632841d18be163493786fd04d60b4c5e2911b108e1e443cf888d05ca2ac45d98c6308f2186c084829484d701742bb85730aea15c48518a45147209ac52141e781be00fc1f541d5962a32a201fc1d5007e001425a869700ba1b143858707180e446c42387a903ce48cc912813d16ea00548ea41e780ba094c81281be83ab00fc00284b50d2e17b42da85d307ae1e4444686c503aa1bac38585fb037e4c5c5c141d580ba001436290250dd6094c2fd403f800a12d405481d5000a171402e8c77007e10741d28c6c83ab00142e483d7108e1f8c8a783d7108e1f8c00285c901520174205841d03aa30fc5c584db18260b2c98541d587ae211c3f180050b9212d4054805d074a466a054c0df00ba313c05485a318ae102c61b841d23fe314a054c00501be313c25a83d300ba15cc2b881d518aa1c1c8fd8c57081630dc20e805918a61d34285886915ee02a41fe41d5a2361e44446800501be313c25a86970ba648fc002826904de2e3c1e38bfe82a330ac5aa40df81be129425484a308e607541e9815103ce446c3c885d3111a2ddc81a8b5a84d719440d88977035a016479541e780ba00142bb85730aea00540e280dd17e63c4c070930f04d645ac8d38d871601071602e800517de079c629415180ba054400a81c501ba06dc5f58bee838b00146368bf30b8a4f5a0a8c0050ae615c45b58b7516e20a842e287070b1a0abc3a683b324122bdc3288c0c81bf0cec2b98575038a11f42cc83d080bb054402e858d05e1034e168909880bb0cc4069857100da232c0a8847102a20afc06382f100ba054400282e7085e037a198c05d0ae226a202ec2f10872155c02e80d30ae210342108c4716ee142c21e8ae680bb0174173c0d3081a1084623405d80ba0bc20d9c5770ae615d42b88b0d08be2c0202ec00502a206cc2168bbb00ba034c2108c2f18ca2fd40eac195038b2154420911a8367054415f858d02a101760a880051e260b9c02e82af000a2eec2b985750ae210c4216916b15de2bc428985910aa62de408a405d82a20014789930f05ce15cc2ba81c5001201748d381d503662bba02ec00505ce0172178c0d308420eba173c4c300090716987869917d607148bd83b50cde1b0a0eac0050aee15cc2ba857108062c1458084e7224101760ea800900ba09ae34e8bea83ab1a640708f1320621b9c0ea842f0a2d075659d83fe836710b48b5415187ca034a0a5c5c506c22e52069c0d316362ce40028b49083a2d041ee8b332236211c3d4814b027a05549198b2d04a609948438b1e82972ce45a4841d168216340698b1b000a052c5a287070ebd052e0028b39169210745a083dd1666446c42188570b1a16ec0698b1b0986052c59e815109f245ac7898b29032b1a4406d848482a300142ba86eb0e164e4c59640d383aa034c25f800481a7075406984a9167a052e00286971692102c59b91390a1648dc00884d31bd903ae1ee800481a72ce42b8858d15cd0106042814b02a21f32002c26b0946034c0ca80eb0662010425684a7036631bc5a08c5f130e2e5c17387d90f22446c205800485cf085c7c08c03182e05548ac426b81a6065417382f1130e10cc21b841d0922005402085730ae24c4c9d482a7030206d460d873f0a9a09ac9854437832a0b9c06982f1130e10cc00a8c6f081630fc98983f1854e36ca178c19500820bc422083f110a610dc89580eb08a61074632829b09231024623445381d631bc62f840b053630fa220c0410b7e29d221bcc29086b10746174433972e10745ce42f196e210745bb40d385e206540638331008210cc06984ad094e06cc5a08c5f002a0342069c0eb00820b9c20580c30182107461f80d31852446c7ba93a288672ddc075833116922f8c038804118de12b400a80c10186031c2b98575086631943dd84b7033a25cc2ac8a3d092228ea219d09300810bc60ca80eb05e20102200c70d0df50bc617380c301820fc4178840b083a30fc0698c2885e303ac6378c2f0812034c6234005987e001461442e7866207565a4841d168106560ca80eb01ba0654075858d008215d42b8909303aa0bc42ea8af105ce13441f5c40b18c90756020909301d60fac1f881d516dd0fae02083eb07e30cec3e443eb96ee102c5b342f181d616340208b63184a30bc25882f10816307a0cac331032a2c6c1988b49008212c42058b3701d61634178909316790bc62b985710966142c585419586622d240758041032a2cf4253912b10aa102c4208b3722361754599419586622d240ca840b166d0656075850b228a065434d40eb8662010459c83eb01d6129c62784b112c62daa075c3eb0082315c1988b3907e22e3c0758c4f086610042058c3723fe16ac92f82f08867102c61b850b1f8e026c22043f187d60cc459c8c570082005c2198c4f07e22dac0db814d20d510ce2008017081630dc02c850b010a4c147e34401830206dc0dd8b6b0fce1cf45238bef096649e42058c3687e3005c89588530816229461b8e2d00b21f9c16b8f7887d7315c20e8c5286630cc41f2c42118ad0cc6210833081d7151c895400589a210b41f28b0301d6164c0024331808210348498c4718ca0cc41d7c41f18dd0cee419879122350cc62b985710b1a142c57b42e78aea15c4849918f15e10b062df93a31f4620d42cd888e8537) (ReplayFast.packedGroup 6 0x9fe135897a833f0b8c30484f50c0a17fc3268f5b04fe077460684d7033e19447f6856285c718142ff87291ece158a169c43f1c4a240c5d184d30a350a8609e88da8533326405b8d90852b027449f895705be0b6c5db83ad050a38d2148c0990cba0b7c16d8bb7075a0a14471891112420e6c470427f89ea134c34d89e30a1909ae395885e84cf1814304908d04b21caa101c67b098604463048988820722ac08141078a8e4762081c2750c121814846809904ce283c0818f9509fe13f408383c9079e4ad421181db22763db410141038c1218148468267141e09d42ff87710982130c4828f9505b60b7c08182db050a0b7c1d681110d2a1a04224844e84cf0a9c04c848900e21824302908d0ee206ae2608d78833f0afc32885648207067c0d5826716ae2894148810316fe0942133c19f03562d5c47c42599f2a0afa11cc5ff0b8a35e405d90410f5640fa116c6090d85079e7398d2501ba12a477e41d5829a25ea0e9c7071a422c2490c86f68197016c06541cf84c2095c67d40e980be03a20e4c7531af106360c68d24809b112c1264001800201320e2c0010ff906fe00088fc8367000435441958002416a0c9c0012389063e00087ae831300040c9415180021e72090c0010f9d0406000888481d734b42578e8681bf37342578d0a81bb01c486140ad9c9e349403b8e6323ca29f491240ab815639e420a8e868157105c1ea40a997ee2e9204fc2f31e81021e22e867280ff193c1a68e9100d501763c688b906fd00fe25a924c806b4dc404440138b8a24ca002c4d7013d0006009800101d600d2000c001002600142e285dd0e0e182c553872b17a900d60008013000a17142ee87070c16026402e81010cf61eac2d6803517da1ca41858ba9000e0a6201ac001002600142e285dd0e0e182c553867b0ae615c40d984d723d6123a009c0050002171401f8c230e0e30bc0098b87083a30a425f858d0542190490489430212037c0978b0909e1004e01f805d0002308c00287070b8a004c61484bf01ba1634150864116c6250c06f8253027a3d8c6124013807e10d2000c035007e01fc5c38c2d18460174009808716c6005406e8c2906860002043c035007e01fc5c38c2d02a230940438c29095e2d3a043c03f00fe001425a8c2301560172009c03f00fe30b4611805d000a004c61484bf01ba02b2009c03f00fe2fec6168035170e004c5b184af1631004e01f807f000a02a425a8c2300ba48ac0438409183e016400940a9807e01fc6168035170e000661284a5000101fe01a807f02422e3c62a8bff015206240e98c4e8313001420c80c316d6033c2578fe28153048462a8035171e16dc03f8bff039e366402e80050312313c20c80c316d6033c0a282671ec202cc054418982a22dac0e2938324160652090c12100fe00d4002857701d606240c78c6d180e318c0df8793094a2dd42618409188610b4928827f13e9063e0c480eb024201fc01a857704d207240c78c3f081631ba0c7c18f03a712945a741c9885a494413f89e4831f102461d418981d6048401a805d000a15dc2b9857517362e4c5cb8151094a2d4400a84c315b62b8c57283e1085a23da090c07f006a15d40c48b9b170613448fa826f0241062601a807f031247d460a41898aea13448fa812184fe27a2061c4b5045901fe01a807f171e315413480c316d6054462784cd095e314c04d818e818701fc62a8035171e017400281550832000423b8c4f094a314a03fc0eb018600141b680eb0e160404090815116e2129403f4121806a2dbc5c98c5f095e37fc5eb410180ba00142bb8575096a13441168add09ea13ec005801108c204a40424035807e00140c48101006a12fc0908c2316d60544627869709a248dc0c7cc370816315a090c005097e00fc02e80eb015b2d8c0a88c2501570e9460f840b185d00d60808189015a017400292fb007e15d4055803517b62dc4614826d02a2317c26891f5050227a2055cbff0fce314c0558b6a820302b402e800525f6130c4c392d3210e4e6c3e040ab8b6a040201ac1890b6a02b402e800525f600fc01a80ab16c6303c5fd8101828a12bc0c78100815702b400285c900ba072432280ab1f9626d41c18281014608e409041c9815a00142e4805d03920a0481241c9800a172402e92fb002e15cc2b891f50bd2161c019925104a23e747b68af70d32139c3ac86c0831300fc6168c5501d6030e636841d18ed02b6061805d000a2d2c00b8479078e02b45dc8151176502b601f8005015a30b45ef8bc718ee318c17184a90c8a296425f841d18d902b60a88bd7015a2f120a8c4a92252405a056c5b504b202b4332843c818701740028b4b002e11e4061803516ea2d545ad8b5916ee16d433280ac818700141b68b6a81834ec4021408781c600540638b31033a06a417491a5026e057a03fc0050ae615d480b88331e66214c23f8195019e2d7c788833506820542018c031001e00540ce81a9151900d602e8015000a261c96980c70186030403f897e800316d41e888350f2a20f43f1883310a61dbc2b981c903a61d8c2ba82691bfe3ddc5eb847f08fa00042cd9245061a17e2009c0e3002a021c009806b0069021e00a80e3218e106c04340df800a12d434b858d055e1d340ea84f48153060492f403f807e037c0548b9317ae170c0c440a981be00fc5eb80710152))))) (q (q (q (ReplayFast.packedGroup 6 0x34943c98e7281df0b4417a4035813234842008a4a806302640778035006103be018800501dd02c61b582d8806300c483a80990cfe02c40358c9b000e003471e40b1806241d49a98099016233147308003008219fc326815d055a0abc27684f30ade152449d40b1976e02c2018c70d00620962058c09924c202c4385870d08ca044427684890cfe192c327824d0276000c4f341118162026438682ac81630264930806b200219fc04c90890bfa180c33d88ad0e0201ac39781110942040c1a7907c806300c433d81350c064d4c45687010e5202c478d844703c2076c758806a82231dd40f582c28207092c31d852281df0dc455a864280a700ac12380b1088d00c604c80ef0062014c0d4819d16c21ddc081806b0b0e3ffc26c8e1682071c3433f405381de026402940318db2040c0188cc481df03bc04c84ed09c60ce42c385670cfd03be04c8111001e497c78c91bf001e040c0ee800b21ea4d4c7f6867f25d6180c38691dd0e5201ac077814718a104460888f190206077409b80050bfa180c814870d23b64bac03581d10292314209bc1111e3219fa088c0990e6e3312084cb3b0c31040e3ba86db08e9037e002828081730f9c24681370af102c60ee87291bd9010600a80411e79001600281710556001405881710c12037c05c8d7881bf02c40028171021218242ff825310fe08e416d8739094602647f680df21c2420464e40df883a10841798c98817341040884005800a02c410180b90222094c0cf40b98c1219ec326826a800b02e40848171000a107420b8dbe800b02e408480df04ee02c40b885ff04a6197433d8013083a35f459d8629000a35ec1788dac8173037c13b80b102e2042430485ff1b2a35bc8208d7d00b24c740098629017235fa06fc22d0206042414d8d0b1b3e05140b880df1b9a18241018235208201ac05886050bfe094c04c84151afa370c92882e91b5e372491980d703090a6e11686090206080c11a9041016205c408486050bfe02642dd841d1a0e366c0a282e91ada371a116c22d083a08b43048103040608d482080b102e218142ff809905360a841748d528543094c25290e0853708b41018253095e4382116c1030406094c9c087e10f4e01ac0b8822d1ab23aa43c981451dde47d49198ec8845b080c12993810fba224c2e18609046a410405885ff0536067c116429b8cba0a8211ac103016205c408486050c1217fc129865d046a170c9c087dd11260a6c7438d291ca21e4c73e880511920a8639a80130c2e18e214dc10302e2094c20e80eb21c108d61868d90820702c4081836d00d5080e14d8071016205c408485ff0cf6004c11a830d04a604240b880b1040617fc33d8013046a01c4266841d01d508d60388bcf1d0e18a437140b182e204241298099016201c411a82cd179e364474382cb1cb6108c77d84cc846b02c403881710c0a17fc1298235054219ec2668efb05ce1512155c0711af10a86058829b80e205c4055426780e23a3c15a8e2a846b02c40388109061902c60b8810901620b4c133829b083a10546be8daf046a370a14dc3d304ce182408480b105a60c348208cb102e218142ff8253083a107c6be8dd5193a12b415083d105560b8a133c10901620b4c1868cb102e20d4c14d841d1afa37547a384ad1afe0f444198f3305ca099c6b7430d883a365214dc35302e2042430285ff083a35f414d8dae85a702c40b881090c0a17fc16983531afa0c346d6829b85360f8a186c353021205c46c88d7d1e8e35ec129865d04ce0bc66c882f11ad50b4e08480b102e218246c890411b9a373c30285ff04a60b4c6d684211afa32641508d0705561f24171c5ad107a2cec3d48f7f18910b4e08480b102e2373420b8d7d046a36fa058c2530162438214dc4d7205200346b240b1861a05c430286090bfe02642518efb0b16410414d84ff09f60d4c269872b05a61a6c0ee85930022003c07385ad0c4e02c413388d2853718240b882e3061a105c2c584a304a610749c0840b0fc21e9c482813d1c123b6c774923305363b2a186c2e3083a05c4171830d08420a84679430d82e2094c482860920764382171c1710c0a18242ff8253061a0b8c7438d591df241041738eef094e4382171c25305c612b487042e3861a05c430286090bfe094c74782252082438425184a505c63bca186c25302e2226c87042ab855613fc45184f485e7197439a8f550c2e179a178c2e50fd2202457d42e9900a12d47f6925f05a50b9e25b82e381c60b4a150c1090132040c75a84891f2e22cc5db90c6833f128c870417182e2067c25f84a30212094c658922684ff102c6c5417184fe1634084819f097e32c426084a30c12094c17385d5057e10940b882a11a0505c630486050212067c13f82e70b1a0afc21285d5097e32c425984a304a60ba40b88dab054300941e88833107a1e443d483d9054248ca0b8c58d02e20b8a174cdb107a220cc41e87910f5233dc912908d1b4105c6658817085cf09fc2c68109033e12fc65884b30982128c30482e7081636d46de8d050eba13240b88b4685cf04240cf84bf1962128c0b8819f0982042468584b31b9212fc6ea827f0b1a1824171cb4709921d7213fc6090e56067c25f84c102122e347ad8be9013209fc4928f4710e6271213fc54f07f5067e0cf858d0c121cac1a9827e833f18240cf82bf0e56) (ReplayFast.packedGroup 6 0x59a0dece751a4a391434582030b9d06367c98ec1066a30ac6f441259cf604940c5c4bf0155049673d83c71ce61c2c1aa85b50bda165c34384810d0a2afc6b681251559044e26880e30936143c6e88f051c8a39ec2f68e4f04ba37a42828d8713fe1fbc08993390aa613e20c3c6ef0581060e74b9016822339d420f8cba820f3a7c1e38e730e1612fc7fd8fed0952265a07cccbb01e206340c58e7524ea3962069ce730952035c2f680f11cf616fc34480f90222363406985a31cf2041c7318efd099a3e8c0f38647054e207c12a8b3f1cb2011c15183871c89041e73d811106aa17b41e9818304a6041a0c1ce7b1b1a1a24254895f12de18dc40341079b1a12a40468fcf0b0e3914264810681a739ec73985bf01a603e40888d8d0952133412990510119044606b90cf0b8e09e43a290251cc632ec3e48025106620f44d587b91c464aec1688e5881f339cc25480d7037a393a069c6eb0e1a2f2472740459b1a4e0c3f08e771c9e1e9c6c680f10506044415d814510d64f7c7ee8e631bd2134404d85cc803f034c6f48e4506aa03541298145003e0a0c6c680050bbe170c8f184b10f6239ea010d2331cc5007e12980d31bd209d473b81451c8a0d5406a80f121ba0dd425484a31fba39ec7398697003e0cd401080ad099248dc5c640218a0a134490392370885007e72280d521ba128c0788fdd028a0dd473d84a91ce61a5c96b8e5917a6007c07c87b310420d7a00fc145030e060c0c5801f0f4a208c1af401f8086011400f8021031d034e72280d504a60cdc0a2802301a61e84021418589660612101c73b1cf105c60b88aa280a726dc08a80528403177c08741e98bbe19a44c441d19cae102c72f41a983de07c446b419f902217bc2cf418d831a32ea0c8c5a70b4603da0a9c68f01ed046e16f846503210416026800281ef1844002860a81a73ccc406926522a5014e69e810500a634ec07b88350f2a067c0a98d351a3e2ac40d4405381a6347c0e88d010b8e108464281531a6a014c21d82750062186a029c40b1a66108464280d31a3e0744680801700b23444029811b016638f20e8c07127b906a62ea8d30833f34e420e8d3c82a7105c69e414b8bba043a08dc0230b76034c922410f8f6200145534105881634ca07bc5bb07a2034e06982250842102c20e8417190a34cc69c8d3500b249bc24a83dd0b1a34c407b8d3b1a3e19fc2ce40f783a600140a540d38d4e128c5b983170842102c20b8c851a660e9469a40a3813a49fa02ec0f70a7a0172009c0130296177c3938c9e8107020c001870d04a6000c08d88828107094c0698105078a028c2bd810f03be07840a986830552001c177819f01060902051c0a31fda2e7a0cfcac91d2a45820a9c1e103be1ddc32d82f8821f094c0698105078a376484e8709021e41da09ac03b12990416129857b1e4a034c1e786bf03ae076c85f883f001e04d40828387065e41f403441358d7e3e547df8a4b077a33bc1038f0714f63c0a082c83f020a1ddc1c78ef6820b4d8445640d38efe000c1e682091e424274129857b01120b2448040a3849637644e4892c801b11940068253014629e41b3935526ae23fc1d6821a8147003400180a304a6133c0d4844b03a20ee41d68ff70a3a034c0a983c516ae376408781050269034e0699070820b04147d7909d0352054c5db8105001a067a0e8c0a303521954006800304a63c940828ff1079a3f9c0ed93be83530414129800d0006028c1258d411412094c00680a30006092c84c81a90cb2093c3198f25078a0e4c5ab41a987920e8c0f44105801a4e440514053898a095c688400da1d6028c0d481db03fe08340e884710672180c2fe8031001a0d9c38183c517a2103c2268729134a15a410083f704a6111c78d8ceb107e0b7408d8538801b074487581a9041a11c42fe86030672028c1298203020a01ac41f824d0dba00340294105879217f430180a304a6089c0829098840717f430182530406220c792822712e1080e14b806a83a306a410681db21d6028c129870d1eb601a466b87810b8e0eac30741a98e1a0f3a0cfd091040505be345890881df0f3c1e481db01dd028e12980a326a605bc00184650cfe1a1483a824b049a19240188a7926aa00344c585c925fe1544363416f8146094c386816f0b5e1c341e480a31f2a05bc23283ad0c0602649a98253110620fc36e81030cf624942e8416f8e1a0f3c0ed83c90146180c9a98253044e193c83e8105954a0bf41e781db20fa3e0c0188449040e0f247ca807105a20a4401d82948147067c0d4816f08ca2edc84e80a3020a0744101c95904da4672082c0a3000605bc0cf836708ca2edc129909d1fce08245648203175e0afc2768aa302e20414555417182ba05c449c4105a33a098c08242038d060bac12440a38006067c1b38465176e4274129913b022a09240e88209014614920e8c16f149e339c2768f0682df094c0cf81d1000605bc0f5caab061e244a0b7c3671fce42540b741d1833e06a61298cd4833f1194129909d14963e541e783c914f63c1c0ec81db0f020b440cf80690b8e10ec80e890a833f3c1c3c080031ffe242c17c877b2672178c32985c90aa216b427b869709bd06763a681dc830b31ac46a8f9282e303dc4a6415d81ee264a0a4c26f1ced046600c811920f104de2e293ca826b350412441119c9e)) (q (ReplayFast.packedGroup 6 0x1344960850f181216a497591dd005a27fc68c400f804602ac259801f002239ec0198e4f001e2f4c731802104ea37a40a081851c8900867318023015612cc00f80111cf616fc0198e4f01c6003c1298e770dde334c81684c9027a374456b8404803f012c01180ab0966349400780431c9e007c63584d11cc613240a2825300421e84056879104ea3e2c6f4404b804602ac2598d25001e010c727801f18d613447318025028a48546c640439a4a010c6c6800f04a6012c9c187e1107601a43e48e7a80d3003c00281d30155012e6928043057601dc0254043801e008c13c83c71cee39ec2588042806700641a1401181c61a5c08c400f8066008c251808d001e01a473d84b11a4a004400a80a8802300cc01184a3011a003c0348e7b09623494008809109d60342048c0330046128c046800f00d239ec2568e7521f201fe89a8b8c80d31c1c08785270c4a4c42007c023002200cc251808d001e038c0998d2500fe06447ee84b11cf6232437b4011804600cc251808d00d2002c00880e300fe13d4309819109f604a404c9231010a2f74202407f811a1c1c06940698066128c0118c6b011a127434f90f900d222b4386807e801f177426891dd07c6003c24e85a50d3e43e45c888ac811b023403bc077004502360468e770066008c04880d3078e02f41378e4e81a7349401984b11cf502f6019808d0122008c1e385c9015a13248e6803e81233494025ce771b1a16dc7298e63004a008c2398bd3254205dc33187d90fc21f6c0fa80f5027e1e443d387950f1e0b3c048804f0096063a046c08d1ca6273a046c02300320d0c84380331c9e023405cce7b003239dc2518023095a044c73a408da10e39ec73b85b30032008c01984a31cc6334c264882d206100ce02280331a4a023482b80bc811b00cc6928023096e12f43868e7b02aa04547f68e08806700cc022813d0046023406985c7204a12cc0668926811b00cc0a28e4f008a1c340118d8d099a023405c8e7b1b1a13340468db3004639e406e80010d46391205cc5df0d2e04dc30640459cee010c15d403380661ed402280fd01aa39146c68023099a3e4c04683411e05011601180b9096a1a5c1e385c90d8a1c1c02240b98046010c73b85c7017239ec9d188330f22010c73b85c70046398c1ba8e4501ae31ac4b084c909d63e2c8288de881af010c73b80230966034e4fb8110806700cc41c91811b1900ce41c8033274639ea05cd1f50e8a01ac79f40338b92008c1e380450e0e186a011c0230066062c73d403380661a9c01184a30172349406982ba8173130405c8e748183124c82440b9883a39e2019c6a70046128c0218e7701a6349426080aa804739cc0118e7b0d1200cc6c685c10172349406b84ab01821f643f087df10a61edc44a8f6501fe2a4c28081810a6e1cd42b58e74818302e469280331b1a008c73d8bc301a6394a05cc0331b1a02e473b92a1017239dc0118e7b1ce61f8441d931a817300cc6c680231cf639cc25380c11c8a036c05c8de9011a0ae493b87d9066e214c72791d90e1a48e205cce73004639ec01980e102aa25ec7a6870d0bbe19c437d84ff09f602ac5f483530172137a070c4a7017b02f46c640c19ce6008c73d84a7006625ec6c680151d7202f678184cc8153239c65d4033806634944bd807d80fa261a019c02301a6008c73d8e730956010c73b40239ce600cc0608023017a129473a92d301c202a4321908681c3006494f81b903a9008e0608e4f1ce6363478180230e0e17143b38e4527061f644068c11066e08046f440c1806639cc1b680bd89523492019c03304a602f4060808d0402394a060c36d1a4a172481280f9020d02f60198e4f1e06052412d87071bd202f434c91f0817b094c2e49049060a07a2019c0331a4a0db40228707099a363496980a9a1521b0a022ce770086008a019ce7301ae00cc727814501fa1ecc3d1804521ba39da022c14b004100ce2668d8d008639dc13c89d2804725ec0118d99008a36342e18015006643cc0a680590e964182019c1b52041008e01180251bd2398c1418f2512e200cc0228b8d015625ec2608059036e00549d58bf7026207547f08f6d160e13e2022cd99008a349203bcb8d013602aa021c5ed202e20cc3f980771a4a006405e8e4501c2010c7278149216e37a40c38e7b25a6421c2e486991e264c3c153823108b23f0c11e80a906f208fc71180470c2e0a32021c019202e20f43d485ed053a37a4001818300460cd40218f01228e04f4059917b2656261c2608fd6817b01dc69280bd1546030473d868b0f16080c2608e7481830db472740bd80ee34942f681491546061c2618e7a80ef03c403b8e45024a035486e8e4e80ef405c41e87a90f7217b403b8e4f029205140604077817a405c41988530f2217b473d81671cc601dc01291e51e6a063473988c30d12035c212885308f6422c02383f5090639aa0c6c5ed1f261a8c19a8de90006496205ec5c9017a02aa092cd25202e20cc4298791031a39ec0de813d024a1c2c05585d323ca12fc94541bd9a4a391406a85b5208906366928e4501aa405c41c8895107a1ee4419880d17a606f4345816f16420dd48ad87990a52173c00086ed027e07bc0e24167a02e20f43d4883310a63ccc1aa85ed06363b040c68de9000639cc0c180232646035c4618b471e021e3c021809503ea) (q (ReplayFast.packedGroup 6 0x2e783800e800f009c00a800700320b7c9ed8d78800f0064003800b018e016c0138f950097335c238800e80174bf408a8027002a06aa003c01500320b6c0058007139e1afc44186f9217e3e5402583cf21f20814026405f8c46189c207401f92f6007c35d405b800a0a0a02bc1e51ae9011617d834702bd00ce3869074804f00cc2328019002a0b7c16d80271bca01ca013c033002a119400c805705be0f140138075008a002c004846b01ca02bc8a0834700b6057a02bc033004e0d941b38363008a119400c8015001600245db811505be0b6c1d680570cf63b149c480a700be31d4528405f875a015c09583c506920bb40ee87fb00b714ec28e85150175015e33f907514c9011600a803308ca006416f93db10fd00ce00c804511fe00cc4e740459f2a00cc0138465003200540058007079e07641028045009643e4026ca11060101163bd877706a2205c026403380320a0c013827b046e119400a8009006606449c4403388ca005400c82db050609ec2ef80270c0e00cc31185e0806700640138465002a09ec11b805e804f00cc7ca803300ae016c2328bb7022a08cc7f883ad074601149b6807506aa009c1298019002a001c07882db004632c414284c109c202ec90d82e113260ca40d4806908d610c42af815b00ee24c4491854b082101de14c806d0f7a083a034c071042a1f74404831103122a4202dc027236a00ca02bc8ab004d00ce013805b00ae00cc9c740578032015c03a8465002a0b7c9ed847110fd00ce00a805708ca0064013800505b601d413b8069228200ca034c057002a119400c82df05b601a43148073a7b602ea034c465002a006402fc0092711016e013837100af009c00c8015000e09ec14185df04a23e4401380190506001423880150032009c141805704f6177c43f8069000e094423282db05da0b7c0c8805b00be22ba034c01908ca0054702405f8ebe043409781a680b700243ff4057804e0064141800704f6177c12884651f8a00642328015217a0064232801505b6119401380190506001c13d85df04a2005416f80190506181c23282930dae09ec02b8e37000a016c2ef801501e20e8c8ca909d03da04540ee84c10e5202ec1f6805f00d24f3c296852e80d301a454f86f5159901a62088a9d1536058c54c405f934226444cd852d0de9009e2328019002a001c01392fd1f2a017c85482df05b60eb414280691e2e37ea034c06b217e092440b867e804f01d42328019002a0b7c99982db00d201cc1b98115004e13b405d887f1bca41d4238407382aa0dda034c3bb16f9017e78a88fe80b7119400c80152665015e1498c4480974d5c9aa877d071621b2022c20d0cce1652021cf73055900ce2368ad8805b1bfc97f4023800a4e3a010c2090042008c30f820914b6033436f80210046082452d80cd08c23e4401689cf0042008c1048a5b019a118404c8f91038e00b400686b10416056457a40238042008c80192db0115008e01090cf0412026405980cd23923e4452d8461006611945198e8b0b6a008c8679155223e088c426813b0b42000c03988d0806700841048a5b1fe23e4406690cf08ca00cc8aa911f0442088c426813b0712002c2d2800313ce156c7c340338392022a016cb230132008e1b8808b1bc64012010c02d00423fc45544021808a00845568023075a0e8c09380430f0a00cc9ba802d164602644c98a91155207bc025836315021b4c79689ed0e36430445e80650326032431f8aa0809702646fc89cf13da4612022c12700861e14019802126ea00b459180991fce0e8c1d6899315222aa44f683a709da2a8a021c02116462aba019c0c7129900b601080330b022c8c063809906aa00b455689ed155e2aac181868d1a4e273c1b190ed0b0500d6346863111d100ce0108bb71fce0e8c8cb8b230132273c5578aab1326003430a402d8132486437d9085156e3f9a010c021141d008e04c86fb156e028445a4021818e00cc011802d00420dda016c023005a00d402b805b00660a9c063837700862f34526893c808700b4153803500b60824063802300660ddc02f90730132184c03880b3071a195c0af83470272000c5b4892b19be365448a8934804700cc0114035806600b4153820901320b2440a8f910cb6084c162872d1e720aa46fc4033806603340198209019500ce15380330bda09f4016820906c60a1c0628057132a022c1b880c7006a13f47f8907311ba1eac22586e8806b0824153802d06e200cc1b185ed04fa0a1c04580c500ae26540638035128613fc15f84b50a3e435c22384d909ae0e5c59a40359fe213843d58ba680670dc40458fe7006a00cc79c40359fce022c0168209054e016c074805706e20d8c129807120e600cc13e8e8b1b26391c4ca844b11ba1eac44386e9174e1f6426484a310a647642698e7e8067026401a402d81320ac4016808b06c60dc4019881d006b00d455b88b48067094c2f6827d1dba202c01980b3145201c431a8d94806702cc53b402d8132008c3098df91039008e15383670106273a010c36706c602643098df900e2111472e401f9e8e18a40d640118b8a03da007c0230156007c0078e7b17762e32007c01f00ee003c0108e4f1cc600946c68023015646ac09e80108043007c055802302aa004656b897a801f007c01180ab096600cc008800f004202e402240218966) (ReplayFast.packedGroup 6 0x8c013c0d7004e034c06c809681af009c62683631f2a2602069c07101a63fc41d68a0e81a701c44c08fc51461025e0138aa9043e034c0388aa1141e244c5558a91155a2edc540809726da07d431f878913262abc0b087190329009e232802701a622ac6d3894d1f8a07dc06b83c102462a844898aab15222ab404b84510c7e1e34369887910ea206c080815106fa306206bcc4d1501009e0388a0f115625341b883c9232a07b49b880d30b023c1c6d393a1075a2a844898a9113263134557809702c22a040138bfc81a701c450780d701a603668da8aa881a7035c6d39099050a4504115912f203222ac5db8aa9150225345488aad13264db48bb8aaf01a6206206bcda721320a148a0822b225e4064455858119ae160c5db93a11c35034e41387d081a31a5c9bb40a39d4e39443328ea88117027c8c240638992479a02fd0fd03b90126024912d17f100c603488d8800f001c4bf402180620084051858f0063028c7f88707006211c402680d08063034c08785d90e0e06442d486f70bbe052c2e2808b19ae045c43f808924be017c8a08fab002e0b640188063096a1d9a045c08b01a1034e08787071fda392a068c10f0bbe01aa02fcf071f6a045a022c46d00bd00be1dc892f01a20f242e382df0eb60b647f685a31fa6488417688b30bbe00bc1278fe724be01142c8801108e101164dd8045275a05fa068c5c705be26ec34088b30eb64df47f68735054e00bc59192b31fe2260c3ab80ed24e21c442518cd7001e0cac64b82610ef2276c4ec89d712de10a2017cfe7005d03367b783608107034455e8083122e42744a886430199020e48b808301a60eb45098abf0106245c1d180d307620eb406b81cd15d9035e4d8897d22c632ca069c997152a2afc3c683a302c20362041cbb703fe020c06981ff232a274a069d09d0a31034684e820d232a249a041d3711f62020c47840cd8076274a065c6d306b61bca064c70505fd031e4f58e4c818b18049bf40bd80aa3ed46bc40b38b92409202fcf07022d01564d791b2809b001402a805f1fe2013202fc00500aa017c7f880b280bf064402f88b305b23fc41a28011015202f4152867b02fa051a026c0b300be0b7c00280a90166017c04c83cd1e4207640ed8cc514e642cc2d091e105b202f455983e9009a25a205ec0050152026405c8413001d02e67ad817881671c3405487830bb606443a88009000a27dc3b085c700be0b740a982a5072a02741e6885106ed02a6327870d0152171c846916e81533e0c045870d0c9e0b84008805f000a0b64147809d1e4245bc84680a906ee0d240ee8ff50f2e15b444885d50946470c05981d08153017c16f88b3013226b4863408b8152004602f8165000a43e405c82bf03223fb41538011272a0e043ad937d275a128c04582df05b232c4234922105c2042c27280b3017a09fc6ca40bd9b3a0862059ccb1016620dc1e840b38cba202418981350629022e3a8874513ee00240a7937a8023017c0b2800521f202e433d81910b8a0044045862501661d444fb8c79017502ce16f80b305b102e609b8674816706440a9908d0e4e4504910405fa19e017c04e80051959017e15382c90562017c5878f83054e004a02fc2b100be0642054c005080d01ce0548fed015202cc09480728167277429f89d8815b07fc0b981c3135a0702054c9750152152c4ee40a9815227640348529041a42b423288f2815315044ba40a38e0e043c1848e4a81433a342588d2a813f09b470040319782435a015c0310d09007e1db81fb0799006604c88ba8027283c04f802b1fda1c340098019003e1bec86787130e1a004c00c801f114e1bec0c884710b260a7c1c78754813f1c340098019003e1bec90f8a0f00e21c340098019003e1bec30982532432433c1b180910e6205ac19683bd03021582048c2ab141d00ae00c870d0026007c37d921e803f2adc193401980261c34002801917321ce200cc0050122004c3868191003e00ac163809f219e004c04c84650142007c015867b02563d5c0ed80190846237c3708efb0a7217c204fc2ed013d028620e80130e1a064400f802b058e11948678e8f1b2a12b48c0883d0fc6027c17682b91be1027e1e287fa80570014232867b0132433c2f682b305ee41f446f873101f608ac0158bcf2532027c20e8d951a5a00e4724409f84ce365a00fd0cf1962119404c80130e1a064400f82b311be1cc45e78efb07a220cc3c8809f06a63ed44d7409f80260264867801f05661cc446f80050cf61c341e2809d09fe13f462484c70992077424584d1113e135440587cd1f16197c7588391034605fa00fc4650e1a06449db8b0f0d75004e867870d032228240028013084e0242009c70d1412001487c867b0132433c0c8801f0b8a0db40098197192632e408d85e50111007e504867b02561c3400290f908ca02640c8801f05ee426483e8ef703c2076c1a48341013e0e6415f858d0eb635e43998c210cf20222048c0990145007e504867b02560244504800508ca433c1648d790132007c0ab927e8123026461e404d809a4eda01ccb3f02dd00de01c8036811b19840df408b8b8a1a4a03bc1cf1f81016e6f088eb13ba25d44ed89cd03e2016a03ac53d06fe072c2c240739f2a008446c40698042292a02dc6310e39013616a8cea804f06cc440400b88de002a00cc01f1af1)))) (q (q (ReplayFast.packedGroup 6 0x11e33f85df0dba1df49aa86030bc21a846e2804680873e54006c00d089202e407a400980be01ac02f8f950086193400483cf013a0f240ec805b069607744f984ca80b73db402d405f88ca3e54025405ba6aa13f2024c05b155900ae2a18fe910ee225c3e38875104a220422e8787077e4d7c60e816103321c641cd80670e8e1a2c08f802b02a2024c024405b80b601c402f406981e21f1202fc0090095016e50780558772002e00583710061002e01880c500161d3c38583c88017015435c86b3162a1c2c02d8f950015016e01893a108c9015635986b9209e033457f4041935a0102023c5df020500d622b8034808b07cc03a403d861e021a019d20105aa1aea018d09d006100ae1e18095024100a62859145097616ac26a8a4917ba33440d089ff0e9500462fa8944800b00040028011002e2d2c7f680dd02e9008e29a8848802300143938021002200047f680dd01b202241d0802304fa00a403d8727073a077c1d0877b0162251c05a833d09be0f7407b800e804700440028fed01120e840008ff101d2012a009c0070095001600980051fda036497280dd0042004400090691fe2008c1b883630056005c0f18273043a021402c8033016a012a019c0330eea18ac6714033802206742f5875907be0112015c8b305b2250413e402381664ba445982d91566017a009c00120d200149b6801300020f3459381db06424c64010827d04763d544df4013800a3fb406c92e523c209141b2936d26aa009c1498f5509fd00167f680888007285c05f89fc8003000c00083b708c9000e053800300023fb40d181bb002600ac01186c3245a392c00284a31f4e0f6c0558425250a0edc51986d0804700044d681bb1df600ac0018fed030200cc26389ed1d163c3c3518f93004637c2019d13f1c123a3a015c0010096004c0018fed037626b40d7870b09da1c142ca8efb021202dc212913f0da1004e00081bb00a9001602c8d55245a3ed2001c001037602ac1db80128003001c00182530082022416b82a706aa000400280330d4e02940158d951d1639a4870815d0ec900ce020808905ae001c0018253025a00ae0018097013227b2002c00701120b5c00180970096000413e82530082038432281fd013200144f6812c800b0fe42c34001800e000c002804b01120b5c01082770082094c15380e101b203740158d951ae633fc6cb8d630c3a00048ed84e909c205c2015c0210e1a486487084a308563bec09d807e80534afc4d94003800e000c4e74001896236542dc83a31b121f2400088331b063ccc01e80290d0e4a8a001c02b01120b5c02d800324ea365a001c04101120b5c02d8cff1b2a036406e83a30066000c25880011f66360a019c08905ae016c6ca803300b209fa019c08905ae016c06e82a7005603846b9804119fe011c6ca803304fe47fc93786210e5900ce35380771ac636542dc861d054e363c34480330ff21f4c11785d7106236246c5830b00d1011e2f68d950c3a14a41aa822b21664af485f827105c2360c19a87f1229620bc409880f10b21fd4418828b0512362c797804724e2230c2858d8e80b7037404482d7008200ac93a80e100b62ed413480a1015201de03b84b11f1902a68599099055e01a620b800e80b70fc4044402b81120b5c03480a90e1a00ac1dc805a81530434034808905ae0ee4054805b80b6022c20e80c681530374054410d8c2602740184069875a022202dc06900b5012e034804a809b01a4026410b80d215fa041c0690105002e034800a808301a4020410780d20ce2082c0690e2d03ee034896681f301a45a940f780d2361207ac06919ad03c6034908081db01a493040e980d2247a072c0691369038e0348a5681c301a433640df80d2422206ec06919890366034925e810b01a4042408980d2022206bc0691221034e034892081a301a448940c980d2243a05ec06911f502de034846a815f01a423640a9a0ea02dc4e7404580d2011204cc069015100b62ab80ac803301a490f4009801242a400c8011004241d40048bb707720f349b681d71f3e19fc70282dd1e161934325864911de172401685ad0ece1a5c51382bc8013026400c802108ca41d4008867f015e1724114800910ca072415b40af85660b241d89112813300640108465013a004404c8fed0cfe192c3248f55022a26dc8408c828033006433f864d1f3e1d54157868480330274002809911b1004600c80af077242a47f88010816f3e7c08240af8d0a0ccc0578f73055d02be057875b128e008433f40af81323fb4054c3b90111029e04e8031012f0014342867f0c9a192400382af0179015e0348470809b4c4c02a404382f20afc006403390760f42011c3350305006e31e903c801b003c003c0690046104c021802308ca02745db8fc5014e013400690751f0602a41dc83c504be00cc054837705aa001c05790e5019213f42318056800f193c01982431eae1fec0039051069222fc00d817b1fe90036021802308ca013404e83c9079e076c83e82d5139e00341ae8913016e213a026c04d07920f3c1689368809b41d401990f9009a1e0c2e382d10ee500be010802e8087008c0f589ce804f42a41dc83cd05ba076c16c82f9002e11e43174023804e008c8ca81d906e246d4002819b1156010c04b8fff01bd025e002928d0e1e4d4c8df86490506154406890788047) (ReplayFast.packedGroup 6 0x5c3188032800700645078bb7132600cc00c8aa9030214f40028aad00120b840068055017a03c4001400d80122aa40199387001a2aa429e8005155a07cc01980390f8621dc3e381810946034c06b905d213a038a006c005155a006400680bd075a0072006caa900124e1c0194009800a2ab484e8aa90a7a06042518033022a00342b68009118e298c3188d58801b00140244009801206042518aa903e600cc01c853d0f8621dc3e380190ada01b40068a1b12b63f141f78161153d003631880368013001455681810066006405e80551f8a034c31880f8800b00240088aa90dd614f40c0800506aa00cc00c90a91f520f3c05e80f114163a8c5388002800b00240088aa903e600cc01c853d0f8621e44588181094600640108005001a03c44dc85f50302022401f8465197d003625183b9001a0e02002c6eb155207cc01980390f8621e44588181006200fc02083b91e16004c1c0857d0e4a435c35380bb018e0c6400289d480830224048403f8dd606042f68641128a0e043b583b908ca19da018c10d014500860c084a3003222ac01083632152014a010c03300722aa44a480c900da0172004caa90dd614f40c084a3006615b401084a303022aa4018856d002214f4019803901a62a3c9c3806d14c60114626895b06ca0022018c355094606042b6801115521bac29e80330012008412980331552034c0209387189a298a004c03100122a3a018c6eb094600cc010c6310061004655486eb006614f40c084a3004200fc361856d00221bbc3f28ef88023128c0c0803f0ada00842f68033155207cc01c853d0f8621e4458801125de2774069806d008a256c1b780a2807f2aa40f98033007214f43e188791162010c23386a70302128c1c083a3077238bc01f4043955207cc01980390f8621e4458835506b642a401fc019268e00fa010c033155207cc01c853d0f8621e445880110da60cd40c084a30f1a00647a286f106aa1a9c355804100423f4c1d183b900d22832020c033007200645548a1b13ba33f4069806d22320e8c1d687c5153d00463698359002100fe36983350dd600cc00c898d002226e201cc45b01a1008e31880168003008c2c680008027004c16e40019fe23e5400080071af1008e0038023001d00de0148ee680631b0c42e8ef880430f2c7f98380803301c400b8019054e00c200cc01900e23fb415380891af1006600c8fed00e20a9c044897a801b008400c800c8067029c5554031814e28ca017c0a70875008e05380f680431d4c7f84015814e020a005c3b90015004e00982d88017029c01880131fe2020401984a301ea002c01084bf00ae008a005c013002a002c8548377006e1d5c39089bb121a0b641228c95005e17da01bc7570e463f4c0098f7080671c944f84015806202047f88013002a128c25f8369128e260c05380f500ae00840114015814e04f401880151fe2002c00982a70eb612cc309805701ea37e422a40319fda042c009c2d7002500a605380568027029c7f88012804b029c025401d8c8600c200cc0a70031005e00b80a71b2a00940458e8b003a330435d8d7912f616342ea80af1cd2109494d86e5108e01bc88a401d804a022c00e804101f60a0c0398e86804b007400b8d950042016c747804101f639547438265095a133200ec0a7003a009474580211d1e34b40308d95165609546f8825300721c340608e48804b00746968be10b6a013c00b8029008e365404f804d1e3a4384012803300ca00fc74784a301d612a40c08fed036201e4067870b24d23a040738bdd011e00dc7b082111ce22e2409f81430085013e69680171b2a027c5958e8f169e28a407584a91cd23a041ee809b1719007600b8e551b2a099400e8530804b013406c8032803b0994696814500423a3c8d58511095600740128e8123ba39a2026c0a70fb21e444bd86bb1af216342ea804f015d011e153805b007f1f8441d8d2d01be00cc74580210f923a3a019c7e110761f643c88d2d202e2ed42548e81018600fc0318e68805334b400b8d9500520a9c02d80ed011206049508e8b00423a3c7878b2b042e095472a92bd1be100a66ca85c3042a3c7470180211d1d005e02680171d16008402d807d1769005e053804d002e128c01986bb1af217542c68e69015e0094212842f08623cd442387a900a200a48f98e8113fe129c8d480471d1d01466968bb5095221ac74083c71ca900ce05384a300fa03946968bb501d638a425492fb0b1a0f7474080af1cd20e9444c8425004a39c4724929b00a203549074017894625ec5c680ab00fa005c6968bb5006612a42e48fed1d021a5c28584b9253a48da026c04d00be25ec5c680ab00fa005c0728059020a34b4243803324de39540c08fed034a0e7c0308e8b1b96405c7478f0f107a233c3dc8f6b1d01017e053804b016e13742c68425135e35e4216807d0da2121c0308e54809b017c053804b016e13742c68425135e35e402c842d002e013404286d105ae3fb4094802102da25b202fc0a7001e25ec5c680ab002e00cc07a855d0252258202dc0a712f635e42c6804a809f109494d8e68808f1eac364800b20f1010e027818e8067016404240099f2a00240218057020e02741e783c903b60eb4035804700661a9427e40339f2a010c02b81070012027403583cf03b60f241d6804705f213f43cd80070065)) (q (ReplayFast.packedGroup 5 0x3372008cf55043619aa007cc4d001b0024001800d150a003c547805507724acc85483cd06ee076c0088d61121a08ec13982770bed004635e86b72175003e00680090022003c00f898e801f00440048aa900663fa4006800f10ee225c3e3887505c207e43c680391f8a427488c8a7f155a0e8c38c801703324d7c1cd88cd0031004655480331fd2003443b88970f8e21d4433882505c207e4004878d007225240088aad1f8a29fc38c8589002a263c00b819926be0e6c00cc6cf0d9a40f200ac0091f8a29fc38c8aa9155a000c54280330f1a00e497e83b706aa00b40098a89050a05a42848507070a1a4406d83f3006a067c1914011955200cc7f4800d001e00449b8898e80232aa40198fe9001a003c43b87c703f200247e2864314fe0e8c82e80f30041003e4e5800f00762522007c033139621ec44e8aa9213a2ab4318803c801b0024008800d001e015456190a8801f00cc01c89dd061e003a006c00900222edc019800d002a25d2006c01100123f14554803305c2000c01c800d139a00561878022801b3fa443b88970f8e21d441281f90f1a1c640cc935f20ba0e6c60e83a9119a403406a8bf9063e1fe43fb87b7112a03f4356800d19b500460048fc5155200cc7f48877112e1f1c43c881b10ea07e40018039003a00444558019155a4e845db9195002a0dc40ed86b509c6006c36586d50e1e2b1c4cc8a97005e0d5a00dc0091f8a22ac55481f900663fa443a8879103621dc3e38897003a004400c8aad27422edc32183a300060054271801b067e009c5638999152e0c740104027955200cc7f48879103600740048fc5115607e443a88770f8e225c0088019155a4e845db86430746000c00a84e300360cfc4309175004e2aba007c029001d009e4c980db155200cc548802183f200aa00dcaa900663fa443b88970f8e21e443081f90f1a252c4ad893712a646f438c905d22ea18b43a1867c803300243698bb7006600e400186eb16ba00247e2837b04760b845548f59002e23041dc90a9004e09cc13b82931eaa17da00bc8250f1a066438c8c1d26be064c1d4839b0b124034345801a802300740048aa900663fa443a80190012004400b8aac80230f04019803915521b4c66d8010803b0024115801d002f0dc400b401d801208ac1e08aa900663fa443a82e1000600e455686d3001a004400cc36f002f03bc13d4011801245047e28003155200cc3c6894b12a2253c31f81930202256c38f83b9121a281c4aa400d8da60f047f48877112e21e4458881b10ea1e341ad8c190f5a032c4c2868b01aa17cc99187ed0fd61edc44a881101fe1abc192808d26bd002600c8a0e800b) (q (ReplayFast.packedGroup 2 0x1e004800300662aa485681ff00260a147f7880110fa212c7f4400580660014183800394aa000c004852910960edc7f680ad0a55000e003800b0006003c019802313b9002e019830f0049000e00780090006002c4e992b30a31002e004800f001600347e283b91c0a004c1e6829303b2004408e90d70052) (ReplayFast.packedGroup 0 0x40688003006600140048aa9000e0edc1dc93871341001e0038005155d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33992 : (runProg 6 (evenMask 217) (s33992,get4 s33992 0) p33992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h4 h26 h34 h36 h38 h68 h88 h90 h96 h98 h100 h102 h108 h118 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u4 (R u1 Z39 1) 4) 34)
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4381 u26 26) u36 36) u90 90) u100 100)
  have u81 := (R (R (R (R Z4382 u26 26) u36 36) u90 90) u100 100)
  have u33 := (R (R (R (R Z4383 u26 26) u36 36) u90 90) u100 100)
  have u97 := (R (R (R (R Z4384 u26 26) u36 36) u90 90) u100 100)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s33992 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3542,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z788 79),(R (R Z5317 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6472,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z2682,Z7363,Z2682,Z2682⟩⟩,⟨⟨Z290,Z3764,Z290,Z290⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R (R (R Z5511 u26 26) u36 36) u90 90) u100 100),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R Z2107 u33 33),Z6884,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R (R (R Z2909 u88 88) u118 118) u128 128),(R (R Z7555 u88 88) u118 118),(R (R (R Z2909 u88 88) u118 118) u128 128),(R (R (R Z2909 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z485 u2 2) u26 26),(R (R Z4789 u36 36) u100 100),(R (R Z485 u2 2) u26 26),(R (R Z485 u2 2) u26 26)⟩,⟨Z1186,Z5823,Z1186,Z1186⟩,⟨Z2295,Z7041,Z2295,Z2295⟩,(R u108 Z3105 108)⟩,⟨⟨Z671,(R (R Z5078 u36 36) u100 100),Z671,Z671⟩,⟨Z1470,Z6184,Z1470,Z1470⟩,⟨Z2454,Z7201,Z2454,Z2454⟩,(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3582,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z911 u81 81) u90 90),Z5351,(R (R Z911 u81 81) u90 90),(R (R Z911 u81 81) u90 90)⟩,⟨(R u38 (R u34 Z1943 34) 38),Z6572,(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R u113 Z2738 113),(R Z7403 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3831,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1072 u81 81),(R (R (R (R Z5543 u26 26) u36 36) u90 90) u100 100),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R Z2135 u97 97),(R Z6918 u88 88),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u113 Z2956 113),Z7670,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4825 u26 26) u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1257 u17 17) u26 26),Z6036,(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨Z2343,(R Z7084 u88 88),Z2343,Z2343⟩,(R u127 Z3151 127)⟩,⟨⟨Z704,(R (R Z5114 u26 26) u90 90),Z704,Z704⟩,⟨(R Z1499 u95 95),Z6231,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2525 113),Z7237,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3351⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u2 2) 4) u36 36),Z3644,(R (R u4 (R Z164 u2 2) 4) u36 36),(R (R u4 (R Z164 u2 2) 4) u36 36)⟩,⟨Z953,Z5402,Z953,Z953⟩,⟨Z2025,Z6616,Z2025,Z2025⟩,⟨(R u63 Z2815 63),(R Z7486 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z383,Z3875,Z383,Z383⟩,⟨Z1089,(R (R Z5571 u26 26) u90 90),Z1089,Z1089⟩,⟨(R u108 Z2175 108),(R (R Z6957 u88 88) u118 118),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3013 u90 90),(R Z7732 u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u4 Z573 4),(R (R Z4942 u36 36) u100 100),(R u4 Z573 4),(R u4 Z573 4)⟩,⟨Z1369,Z6087,Z1369,Z1369⟩,⟨(R u38 Z2363 38),(R Z7126 u118 118),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3197⟩,⟨⟨Z720,Z5206,Z720,Z720⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6292,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),Z7275,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3719,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u4 Z982 4),(R (R Z5428 u26 26) u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2065,Z6660,Z2065,Z2065⟩,⟨Z2870,(R Z7521 u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z440 65),Z4753,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1129,(R (R Z5765 u36 36) u100 100),Z1129,Z1129⟩,⟨(R u108 Z2269 108),Z7013,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3057 127),(R Z7817 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5014 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1418 u26 26),Z6124,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2393,Z7173,Z2393,Z2393⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z748 79),(R (R Z5237 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1809,(R (R Z6393 u88 88) u118 118),Z1809,Z1809⟩,⟨(R u113 Z2632 113),(R Z7308 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 (R u79 Z792 79) 96),Z5326,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u38 (R u34 Z1929 34) 38),(R Z6488 u118 118),(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨Z2691,(R Z7375 u118 118),Z2691,Z2691⟩⟩,⟨⟨(R Z297 u102 102),Z3773,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1045 u17 17),(R (R Z5516 u26 26) u90 90),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z2112,Z6900,Z2112,Z2112⟩,⟨(R u49 Z2920 49),(R Z7563 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z496,(R (R Z4799 u26 26) u90 90),Z496,Z496⟩,⟨Z1194,Z5831,Z1194,Z1194⟩,⟨Z2319,Z7050,Z2319,Z2319⟩,Z3112⟩,⟨⟨Z684,(R (R Z5092 u36 36) u100 100),Z684,Z684⟩,⟨Z1479,Z6200,Z1479,Z1479⟩,⟨Z2478,(R Z7206 u88 88),Z2478,Z2478⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3593,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z915 u81 81) u90 90),(R (R Z5374 u36 36) u100 100),(R (R Z915 u81 81) u90 90),(R (R Z915 u81 81) u90 90)⟩,⟨Z2001,Z6587,Z2001,Z2001⟩,⟨(R u113 Z2745 113),(R (R Z7409 u88 88) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3848,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1077,(R (R (R (R Z5547 u26 26) u36 36) u90 90) u100 100),Z1077,Z1077⟩,⟨(R u34 Z2145 34),Z6929,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2976,(R Z7683 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4862 u36 36) u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1274,Z6051,Z1274,Z1274⟩,⟨Z2348,(R Z7091 u88 88),Z2348,Z2348⟩,(R u127 Z3162 127)⟩,⟨⟨Z708,(R (R Z5153 u36 36) u100 100),Z708,Z708⟩,⟨Z1510,Z6248,Z1510,Z1510⟩,⟨(R u113 Z2531 113),(R Z7246 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3680,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z964 u81 81),Z5412,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2030,(R Z6624 u118 118),Z2030,Z2030⟩,⟨(R u127 Z2834 127),(R (R Z7499 u88 88) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z403 u88 88),Z3880,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1093,(R (R Z5577 u26 26) u90 90),Z1093,Z1093⟩,⟨Z2189,Z6974,Z2189,Z2189⟩,⟨(R Z3017 u90 90),(R Z7792 u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4966 u26 26) u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1376,(R Z6095 u118 118),Z1376,Z1376⟩,⟨Z2367,(R Z7150 u118 118),Z2367,Z2367⟩,Z3201⟩,⟨⟨(R u15 Z730 15),Z5219,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R Z6344 u118 118),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨(R u113 Z2576 113),(R Z7281 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3454⟩⟩,⟨⟨⟨Z255,Z3735,Z255,Z255⟩,⟨(R u4 Z986 4),(R (R Z5467 u36 36) u100 100),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6671,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2875,(R (R Z7537 u88 88) u118 118),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z449 65),Z4769,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1154,(R (R Z5771 u36 36) u100 100),Z1154,Z1154⟩,⟨(R u108 Z2275 108),Z7018,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3068,Z7829,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5018 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1428,Z6140,Z1428,Z1428⟩,⟨(R Z2398 u102 102),Z7181,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z755 79),(R (R Z5271 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6400 u88 88),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2636 113),(R Z7313 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3559,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z885 u2 2) u17 17) u26 26),(R (R Z5332 u26 26) u90 90),(R (R (R Z885 u2 2) u17 17) u26 26),(R (R (R Z885 u2 2) u17 17) u26 26)⟩,⟨(R u38 Z1933 38),Z6500,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2697 u100 100),Z7392,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u15 Z302 15),Z3799,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1052,(R (R (R (R Z5522 u26 26) u36 36) u90 90) u100 100),Z1052,Z1052⟩,⟨Z2121,Z6905,Z2121,Z2121⟩,⟨(R u49 Z2932 49),(R Z7586 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4814 u26 26) u90 90),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1203 u32 32),Z5870,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2329,Z7056,Z2329,Z2329⟩,Z3124⟩,⟨⟨Z691,(R (R Z5103 u26 26) u90 90),Z691,Z691⟩,⟨Z1483,Z6208,Z1483,Z1483⟩,⟨Z2495,(R Z7211 u88 88),Z2495,Z2495⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z935,(R (R Z5378 u36 36) u100 100),Z935,Z935⟩,⟨Z2007,(R Z6596 u118 118),Z2007,Z2007⟩,⟨(R u38 Z2767 38),Z7436,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z349,Z3860,Z349,Z349⟩,⟨Z1081,(R (R Z5559 u26 26) u90 90),Z1081,Z1081⟩,⟨(R u34 Z2156 34),Z6935,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R Z2991 u26 26),(R Z7703 u118 118),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4867 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6060,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u38 Z2353 38),Z7109,(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R u127 Z3166 127)⟩,⟨⟨Z712,Z5177,Z712,Z712⟩,⟨(R u96 Z1530 96),Z6268,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u49 Z2542 49),Z7264,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3688,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z969 u81 81),(R (R Z5418 u26 26) u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2038,Z6632,Z2038,Z2038⟩,⟨(R u127 Z2846 127),(R Z7508 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3885,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1107,(R (R Z5583 u26 26) u90 90),Z1107,Z1107⟩,⟨(R u108 Z2217 108),(R Z6980 u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3024 63),Z7800,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z603,(R (R Z4972 u26 26) u90 90),Z603,Z603⟩,⟨(R Z1392 u95 95),Z6103,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2377,Z7159,Z2377,Z2377⟩,Z3213⟩,⟨⟨(R u15 Z737 15),(R (R Z5227 u26 26) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u36 36),(R Z6372 u88 88),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u36 36),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u36 36)⟩,⟨(R u49 Z2596 49),(R Z7290 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u38 Z267 38),Z3749,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z992,(R (R Z5471 u36 36) u100 100),Z992,Z992⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6696 u118 118),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2880,(R (R Z7544 u88 88) u118 118),Z2880,Z2880⟩⟩,⟨⟨Z459,Z4777,Z459,Z459⟩,⟨Z1171,(R (R Z5775 u36 36) u100 100),Z1171,Z1171⟩,⟨(R u108 Z2284 108),(R Z7032 u118 118),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R Z3092 u44 44),Z7839,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z647 79),Z5057,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u96 Z1438 96),Z6155,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7187,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3245 63)⟩,⟨⟨(R u15 Z760 15),(R (R Z5275 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1874 38),Z6424,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2656,(R (R Z7318 u88 88) u118 118),Z2656,Z2656⟩,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3574,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z889 u2 2) u17 17) u26 26),(R (R Z5337 u26 26) u90 90),(R (R (R Z889 u2 2) u17 17) u26 26),(R (R (R Z889 u2 2) u17 17) u26 26)⟩,⟨(R u38 (R u34 Z1937 34) 38),(R Z6525 u118 118),(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,⟨(R u49 Z2701 49),(R Z7397 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3826,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1059,(R (R Z5527 u26 26) u90 90),Z1059,Z1059⟩,⟨(R Z2130 u97 97),Z6913,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2947 113),Z7660,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4820 u26 26) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1208 u32 32),Z5918,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2339,(R Z7068 u88 88),Z2339,Z2339⟩,(R u63 Z3128 63)⟩,⟨⟨Z695,(R (R Z5109 u26 26) u90 90),Z695,Z695⟩,⟨(R Z1494 u95 95),Z6220,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2511 49),Z7231,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3637,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z949,Z5393,Z949,Z949⟩,⟨Z2015,Z6604,Z2015,Z2015⟩,⟨Z2775,(R Z7459 u118 118),Z2775,Z2775⟩⟩,⟨⟨(R u4 Z366 4),Z3866,(R u4 Z366 4),(R u4 Z366 4)⟩,⟨Z1085,(R (R Z5563 u26 26) u90 90),Z1085,Z1085⟩,⟨Z2168,(R Z6951 u88 88),Z2168,Z2168⟩,⟨Z3002,(R Z7716 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4911 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1363,Z6075,Z1363,Z1363⟩,⟨(R u38 Z2359 38),Z7114,(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3188⟩,⟨⟨Z716,(R (R Z5194 u26 26) u90 90),Z716,Z716⟩,⟨(R u96 Z1541 96),Z6283,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u49 Z2546 49),Z7269,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3704,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z977,(R (R Z5424 u26 26) u90 90),Z977,Z977⟩,⟨(R u38 Z2045 38),(R Z6648 u118 118),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z2852 127),(R Z7515 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4741 u36 36) u100 100),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5614 u36 36) u100 100),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u108 Z2224 108),(R Z6990 u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3049 127),(R Z7813 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z612 u68 68),(R (R Z4976 u26 26) u90 90),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1403,Z6111,Z1403,Z1403⟩,⟨Z2384,(R Z7168 u118 118),Z2384,Z2384⟩,(R (R Z3227 u118 118) u128 128)⟩,⟨⟨(R u79 Z743 79),(R (R Z5231 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z6380 u88 88),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u113 Z2621 113),Z7296,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3488⟩⟩,⟨⟨⟨Z281,Z3760,Z281,Z281⟩,⟨Z1011,Z5503,Z1011,Z1011⟩,⟨Z2089,(R Z6704 u118 118),Z2089,Z2089⟩,⟨Z2885,(R (R Z7550 u88 88) u118 118),Z2885,Z2885⟩⟩,⟨⟨(R (R Z480 u2 2) u26 26),Z4784,(R (R Z480 u2 2) u26 26),(R (R Z480 u2 2) u26 26)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5783 u36 36) u100 100),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u108 Z2291 108),(R Z7036 u118 118),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R Z3097 u44 44),(R Z7851 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5063 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1447,(R Z6164 u118 118),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7195,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z767 15),Z5295,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1912,Z6448,Z1912,Z1912⟩,⟨(R Z2670 u36 36),Z7340,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3543,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z789 79),Z5320,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1923 u97 97),Z6479,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2684,(R Z7368 u118 118),Z2684,Z2684⟩⟩,⟨⟨Z294,Z3765,Z294,Z294⟩,⟨(R (R Z1022 u68 68) u88 88),(R (R Z5513 u26 26) u90 90),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨(R Z2108 u33 33),(R Z6887 u88 88),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R (R Z2910 u88 88) u128 128),(R Z7556 u88 88),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨Z486,Z4796,Z486,Z486⟩,⟨Z1188,Z5824,Z1188,Z1188⟩,⟨Z2300,Z7044,Z2300,Z2300⟩,Z3106⟩,⟨⟨Z677,Z5085,Z677,Z677⟩,⟨Z1471,Z6187,Z1471,Z1471⟩,⟨(R Z2475 u44 44),(R Z7202 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,(R u63 Z3265 63)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3585,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z912 u81 81) u90 90),(R (R Z5353 u36 36) u100 100),(R (R Z912 u81 81) u90 90),(R (R Z912 u81 81) u90 90)⟩,⟨(R u38 Z1944 38),Z6575,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2739 113),(R Z7404 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3832,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1074 u81 81),(R (R (R (R Z5544 u26 26) u36 36) u90 90) u100 100),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2136,Z6920,Z2136,Z2136⟩,⟨(R u113 Z2958 113),(R Z7671 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4839 u36 36) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1259 u17 17) u26 26),Z6040,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2344,(R Z7086 u88 88),Z2344,Z2344⟩,(R u127 Z3152 127)⟩,⟨⟨Z705,(R (R Z5150 u36 36) u100 100),Z705,Z705⟩,⟨Z1500,Z6232,Z1500,Z1500⟩,⟨(R u113 Z2526 113),Z7240,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3352⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),Z3647,(R (R u4 (R Z165 u2 2) 4) u36 36),(R (R u4 (R Z165 u2 2) 4) u36 36)⟩,⟨Z960,Z5404,Z960,Z960⟩,⟨Z2027,Z6619,Z2027,Z2027⟩,⟨(R u63 Z2820 63),(R Z7488 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z394,Z3876,Z394,Z394⟩,⟨Z1090,(R (R Z5572 u26 26) u90 90),Z1090,Z1090⟩,⟨(R u108 Z2178 108),(R Z6958 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3014 u90 90),Z7773,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u4 Z576 4),Z4949,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨Z1370,Z6088,Z1370,Z1370⟩,⟨Z2364,Z7144,Z2364,Z2364⟩,Z3198⟩,⟨⟨Z721,Z5207,Z721,Z721⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6296 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z7276 u118 118),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3721,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z983,(R (R Z5430 u26 26) u90 90),Z983,Z983⟩,⟨Z2066,Z6663,Z2066,Z2066⟩,⟨Z2871,(R Z7532 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4754 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1130,(R (R Z5768 u36 36) u100 100),Z1130,Z1130⟩,⟨(R u108 Z2271 108),(R Z7014 u118 118),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3061 127),Z7820,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5015 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u96 Z1425 96),Z6135,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2395 u102 102),(R Z7174 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z750 79),(R (R Z5248 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1812 u97 97) u100 100),(R (R Z6395 u88 88) u118 118),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u113 Z2633 113),(R Z7309 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z793 79),(R (R Z5327 u26 26) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 (R u34 Z1930 34) 38),Z6491,(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R Z2694 u100 100),Z7380,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z298 u102 102),Z3774,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1046 u17 17),(R (R Z5517 u26 26) u90 90),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2113,Z6901,Z2113,Z2113⟩,⟨(R u49 Z2921 49),(R (R Z7564 u88 88) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z498,(R (R Z4803 u36 36) u100 100),Z498,Z498⟩,⟨Z1195,Z5843,Z1195,Z1195⟩,⟨Z2326,(R Z7051 u118 118),Z2326,Z2326⟩,(R u108 Z3113 108)⟩,⟨⟨Z688,Z5098,Z688,Z688⟩,⟨Z1480,Z6203,Z1480,Z1480⟩,⟨(R Z2479 u44 44),(R Z7207 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u63 Z3270 63)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z917,(R (R Z5375 u36 36) u100 100),Z917,Z917⟩,⟨Z2002,Z6588,Z2002,Z2002⟩,⟨(R Z2750 u118 118),(R Z7410 u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z343 79),Z3854,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1078,(R (R (R (R Z5548 u26 26) u36 36) u90 90) u100 100),Z1078,Z1078⟩,⟨Z2146,(R Z6930 u118 118),Z2146,Z2146⟩,⟨Z2977,Z7684,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4863 u36 36) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6052,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u38 Z2350 38),(R Z7092 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u127 Z3163 127)⟩,⟨⟨Z709,Z5167,Z709,Z709⟩,⟨Z1520,Z6252,Z1520,Z1520⟩,⟨(R u113 Z2534 113),Z7259,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3682,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z965 u81 81),Z5414,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u38 Z2032 38),Z6627,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2837 127),(R Z7501 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3881,(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1094,(R (R Z5578 u26 26) u90 90),Z1094,Z1094⟩,⟨Z2203,Z6975,Z2203,Z2203⟩,⟨Z3018,Z7793,Z3018,Z3018⟩⟩,⟨⟨Z594,(R (R Z4967 u26 26) u90 90),Z594,Z594⟩,⟨Z1382,(R Z6096 u118 118),Z1382,Z1382⟩,⟨(R u38 Z2368 38),Z7151,(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3203⟩,⟨⟨(R u15 Z731 15),(R (R Z5222 u26 26) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z6347,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R (R Z2593 u98 98) u118 118),Z7287,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3456⟩⟩,⟨⟨⟨Z261,Z3737,Z261,Z261⟩,⟨(R u4 Z987 4),(R (R Z5468 u36 36) u100 100),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6672,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2877,(R Z7539 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4770 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1155,(R (R Z5772 u36 36) u100 100),Z1155,Z1155⟩,⟨(R u108 Z2278 108),Z7019,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3071,(R Z7830 u118 118),Z3071,Z3071⟩⟩,⟨⟨Z643,(R (R Z5019 u36 36) u100 100),Z643,Z643⟩,⟨Z1429,Z6143,Z1429,Z1429⟩,⟨(R Z2399 u102 102),Z7184,(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z5272 u36 36) u100 100),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1817 u97 97),Z6416,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2645,(R Z7314 u88 88),Z2645,Z2645⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3560,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z886 u17 17) u26 26),(R (R Z5333 u26 26) u90 90),(R (R Z886 u17 17) u26 26),(R (R Z886 u17 17) u26 26)⟩,⟨(R u38 Z1934 38),Z6503,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2698 u100 100),(R Z7393 u118 118),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u15 Z305 15),Z3813,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1053,(R (R Z5524 u26 26) u90 90),Z1053,Z1053⟩,⟨Z2122,Z6906,Z2122,Z2122⟩,⟨(R u113 Z2940 113),(R Z7628 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z507,(R (R (R (R Z4816 u26 26) u36 36) u90 90) u100 100),Z507,Z507⟩,⟨(R Z1204 u32 32),Z5886,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2330,Z7065,Z2330,Z2330⟩,(R u63 Z3125 63)⟩,⟨⟨Z692,(R (R (R (R Z5105 u26 26) u36 36) u90 90) u100 100),Z692,Z692⟩,⟨Z1490,Z6211,Z1490,Z1490⟩,⟨(R u108 Z2498 108),(R Z7212 u88 88),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z940 u17 17),(R (R Z5379 u36 36) u100 100),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2009,Z6599,Z2009,Z2009⟩,⟨Z2768,Z7437,Z2768,Z2768⟩⟩,⟨⟨Z353,Z3861,Z353,Z353⟩,⟨Z1082,(R (R Z5560 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u108 Z2163 108),(R Z6944 u118 118),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2992,Z7709,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z551 79),Z4880,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1287 u81 81),Z6067,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u38 Z2356 38),Z7110,(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3175⟩,⟨⟨Z713,Z5183,Z713,Z713⟩,⟨Z1535,Z6271,Z1535,Z1535⟩,⟨(R u49 Z2543 49),Z7265,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3697,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z970,(R (R Z5419 u26 26) u90 90),Z970,Z970⟩,⟨Z2039,Z6639,Z2039,Z2039⟩,⟨(R u127 Z2847 127),(R Z7509 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3886,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1108,(R (R Z5585 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u108 Z2218 108),Z6984,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3025 63),(R Z7801 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4973 u26 26) u90 90),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1393 u95 95),Z6104,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2378,(R Z7161 u118 118),Z2378,Z2378⟩,Z3222⟩,⟨⟨(R u15 Z739 15),(R (R Z5228 u26 26) u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1765,(R Z6373 u88 88),Z1765,Z1765⟩,⟨(R u49 Z2597 49),Z7291,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3464⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3756,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z998,Z5484,Z998,Z998⟩,⟨Z2083,Z6699,Z2083,Z2083⟩,⟨Z2882,(R Z7546 u88 88),Z2882,Z2882⟩⟩,⟨⟨Z460,Z4780,Z460,Z460⟩,⟨Z1174,(R (R Z5777 u36 36) u100 100),Z1174,Z1174⟩,⟨(R u108 Z2287 108),Z7033,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3094 u44 44),(R Z7842 u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z648 79),Z5058,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 Z1439 96),Z6156,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7188 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z762 15),(R (R Z5276 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1879 38),Z6435,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2658,(R Z7319 u88 88),Z2658,Z2658⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3575,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z902,(R (R Z5339 u26 26) u90 90),Z902,Z902⟩,⟨(R u38 Z1940 38),(R Z6527 u118 118),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u49 Z2706 49),(R Z7399 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3828,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1064,(R (R Z5528 u26 26) u90 90),Z1064,Z1064⟩,⟨(R Z2131 u97 97),Z6914,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u113 Z2952 113),Z7663,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z511 u90 90),(R (R Z4821 u26 26) u90 90),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨Z1235,Z6031,Z1235,Z1235⟩,⟨Z2340,(R Z7080 u118 118),Z2340,Z2340⟩,(R u63 Z3137 63)⟩,⟨⟨Z697,(R (R Z5110 u26 26) u90 90),Z697,Z697⟩,⟨(R Z1495 u95 95),Z6223,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2515 49),Z7234,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3639,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z950,Z5397,Z950,Z950⟩,⟨Z2016,Z6607,Z2016,Z2016⟩,⟨Z2806,(R Z7466 u118 118),Z2806,Z2806⟩⟩,⟨⟨Z369,Z3868,Z369,Z369⟩,⟨Z1086,(R (R Z5565 u26 26) u90 90),Z1086,Z1086⟩,⟨Z2169,(R Z6952 u88 88),Z2169,Z2169⟩,⟨Z3005,(R Z7721 u118 118),Z3005,Z3005⟩⟩,⟨⟨Z562,(R (R Z4923 u26 26) u90 90),Z562,Z562⟩,⟨Z1364,Z6076,Z1364,Z1364⟩,⟨Z2360,Z7115,Z2360,Z2360⟩,Z3194⟩,⟨⟨Z717,(R (R Z5198 u36 36) u100 100),Z717,Z717⟩,⟨(R u96 Z1542 96),Z6284,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z7270 u118 118),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3706,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u4 Z978 4),(R (R Z5425 u26 26) u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u38 Z2046 38),Z6651,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2855,(R Z7518 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z426 1),Z4748,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z5761 u36 36) u100 100),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u108 Z2225 108),Z7002,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3050 127),Z7814,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z618,(R (R Z4978 u26 26) u90 90),Z618,Z618⟩,⟨Z1404,(R Z6115 u88 88),Z1404,Z1404⟩,⟨Z2386,Z7169,Z2386,Z2386⟩,(R (R Z3229 u118 118) u128 128)⟩,⟨⟨(R u79 Z744 79),(R (R Z5232 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z6387 u88 88),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u113 Z2622 113),Z7304,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3489⟩⟩,⟨⟨⟨Z284,Z3761,Z284,Z284⟩,⟨(R (R Z1017 u68 68) u88 88),Z5505,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2096,Z6707,Z2096,Z2096⟩,⟨Z2891,(R Z7551 u88 88),Z2891,Z2891⟩⟩,⟨⟨(R Z481 u2 2),(R (R Z4785 u26 26) u90 90),(R Z481 u2 2),(R Z481 u2 2)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z5786 u36 36) u100 100),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z7037,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,Z3099⟩,⟨⟨(R u79 Z659 79),Z5066,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1452,Z6168,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7198,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z785 79),Z5311,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6459,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R Z2671 u36 36),(R Z7341 u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3545,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u96 (R u79 Z790 79) 96),Z5324,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u38 (R u34 Z1925 34) 38),Z6480,(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨Z2686,Z7370,Z2686,Z2686⟩⟩,⟨⟨(R Z295 u102 102),Z3767,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1023,(R (R Z5514 u26 26) u90 90),Z1023,Z1023⟩,⟨(R Z2109 u33 33),Z6889,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R (R (R Z2911 u88 88) u118 118) u128 128),(R Z7561 u88 88),(R (R (R Z2911 u88 88) u118 118) u128 128),(R (R (R Z2911 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z489,Z4797,Z489,Z489⟩,⟨Z1189,Z5828,Z1189,Z1189⟩,⟨Z2314,Z7045,Z2314,Z2314⟩,(R u108 Z3107 108)⟩,⟨⟨Z678,Z5087,Z678,Z678⟩,⟨Z1473,Z6188,Z1473,Z1473⟩,⟨(R Z2476 u44 44),(R Z7203 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3589,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z913 u81 81),Z5359,(R Z913 u81 81),(R Z913 u81 81)⟩,⟨Z1977,Z6579,Z1977,Z1977⟩,⟨(R u113 Z2743 113),(R Z7407 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3842,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1075 u81 81),(R (R (R (R Z5545 u26 26) u36 36) u90 90) u100 100),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u34 Z2141 34),Z6921,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2961,Z7677,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4860 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1260 u17 17) u26 26),Z6044,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2345,(R Z7088 u88 88),Z2345,Z2345⟩,(R u127 Z3153 127)⟩,⟨⟨Z706,(R (R Z5151 u36 36) u100 100),Z706,Z706⟩,⟨Z1508,(R Z6240 u88 88),Z1508,Z1508⟩,⟨(R u113 Z2527 113),Z7241,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3355⟩⟩,⟨⟨⟨(R (R u4 (R Z167 u2 2) 4) u36 36),Z3649,(R (R u4 (R Z167 u2 2) 4) u36 36),(R (R u4 (R Z167 u2 2) 4) u36 36)⟩,⟨Z961,Z5408,Z961,Z961⟩,⟨Z2028,Z6620,Z2028,Z2028⟩,⟨(R u63 Z2826 63),(R Z7494 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3878,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1091,(R (R Z5573 u26 26) u90 90),Z1091,Z1091⟩,⟨Z2181,Z6964,Z2181,Z2181⟩,⟨(R Z3015 u90 90),(R Z7774 u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u4 Z579 4),(R (R Z4952 u26 26) u90 90),(R u4 Z579 4),(R u4 Z579 4)⟩,⟨Z1371,Z6091,Z1371,Z1371⟩,⟨(R u38 Z2365 38),Z7148,(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3199⟩,⟨⟨Z722,(R (R Z5208 u26 26) u90 90),Z722,Z722⟩,⟨(R u96 Z1644 96),Z6327,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2569 113),Z7277,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3451⟩⟩,⟨⟨⟨Z247,Z3722,Z247,Z247⟩,⟨(R u4 Z984 4),(R (R Z5433 u36 36) u100 100),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2076,(R Z6667 u118 118),Z2076,Z2076⟩,⟨Z2872,(R Z7535 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4758 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1148,(R (R Z5769 u36 36) u100 100),Z1148,Z1148⟩,⟨(R u108 Z2272 108),Z7015,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3062 127),Z7827,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5016 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u96 Z1426 96),Z6136,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2396 u102 102),Z7176,(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z751 79),(R (R Z5269 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R Z6396 u88 88) u118 118),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u113 Z2634 113),(R Z7311 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3553,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z5328 u26 26) u90 90),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u38 (R u34 Z1931 34) 38),Z6492,(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨Z2695,(R Z7381 u118 118),Z2695,Z2695⟩⟩,⟨⟨(R Z299 u102 102),Z3793,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1048 u17 17),(R (R Z5518 u26 26) u90 90),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2115,Z6902,Z2115,Z2115⟩,⟨(R u49 Z2929 49),(R Z7565 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z500,Z4810,Z500,Z500⟩,⟨Z1198,Z5853,Z1198,Z1198⟩,⟨Z2327,Z7052,Z2327,Z2327⟩,(R u108 Z3117 108)⟩,⟨⟨Z689,Z5099,Z689,Z689⟩,⟨Z1481,Z6204,Z1481,Z1481⟩,⟨(R u108 Z2491 108),(R Z7208 u88 88),(R u108 Z2491 108),(R u108 Z2491 108)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z922,(R (R Z5376 u36 36) u100 100),Z922,Z922⟩,⟨Z2004,Z6591,Z2004,Z2004⟩,⟨Z2764,(R Z7421 u118 118),Z2764,Z2764⟩⟩,⟨⟨(R u79 Z344 79),Z3858,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1079,(R (R (R (R Z5549 u26 26) u36 36) u90 90) u100 100),Z1079,Z1079⟩,⟨(R u34 Z2153 34),(R Z6932 u88 88),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R Z2989 u26 26),(R Z7685 u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4864 u36 36) u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6055,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2351,(R (R Z7093 u88 88) u118 118),Z2351,Z2351⟩,(R u127 Z3164 127)⟩,⟨⟨Z710,Z5173,Z710,Z710⟩,⟨(R u96 Z1528 96),Z6260,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7261,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3684,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z966 u81 81),Z5416,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u38 Z2033 38),Z6628,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2840 127),(R Z7504 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3882,(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨Z1095,(R (R Z5580 u26 26) u90 90),Z1095,Z1095⟩,⟨(R Z2212 u44 44),Z6978,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3019 63),(R Z7796 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u108 Z595 108),(R (R (R (R Z4969 u26 26) u36 36) u90 90) u100 100),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1389 u95 95),Z6099,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2371,Z7155,Z2371,Z2371⟩,Z3209⟩,⟨⟨(R u15 Z732 15),(R (R Z5223 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R Z6356 u88 88),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨Z2594,(R Z7288 u118 118),Z2594,Z2594⟩,Z3458⟩⟩,⟨⟨⟨(R u38 Z262 38),Z3739,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u4 Z989 4),(R (R Z5469 u36 36) u100 100),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2080 u102 102),Z6691,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2878,(R Z7542 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4774 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1167,(R (R Z5773 u36 36) u100 100),Z1167,Z1167⟩,⟨(R u108 Z2280 108),(R Z7020 u118 118),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3082,Z7831,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5020 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1430,Z6144,Z1430,Z1430⟩,⟨(R Z2400 u102 102),Z7185,(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u63 Z3242 63)⟩,⟨⟨Z758,(R (R Z5273 u36 36) u100 100),Z758,Z758⟩,⟨Z1871,Z6420,Z1871,Z1871⟩,⟨Z2647,(R Z7316 u88 88),Z2647,Z2647⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3561,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z887 u2 2) u17 17),(R (R Z5335 u26 26) u90 90),(R (R Z887 u2 2) u17 17),(R (R Z887 u2 2) u17 17)⟩,⟨(R u38 (R u34 Z1935 34) 38),Z6507,(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,⟨(R Z2699 u100 100),(R Z7395 u118 118),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u15 Z308 15),Z3820,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1057,(R (R Z5525 u26 26) u90 90),Z1057,Z1057⟩,⟨Z2125,Z6909,Z2125,Z2125⟩,⟨(R u113 Z2943 113),Z7640,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z508 u90 90),(R (R Z4818 u26 26) u90 90),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R Z1206 u32 32),Z5890,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2331,(R Z7066 u118 118),Z2331,Z2331⟩,(R u63 Z3126 63)⟩,⟨⟨Z693,(R (R Z5107 u26 26) u90 90),Z693,Z693⟩,⟨Z1491,Z6212,Z1491,Z1491⟩,⟨(R Z2504 u128 128),(R (R Z7213 u88 88) u118 118),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3320⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3633,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z941 u17 17),(R (R Z5380 u36 36) u100 100),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2010,Z6600,Z2010,Z2010⟩,⟨(R u38 Z2769 38),Z7441,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u4 Z359 4),Z3863,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨Z1083,(R (R Z5561 u26 26) u90 90),Z1083,Z1083⟩,⟨(R u108 Z2165 108),(R Z6947 u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2994,(R Z7710 u118 118),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z555 79),Z4901,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1341,Z6068,Z1341,Z1341⟩,⟨(R u38 Z2357 38),Z7111,(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3177⟩,⟨⟨Z714,Z5186,Z714,Z714⟩,⟨Z1536,Z6272,Z1536,Z1536⟩,⟨(R u49 (R u34 Z2544 34) 49),Z7266,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3699,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u4 Z973 4),(R (R (R (R Z5421 u26 26) u36 36) u90 90) u100 100),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2040,Z6643,Z2040,Z2040⟩,⟨(R u127 Z2849 127),(R (R Z7510 u88 88) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4735,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1110,Z5590,Z1110,Z1110⟩,⟨(R u108 Z2219 108),Z6985,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3037 63),Z7805,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4974 u26 26) u90 90),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1394,Z6107,Z1394,Z1394⟩,⟨Z2380,Z7162,Z2380,Z2380⟩,(R (R Z3224 u118 118) u128 128)⟩,⟨⟨(R u15 Z741 15),(R (R Z5229 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1783,(R Z6375 u88 88),Z1783,Z1783⟩,⟨(R u49 Z2598 49),(R Z7292 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3465⟩⟩,⟨⟨⟨Z275,Z3758,Z275,Z275⟩,⟨Z1000,Z5500,Z1000,Z1000⟩,⟨Z2084,Z6700,Z2084,Z2084⟩,⟨Z2883,(R Z7548 u88 88),Z2883,Z2883⟩⟩,⟨⟨Z463,Z4781,Z463,Z463⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5778 u36 36) u100 100),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z7034 u118 118),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R Z3095 u44 44),(R Z7849 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5059 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1440,Z6159,Z1440,Z1440⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7189,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z763 15),Z5285,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1886,(R Z6443 u118 118),Z1886,Z1886⟩,⟨Z2665,Z7329,Z2665,Z2665⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨Z88,Z3578,Z88,Z88⟩,⟨Z903,(R (R Z5342 u36 36) u100 100),Z903,Z903⟩,⟨(R u38 (R u34 Z1941 34) 38),(R Z6528 u118 118),(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R u49 Z2707 49),(R Z7400 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3829,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1070 u81 81),(R (R Z5529 u26 26) u90 90),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z2133 u97 97),(R Z6915 u118 118),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u113 Z2953 113),Z7664,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z512,(R (R Z4822 u26 26) u90 90),Z512,Z512⟩,⟨Z1247,Z6032,Z1247,Z1247⟩,⟨Z2341,Z7081,Z2341,Z2341⟩,(R u63 Z3139 63)⟩,⟨⟨Z702,(R (R Z5111 u26 26) u90 90),Z702,Z702⟩,⟨(R Z1496 u95 95),(R Z6227 u118 118),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2518 49),Z7235,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u4 (R Z162 u2 2) 4),Z3641,(R u4 (R Z162 u2 2) 4),(R u4 (R Z162 u2 2) 4)⟩,⟨Z951,Z5398,Z951,Z951⟩,⟨Z2019,Z6608,Z2019,Z2019⟩,⟨(R u63 Z2811 63),(R Z7472 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u4 Z372 4),Z3873,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨Z1087,(R (R Z5568 u26 26) u90 90),Z1087,Z1087⟩,⟨Z2172,(R Z6955 u88 88),Z2172,Z2172⟩,⟨Z3008,(R Z7728 u118 118),Z3008,Z3008⟩⟩,⟨⟨Z565,(R (R Z4927 u36 36) u100 100),Z565,Z565⟩,⟨Z1366,Z6079,Z1366,Z1366⟩,⟨Z2361,(R Z7116 u118 118),Z2361,Z2361⟩,Z3195⟩,⟨⟨Z718,Z5201,Z718,Z718⟩,⟨(R Z1551 u90 90),(R Z6288 u118 118),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2548 49),Z7271,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3716,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z979,(R (R Z5426 u26 26) u90 90),Z979,Z979⟩,⟨Z2050,Z6652,Z2050,Z2050⟩,⟨Z2859,(R Z7519 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),Z4751,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z5762 u36 36) u100 100),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2229,Z7009,Z2229,Z2229⟩,⟨(R u127 Z3051 127),(R Z7815 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4981 u36 36) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1414,(R Z6116 u88 88),Z1414,Z1414⟩,⟨Z2387,Z7171,Z2387,Z2387⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z746 79),(R (R Z5234 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6388 u88 88),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u113 Z2623 113),(R Z7305 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3491⟩⟩,⟨⟨⟨Z285,Z3762,Z285,Z285⟩,⟨(R (R Z1019 u68 68) u88 88),Z5507,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R Z2104 u33 33),(R Z6711 u118 118),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R (R Z2906 u118 118) u128 128),(R Z7553 u88 88),(R (R Z2906 u118 118) u128 128),(R (R Z2906 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z483 u2 2) u26 26),Z4786,(R (R Z483 u2 2) u26 26),(R (R Z483 u2 2) u26 26)⟩,⟨Z1183,(R (R Z5787 u36 36) u100 100),Z1183,Z1183⟩,⟨(R u108 (R Z2293 u100 100) 108),Z7038,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,(R u108 Z3100 108)⟩,⟨⟨(R u79 Z660 79),(R (R Z5074 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1466,Z6172,Z1466,Z1466⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7199,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z786 79),(R (R Z5313 u26 26) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6460,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨Z2678,Z7350,Z2678,Z2678⟩,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3546,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z791 79),Z5325,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1927 38),Z6483,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2688,Z7374,Z2688,Z2688⟩⟩,⟨⟨(R Z296 u102 102),Z3771,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1025,(R (R Z5515 u26 26) u90 90),Z1025,Z1025⟩,⟨Z2110,(R Z6899 u118 118),Z2110,Z2110⟩,⟨Z2912,(R (R Z7562 u88 88) u118 118),Z2912,Z2912⟩⟩,⟨⟨Z492,Z4798,Z492,Z492⟩,⟨Z1192,Z5830,Z1192,Z1192⟩,⟨Z2318,Z7049,Z2318,Z2318⟩,(R u108 Z3111 108)⟩,⟨⟨Z683,(R (R Z5088 u26 26) u90 90),Z683,Z683⟩,⟨Z1478,Z6199,Z1478,Z1478⟩,⟨(R Z2477 u44 44),(R Z7204 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u63 Z3267 63)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z914 u81 81) u90 90),Z5360,(R (R Z914 u81 81) u90 90),(R (R Z914 u81 81) u90 90)⟩,⟨Z1978,Z6580,Z1978,Z1978⟩,⟨(R u113 Z2744 113),(R Z7408 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3847,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1076,(R (R (R (R Z5546 u26 26) u36 36) u90 90) u100 100),Z1076,Z1076⟩,⟨(R u34 Z2144 34),Z6925,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2965,Z7682,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4861 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1273,(R Z6048 u88 88),Z1273,Z1273⟩,⟨Z2347,(R Z7089 u88 88),Z2347,Z2347⟩,(R u127 Z3154 127)⟩,⟨⟨Z707,(R (R Z5152 u36 36) u100 100),Z707,Z707⟩,⟨Z1509,Z6244,Z1509,Z1509⟩,⟨(R u113 Z2530 113),Z7245,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3357⟩⟩,⟨⟨⟨Z194,Z3651,Z194,Z194⟩,⟨Z963,Z5411,Z963,Z963⟩,⟨Z2029,(R Z6623 u118 118),Z2029,Z2029⟩,⟨Z2829,(R Z7498 u88 88),Z2829,Z2829⟩⟩,⟨⟨(R Z401 u68 68),Z3879,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1092,(R (R Z5576 u26 26) u90 90),Z1092,Z1092⟩,⟨(R Z2187 u98 98),(R Z6969 u118 118),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z3016 u90 90),(R Z7780 u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u4 Z582 4),(R (R Z4956 u36 36) u100 100),(R u4 Z582 4),(R u4 Z582 4)⟩,⟨Z1375,Z6092,Z1375,Z1375⟩,⟨(R u38 Z2366 38),Z7149,(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3200⟩,⟨⟨Z723,(R (R Z5212 u36 36) u100 100),Z723,Z723⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),Z6339,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u113 Z2571 113),Z7279,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3452⟩⟩,⟨⟨⟨Z249,Z3733,Z249,Z249⟩,⟨Z985,(R (R Z5466 u36 36) u100 100),Z985,Z985⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6668 u118 118),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2874,(R Z7536 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z447 65),Z4768,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1153,(R (R Z5770 u36 36) u100 100),Z1153,Z1153⟩,⟨(R u108 Z2274 108),Z7016,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3063 127),(R Z7828 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z5017 u36 36) u100 100),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u96 Z1427 96),Z6139,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2397,Z7177,Z2397,Z2397⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z753 79),(R (R Z5270 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6399 u88 88),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u113 Z2635 113),(R Z7312 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3557,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R (R (R (R Z5330 u26 26) u36 36) u90 90) u100 100),Z864,Z864⟩,⟨(R u38 Z1932 38),Z6499,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2696 u100 100),Z7382,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z300,Z3794,Z300,Z300⟩,⟨Z1051,(R (R Z5520 u26 26) u90 90),Z1051,Z1051⟩,⟨Z2116,(R Z6903 u88 88),Z2116,Z2116⟩,⟨(R u49 Z2930 49),(R (R Z7566 u88 88) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z503,(R (R Z4813 u26 26) u90 90),Z503,Z503⟩,⟨Z1201,Z5867,Z1201,Z1201⟩,⟨Z2328,(R Z7054 u88 88),Z2328,Z2328⟩,(R Z3119 u128 128)⟩,⟨⟨Z690,(R (R Z5102 u26 26) u90 90),Z690,Z690⟩,⟨Z1482,Z6207,Z1482,Z1482⟩,⟨(R u108 Z2493 108),(R Z7209 u88 88),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z924,(R (R Z5377 u36 36) u100 100),Z924,Z924⟩,⟨Z2006,(R Z6595 u118 118),Z2006,Z2006⟩,⟨(R u38 Z2765 38),(R Z7432 u118 118),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u79 Z346 79),Z3859,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1080,(R (R (R (R Z5550 u26 26) u36 36) u90 90) u100 100),Z1080,Z1080⟩,⟨(R u34 Z2154 34),Z6934,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R Z2990 u26 26),Z7698,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4865 u36 36) u100 100),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6056,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2352,(R Z7094 u88 88),Z2352,Z2352⟩,(R u127 Z3165 127)⟩,⟨⟨Z711,Z5174,Z711,Z711⟩,⟨(R u96 Z1529 96),Z6264,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2541,(R Z7263 u118 118),Z2541,Z2541⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3686,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z967 u81 81),Z5417,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u38 Z2034 38),Z6631,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z2841 127),(R Z7505 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z406,Z3883,Z406,Z406⟩,⟨Z1096,(R (R Z5581 u26 26) u90 90),Z1096,Z1096⟩,⟨(R Z2214 u44 44),Z6979,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3023 63),Z7799,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4971 u26 26) u90 90),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1390 u95 95),Z6100,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2375,Z7157,Z2375,Z2375⟩,Z3210⟩,⟨⟨(R u15 Z734 15),(R (R (R (R Z5225 u26 26) u36 36) u90 90) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R Z6368 u88 88),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨(R u49 Z2595 49),Z7289,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u38 Z263 38),Z3741,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u4 Z990 4),(R (R Z5470 u36 36) u100 100),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2081 u100 100),(R Z6695 u118 118),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2879,(R Z7543 u88 88),Z2879,Z2879⟩⟩,⟨⟨Z455,Z4776,Z455,Z455⟩,⟨Z1168,(R (R Z5774 u36 36) u100 100),Z1168,Z1168⟩,⟨(R u108 Z2281 108),Z7021,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3086,(R Z7838 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z646 79),Z5031,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u96 Z1437 96),Z6147,(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨Z2401,(R Z7186 u118 118),Z2401,Z2401⟩,(R u63 Z3244 63)⟩,⟨⟨(R u15 Z759 15),(R (R Z5274 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1873 38),Z6423,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2652,(R Z7317 u88 88),Z2652,Z2652⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3572,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z888 u2 2) u17 17) u26 26),(R (R Z5336 u26 26) u90 90),(R (R (R Z888 u2 2) u17 17) u26 26),(R (R (R Z888 u2 2) u17 17) u26 26)⟩,⟨(R u38 (R u34 Z1936 34) 38),Z6519,(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,⟨Z2700,Z7396,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z309 15),Z3823,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1058,(R (R Z5526 u26 26) u90 90),Z1058,Z1058⟩,⟨Z2128,Z6910,Z2128,Z2128⟩,⟨(R u113 Z2946 113),(R Z7641 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4819 u26 26) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1207 u32 32),(R Z5898 u88 88),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2338,Z7067,Z2338,Z2338⟩,(R u63 Z3127 63)⟩,⟨⟨Z694,(R (R Z5108 u26 26) u90 90),Z694,Z694⟩,⟨Z1493,Z6219,Z1493,Z1493⟩,⟨(R u49 Z2509 49),(R Z7214 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3323⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3635,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z948,(R (R Z5381 u36 36) u100 100),Z948,Z948⟩,⟨Z2013,Z6603,Z2013,Z2013⟩,⟨(R u38 Z2773 38),(R Z7442 u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u4 Z365 4),Z3864,(R u4 Z365 4),(R u4 Z365 4)⟩,⟨Z1084,(R (R Z5562 u26 26) u90 90),Z1084,Z1084⟩,⟨(R u108 Z2166 108),(R Z6948 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2997,Z7715,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4907 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1343,Z6071,Z1343,Z1343⟩,⟨Z2358,Z7112,Z2358,Z2358⟩,Z3182⟩,⟨⟨Z715,Z5193,Z715,Z715⟩,⟨(R u96 Z1540 96),Z6280,(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u49 Z2545 49),Z7268,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3703,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u4 Z976 4),(R (R Z5423 u26 26) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u38 Z2044 38),(R Z6647 u118 118),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z2850 127),(R Z7514 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4737 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1119,(R (R Z5611 u36 36) u100 100),Z1119,Z1119⟩,⟨(R u108 Z2223 108),Z6989,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3045 127),Z7812,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4975 u26 26) u90 90),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1402,Z6108,Z1402,Z1402⟩,⟨Z2381,Z7167,Z2381,Z2381⟩,(R (R Z3225 u118 118) u128 128)⟩,⟨⟨(R u79 Z742 79),(R (R Z5230 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z6379 u88 88),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u49 Z2610 49),(R Z7293 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3467⟩⟩,⟨⟨⟨Z276,Z3759,Z276,Z276⟩,⟨Z1005,Z5502,Z1005,Z1005⟩,⟨Z2086,(R Z6703 u118 118),Z2086,Z2086⟩,⟨Z2884,(R Z7549 u88 88),Z2884,Z2884⟩⟩,⟨⟨Z472,Z4783,Z472,Z472⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5779 u36 36) u100 100),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u108 (R Z2290 u100 100) 108),Z7035,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R Z3096 u44 44),Z7850,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z657 79),Z5060,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1444 u90 90),(R Z6163 u118 118),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7191,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z765 15),Z5288,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1911,(R Z6444 u118 118),Z1911,Z1911⟩,⟨(R Z2668 u36 36),(R Z7330 u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3579,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z906,Z5345,Z906,Z906⟩,⟨(R u38 (R u34 Z1942 34) 38),Z6571,(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨(R u49 Z2719 49),(R Z7402 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3830,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1071 u81 81),(R (R Z5531 u26 26) u90 90),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R Z2134 u97 97),Z6916,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u113 Z2955 113),(R Z7665 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4823 u26 26) u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1248,Z6035,Z1248,Z1248⟩,⟨Z2342,(R Z7083 u88 88),Z2342,Z2342⟩,(R u63 Z3140 63)⟩,⟨⟨Z703,(R (R Z5112 u26 26) u90 90),Z703,Z703⟩,⟨(R Z1497 u95 95),(R Z6228 u118 118),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7236 u118 118),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3328⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u2 2) 4) u36 36),Z3642,(R (R u4 (R Z163 u2 2) 4) u36 36),(R (R u4 (R Z163 u2 2) 4) u36 36)⟩,⟨Z952,Z5400,Z952,Z952⟩,⟨Z2024,Z6615,Z2024,Z2024⟩,⟨(R u63 Z2814 63),(R Z7484 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z377,Z3874,Z377,Z377⟩,⟨Z1088,(R (R Z5569 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u108 Z2174 108),(R Z6956 u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3012,(R Z7730 u118 118),Z3012,Z3012⟩⟩,⟨⟨(R u4 Z567 4),(R (R Z4938 u26 26) u90 90),(R u4 Z567 4),(R u4 Z567 4)⟩,⟨Z1367,Z6080,Z1367,Z1367⟩,⟨(R u38 Z2362 38),Z7117,(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3196⟩,⟨⟨Z719,Z5205,Z719,Z719⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6291,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z7274,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3718,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u4 Z980 4),(R (R Z5427 u26 26) u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2064,Z6659,Z2064,Z2064⟩,⟨Z2860,(R (R Z7520 u88 88) u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z437 65),Z4752,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z5764 u36 36) u100 100),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2241,Z7012,Z2241,Z2241⟩,⟨(R u127 Z3056 127),Z7816,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5013 u36 36) u100 100),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1415 u26 26) u32 32),Z6119,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2390,(R Z7172 u118 118),Z2390,Z2390⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z747 79),Z5235,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,(R Z6391 u88 88),Z1808,Z1808⟩,⟨(R u113 Z2624 113),(R Z7307 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3493⟩⟩,⟨⟨⟨Z287,Z3763,Z287,Z287⟩,⟨(R Z1020 u68 68),(R (R Z5509 u26 26) u90 90),(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨(R Z2105 u33 33),(R Z6712 u118 118),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R (R (R Z2907 u88 88) u118 118) u128 128),(R Z7554 u88 88),(R (R (R Z2907 u88 88) u118 118) u128 128),(R (R (R Z2907 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z484 u2 2) u26 26),Z4787,(R (R Z484 u2 2) u26 26),(R (R Z484 u2 2) u26 26)⟩,⟨Z1185,Z5818,Z1185,Z1185⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z7039 u88 88),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,Z3101⟩,⟨⟨Z669,Z5075,Z669,Z669⟩,⟨Z1468,(R Z6180 u88 88),Z1468,Z1468⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7200 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z5314,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6467,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨Z2680,(R Z7351 u118 118),Z2680,Z2680⟩,Z3538⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33992 ok33992)
