import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s33801 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309873) (lf 828755793683021866) (lf 57349)) (node (lf 1826977) (lf 7895990169053459496976) (lf 1826977) (lf 1826977)) (node (lf 1630403) (lf 1004384089891045384) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 7674584199774221926408) (lf 16577781927) (lf 16577781927))) (node (node (lf 92918464454789) (lf 3539297) (lf 7674674294856513683506) (lf 92918464454789)) (node (lf 101716168335525) (lf 1135012667535654936) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912858300615) (lf 1004423673115541524) (lf 114912858300615) (lf 114912858300615)) (node (lf 70926084186217) (lf 801717702841729036) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 44532435656713) (lf 119857706909720) (lf 114356189265988) (lf 44532435656713)) (node (lf 4094107699) (lf 1008901985317683246) (lf 4094107699) (lf 4094107699)) (node (lf 103366625961301253300994070) (lf 105014769811498) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389615731) (lf 7674647256766074994708) (lf 8389615731) (lf 8389615731))) (node (node (lf 84628054252200188107210772) (lf 1080963977066709046) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 32439015923739) (lf 123159932829786) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843423) (lf 114362027737156) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 8707691955289546227748) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3506497) (lf 936842186350690346) (lf 1335435)) (node (lf 2214797329) (lf 9298086833846011674640) (lf 2214797329) (lf 2214797329)) (node (lf 15503909063) (lf 122604674023432) (lf 15503909063) (lf 15503909063)) (node (lf 8255266891) (lf 801715505026449416) (lf 8255266891) (lf 8255266891))) (node (node (lf 13624254603) (lf 3342701) (lf 97863514914866) (lf 13624254603)) (node (lf 129204361715851) (lf 981877088213221404) (lf 129204361715851) (lf 129204361715851)) (node (lf 1513271053890756686) (lf 105014366863396) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1990771) (lf 846753702739410956) (lf 1990771) (lf 1990771))) (node (node (lf 936836693155233928) (lf 1376419) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 303125) (lf 1117010366607327318) (lf 303125) (lf 303125)) (node (lf 1794139) (lf 122609640030256) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 846758100785922068) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627475) (lf 1117005968225271886) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 8855301942174068244526) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876645) (lf 1004418178912763974) (lf 876645) (lf 876645)) (node (lf 3244301) (lf 8707755005684329529380) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3244363) (lf 846777889042399280) (lf 9463472261)) (node (lf 352291) (lf 1134992876326060056) (lf 352291) (lf 352291)) (node (lf 15772278987) (lf 860290892316508172) (lf 15772278987) (lf 15772278987)) (node (lf 13429788193594314408036) (lf 1062924286098440200) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537246859) (lf 3187075) (lf 8707773031077955321912) (lf 10537246859)) (node (lf 131403384971431) (lf 8855220867485170778140) (lf 131403384971431) (lf 131403384971431)) (node (lf 16175079633) (lf 1062972118612672548) (lf 16175079633) (lf 16175079633)) (node (lf 1675407239156744292) (lf 6567779561946705330196) (lf 1675407239156744292) (lf 1675407239156744292))) (node (node (lf 7748434236364146507923) (lf 12483584058) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 138550143057966) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 122607492595762) (lf 1810525) (lf 1810525)) (node (lf 139105000063164) (lf 8707610890496253411364) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 85837127663781805736280076) (lf 819734300642705424) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139101174472891) (lf 9150449853951027707962) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892547) (lf 122609640210514) (lf 1892547) (lf 1892547)) (node (lf 3473693) (lf 936839987327270950) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355786375) (lf 3539287) (lf 114354578554928) (lf 13355786375)) (node (lf 56628003266567) (lf 16107044888) (lf 56628003266567) (lf 56628003266567)) (node (lf 15906513037) (lf 860278798225293332) (lf 15906513037) (lf 15906513037)) (node (lf 7584210991) (lf 738667307924226060) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892722831) (lf 9664225296) (lf 1062952873400762428) (lf 13892722831)) (node (lf 1466419) (lf 9150593952646429409308) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 122606687420454) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 6936741465019331723284) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691175955) (lf 15033172035) (lf 3691175955) (lf 3691175955)) (node (lf 4362543129) (lf 117660629778496) (lf 4362543129) (lf 4362543129)) (node (lf 139103053766813) (lf 122607895380024) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023615) (lf 90166933192740) (lf 2023615) (lf 2023615))) (node (node (lf 121508719730837) (lf 927833891879370768) (lf 121508719730837) (lf 121508719730837)) (node (lf 1581121) (lf 8265123247394833252438) (lf 1581121) (lf 1581121)) (node (lf 827429) (lf 6789032397843495747592) (lf 827429) (lf 827429)) (node (lf 3211559) (lf 846767996390572070) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 90119) (lf 3424567) (lf 936842186350526506) (lf 90119)) (node (lf 1826971) (lf 9297942718657935556624) (lf 1826971) (lf 1826971)) (node (lf 178125514752004) (lf 1004393985495842824) (lf 178125514752004) (lf 178125514752004)) (node (lf 66528037642341) (lf 747672308155727880) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 756683911430455428) (lf 3309923) (lf 846774591044419634) (lf 756683911430455428)) (node (lf 828755251310133384) (lf 1080981565829988376) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131405666967695) (lf 1062972117538930708) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722499121) (lf 936825693676109836) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 82209907356971112272592904) (lf 136352529055768) (lf 120953259130948) (lf 82209907356971112272592904)) (node (lf 4094058517) (lf 963870387090407478) (lf 4094058517) (lf 4094058517)) (node (lf 118211661586583) (lf 101159298072624) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255332411) (lf 6936804515414115024916) (lf 8255332411) (lf 8255332411))) (node (node (lf 1269787) (lf 1008908582051905594) (lf 1269787) (lf 1269787)) (node (lf 94902964506261946789871642) (lf 131956428636256) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1843297) (lf 6376063044) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 7674692301558441803812) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 936842187961401386) (lf 7158066364012550996100)) (node (lf 6509830161) (lf 9150566924451595370512) (lf 6509830161) (lf 6509830161)) (node (lf 1704134) (lf 1004384090159480844) (lf 1704134) (lf 1704134)) (node (lf 15906726091) (lf 828737104132898824) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 3457393) (lf 8707709980683172020280) (lf 13624500363)) (node (lf 1053944578863022218) (lf 95667980976156) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1712335) (lf 909832139095752740) (lf 1712335) (lf 1712335)) (node (lf 8255332403) (lf 76971720081420) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422724115) (lf 100066833752118) (lf 3422724115) (lf 3422724115)) (node (lf 31339772698647) (lf 1080987067146436704) (lf 31339772698647) (lf 31339772698647)) (node (lf 50033349713947) (lf 6980100144) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732019293) (lf 1062930883168206868) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14698373275) (lf 1117010363385823267) (lf 14698373275) (lf 14698373275)) (node (lf 1548349) (lf 8265105211006091182126) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 1004418179181199434) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 936838888352776228) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074117765) (lf 3440975) (lf 936849882931986480) (lf 11074117765)) (node (lf 1400995) (lf 117659019165720) (lf 1400995) (lf 1400995)) (node (lf 15772246155) (lf 1004411577950584844) (lf 15772246155) (lf 15772246155)) (node (lf 1639378441600868452) (lf 8707800026287440527368) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 10537246853) (lf 3391869) (lf 945857082723811384) (lf 10537246853)) (node (lf 1071961176664260774) (lf 8855274910680699322396) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16174948497) (lf 860285396503117862) (lf 16174948497) (lf 16174948497)) (node (lf 8121147447) (lf 7674584206371291693076) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946361877) (lf 12885450816) (lf 1946361877) (lf 1946361877)) (node (lf 7010591510958326464662) (lf 117659958689846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 1062972119552196658) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056891) (lf 7674611236765148987428) (lf 1056891) (lf 1056891))) (node (node (lf 121506572230805) (lf 1008885487810838544) (lf 121506572230805) (lf 121506572230805)) (node (lf 138551351550138) (lf 8855401031261475225664) (lf 138551351550138) (lf 138551351550138)) (node (lf 1990851) (lf 12818645080) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 1062940778772693030) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 129749620391984) (lf 13355901063)) (node (lf 88859811120685952352403462) (lf 927837185984806936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129756332376204) (lf 105013292957716) (lf 129756332376204) (lf 129756332376204)) (node (lf 16175194319) (lf 738667310608580620) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706439) (lf 1008895936393117712) (lf 8707800054874742849596) (lf 13892706439)) (node (lf 32439284424723) (lf 12215189558) (lf 32439284424723) (lf 32439284424723)) (node (lf 14832787605) (lf 860285396771553322) (lf 14832787605) (lf 14832787605)) (node (lf 8658034793) (lf 846758097833033748) (lf 8658034793) (lf 8658034793))) (node (node (lf 14429642899) (lf 16643981347) (lf 14429642899) (lf 14429642899)) (node (lf 106115288719529) (lf 136352327729216) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980386013) (lf 1004411581171810364) (lf 16980386013) (lf 16980386013)) (node (lf 8658067577) (lf 801730898189238308) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117414157133615939724) (lf 95667175669776) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96718788228421268288241696) (lf 9150666042126304673878) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 8707493781512778776584) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 91265371242534) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 801734196724121642) (lf 1138821)) (node (lf 1564815) (lf 9150422809263519252496) (lf 1564815) (lf 1564815)) (node (lf 1630279) (lf 1004400582565707784) (lf 1630279) (lf 1630279)) (node (lf 1621361843598311524) (lf 765686710423339016) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 2885787659) (lf 3260777) (lf 846774593460338738) (lf 2885787659)) (node (lf 101166412497032) (lf 1135026961187029016) (lf 101166412497032) (lf 101166412497032)) (node (lf 8781650092566125297806) (lf 105014366699556) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991998988336) (lf 801717706465624076) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 114908697059469) (lf 10469531676) (lf 111057654448202) (lf 114908697059469)) (node (lf 417813) (lf 963875884648546368) (lf 417813) (lf 417813)) (node (lf 1108007568553853078) (lf 105015977410608) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599027) (lf 7674674278363839266836) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644179) (lf 963875884313002048) (lf 3959644179) (lf 3959644179)) (node (lf 103916399648939) (lf 138554572243056) (lf 103916399648939) (lf 103916399648939)) (node (lf 106390194929471084095537184) (lf 6979878975) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3350935) (lf 8707709969688055742500) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 846774590507466800) (lf 2483101701)) (node (lf 15100813469) (lf 9150666003643397701648) (lf 15100813469) (lf 15100813469)) (node (lf 1704072) (lf 1004393985764278284) (lf 1704072) (lf 1704072)) (node (lf 16846250187) (lf 7453331357280361742344) (lf 16846250187) (lf 16846250187))) (node (node (lf 15944059559941) (lf 3277173) (lf 101160975892536) (lf 15944059559941)) (node (lf 26941189349391) (lf 113260167282716) (lf 26941189349391) (lf 26941189349391)) (node (lf 15101206735) (lf 105014367027236) (lf 15101206735) (lf 15101206735)) (node (lf 16846315699) (lf 891789697939456012) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 117659019796566) (lf 10403094675) (lf 10403094675)) (node (lf 65424633159703) (lf 100067235512366) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733439179) (lf 860288695843356722) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389500989) (lf 990873288056700948) (lf 8389500989) (lf 8389500989))) (node (node (lf 51129237069837) (lf 1117015863829921888) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094124061) (lf 8855446057362144362542) (lf 4094124061) (lf 4094124061)) (node (lf 106994141370981130044981282) (lf 1062972121162809418) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375385) (lf 90166933520420) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617319431) (lf 3211601) (lf 1062950674377408560) (lf 2617319431)) (node (lf 125905424130181) (lf 11677319192) (lf 125905424130181) (lf 125905424130181)) (node (lf 14832771275) (lf 122604942458892) (lf 14832771275) (lf 14832771275)) (node (lf 139104396091621) (lf 8707854069482969071624) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301739535) (lf 3383707) (lf 1062950674377670712) (lf 5301739535)) (node (lf 35737416622097) (lf 9150449837458353291292) (lf 35737416622097) (lf 35737416622097)) (node (lf 12470512453668972421186) (lf 860290894061338662) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130803) (lf 747678905225494548) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537312403) (lf 13826023502) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 136351656640566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305051) (lf 891817741928415288) (lf 15101305051) (lf 15101305051)) (node (lf 974959) (lf 828752495148138532) (lf 974959) (lf 974959))) (node (node (lf 88521223348365) (lf 85771570872336) (lf 88521223348365) (lf 88521223348365)) (node (lf 532543) (lf 9298276011418640646208) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 129749620613208) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 8707664934791293583398) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13745036271621) (lf 3277149) (lf 114355115524144) (lf 13745036271621)) (node (lf 100616656707719) (lf 1080959575597105176) (lf 100616656707719) (lf 100616656707719)) (node (lf 1695823) (lf 105013293121556) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 747674507178983436) (lf 16040911055) (lf 16040911055))) (node (node (lf 9346855575561) (lf 1335320) (lf 990895279094595644) (lf 9346855575561)) (node (lf 133603213631667) (lf 14362673238) (lf 133603213631667) (lf 133603213631667)) (node (lf 1720468) (lf 1004406082405629994) (lf 1720468) (lf 1720468)) (node (lf 66527500640313) (lf 945837291111579668) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 963870385950048390) (lf 16912449571) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105565532897448) (lf 131955220676686) (lf 105565532897448) (lf 105565532897448)) (node (lf 1810589) (lf 1004423675799896124) (lf 1810589) (lf 1810589)) (node (lf 8658034801) (lf 801730900605157412) (lf 8658034801) (lf 8658034801))) (node (node (lf 221207) (lf 113259361976336) (lf 221207) (lf 221207)) (node (lf 869299194305118368) (lf 9150666047623862812768) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047274535) (lf 6936642379230459625480) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 8707773021182350671910) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 8707691958588081111082) (lf 1138823)) (node (lf 2214830105) (lf 9150449830861283524624) (lf 2214830105) (lf 2214830105)) (node (lf 12027736550504384708614) (lf 105012487815176) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449976939) (lf 74771354484744) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033517067) (lf 3195245) (lf 97863514751026) (lf 5033517067)) (node (lf 10994736881380117200906) (lf 1117024657037197336) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62128917192783) (lf 860288694903832612) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175186156) (lf 8707691942095406694412) (lf 16175186156) (lf 16175186156))) (node (node (lf 720655664502898824) (lf 1080953531236483100) (lf 129749620686936) (lf 720655664502898824)) (node (lf 466965) (lf 1008919577503727694) (lf 466965) (lf 466965)) (node (lf 66526426882073) (lf 14965833776) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846315739) (lf 846758098370002964) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361555) (lf 981897979403911246) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393259) (lf 9150404811357684154414) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709958095008) (lf 129755190755396) (lf 123709958095008) (lf 123709958095008)) (node (lf 3293449) (lf 90165859614756) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 97862440861744) (lf 4630618117)) (node (lf 1008911880453062800) (lf 783712100156669976) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12175256455500754599946) (lf 122604942131212) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941613) (lf 8707709954294892953608) (lf 1941613) (lf 1941613))) (node (node (lf 1206980094170578948) (lf 3424633) (lf 891813887195267128) (lf 1206980094170578948)) (node (lf 61026049810471) (lf 131951865233436) (lf 61026049810471) (lf 61026049810471)) (node (lf 132505178595473) (lf 105014367158308) (lf 132505178595473) (lf 132505178595473)) (node (lf 1024115) (lf 76972793987084) (lf 1024115) (lf 1024115))) (node (node (lf 14161207443) (lf 11678277678) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 117659421818926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 122607492431922) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067180253) (lf 6567788577942053109796) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51131384569869) (lf 702640708586242064) (lf 51131384569869) (lf 51131384569869)) (node (lf 8389140541) (lf 8855301946572114755638) (lf 8389140541) (lf 8389140541)) (node (lf 1876163) (lf 122609505992784) (lf 1876163) (lf 1876163)) (node (lf 3490073) (lf 765703200681836582) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4765048839) (lf 3277139) (lf 103361072824368) (lf 4765048839)) (node (lf 1026913085091496068) (lf 13825064984) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14832722061) (lf 1062954524816015372) (lf 14832722061) (lf 14832722061)) (node (lf 1135039063399416036) (lf 6936642381429482881036) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301985295) (lf 3506559) (lf 909830483788464188) (lf 5301985295)) (node (lf 1369129474381430800) (lf 9150512887853136592924) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14698602707) (lf 1004418176765280294) (lf 14698602707) (lf 14698602707)) (node (lf 16577880279) (lf 747678907909849108) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677910035) (lf 14631067738) (lf 1677910035) (lf 1677910035)) (node (lf 8120639543) (lf 131953878499386) (lf 8120639543) (lf 8120639543)) (node (lf 16980353243) (lf 1004418177973239864) (lf 16980353243) (lf 16980353243)) (node (lf 2056415) (lf 909817289648767012) (lf 2056415) (lf 2056415))) (node (node (lf 121506840682637) (lf 9150287701274697891856) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581247) (lf 9150593980134220103758) (lf 1581247) (lf 1581247)) (node (lf 893029) (lf 1062972122370768988) (lf 893029) (lf 893029)) (node (lf 3260709) (lf 846767993974652966) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1188963496839159812) (lf 3440993) (lf 129749620555824) (lf 1188963496839159812)) (node (lf 6715398561535624495238) (lf 1116992771199516696) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644900102929465414) (lf 1004417076045676564) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1974385) (lf 747674510937079820) (lf 1974385) (lf 1974385))) (node (node (lf 18143082815497) (lf 105564055535640) (lf 111056580591684) (lf 18143082815497)) (node (lf 1089973376620322978) (lf 16644374648) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 48934106587207) (lf 1004411579963850794) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712122552) (lf 1062930883168043028) (lf 16712122552) (lf 16712122552))) (node (node (lf 48929945329673) (lf 864791194952532022) (lf 48929945329673) (lf 48929945329673)) (node (lf 1116998273120780456) (lf 123159664394326) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 794719) (lf 108864469516356) (lf 794719) (lf 794719)) (node (lf 8657969217) (lf 7305739405685070168100) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319067) (lf 131951059927056) (lf 1319067) (lf 1319067)) (node (lf 565315) (lf 122605479125012) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 738665108900970504) (lf 6912794663) (lf 6912794663)) (node (lf 3522863) (lf 1062940778773020710) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 90117) (lf 3326257) (lf 846770192460939306) (lf 90117)) (node (lf 1269911) (lf 8264925050528321617936) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 860277697908342792) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 738665111585325064) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731907717) (lf 3162467) (lf 828760193877082162) (lf 9731907717)) (node (lf 92919941079177) (lf 1008919572671741976) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405666967755) (lf 105013293416468) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722695761) (lf 828739301008605196) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44533509398537) (lf 123156241842200) (lf 1062963868517138500) (lf 44533509398537)) (node (lf 3825623077) (lf 1080959579355742254) (lf 3825623077) (lf 3825623077)) (node (lf 103367511432038939215151126) (lf 1062954526829281322) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615707) (lf 801722103438393364) (lf 8389615707) (lf 8389615707))) (node (node (lf 84628054252196339615170568) (lf 1116992774085738550) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 67623924949035) (lf 131956025983066) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827035) (lf 114355585286212) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 846766894463025188) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 3522881) (lf 93464394498090) (lf 1597579)) (node (lf 4362346521) (lf 8265105194513416765456) (lf 4362346521) (lf 4362346521)) (node (lf 14430036103) (lf 105012488110088) (lf 14430036103) (lf 14430036103)) (node (lf 7181262891) (lf 801715507442368520) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 3285391) (lf 1062947375842918450) (lf 11476787339)) (node (lf 837765199679471754) (lf 1008898685977493532) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1513262256791076880) (lf 122606552907812) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1007731) (lf 8707709956493916209164) (lf 1007731) (lf 1007731))) (node (node (lf 936836693155217544) (lf 1376323) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11363464596172407341076) (lf 1135024765116842070) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 51133398278219) (lf 6376063024) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 8707709960891962720276) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111123) (lf 1135020366734786638) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 9150449847353957941294) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 122608834773062) (lf 876647) (lf 876647)) (node (lf 3293453) (lf 7674755351953225105444) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000343173) (lf 3293515) (lf 101159633616944) (lf 10000343173)) (node (lf 417827) (lf 1376280) (lf 417827) (lf 417827)) (node (lf 13893197963) (lf 1004406080392364044) (lf 13893197963) (lf 13893197963)) (node (lf 1639371844329750628) (lf 909801898499457032) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 86321394720901) (lf 3219847) (lf 936849883469054008) (lf 86321394720901)) (node (lf 131403384971407) (lf 9150368772665060474908) (lf 131403384971407) (lf 131403384971407)) (node (lf 15101206673) (lf 1004396186532397094) (lf 15101206673) (lf 15101206673)) (node (lf 2023543) (lf 6789140490831622602772) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 13087752250) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 102266795671606) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057755) (lf 1004423675128807474) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104999932092) (lf 765702099828031524) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 85837127663781805736230924) (lf 864770297587499024) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100906021021) (lf 9298023806540972556346) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892515) (lf 1062972121699680338) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 91265371078694) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3211609) (lf 5906137136) (lf 11208351879)) (node (lf 10847144912193109418018) (lf 16643981336) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15906611341) (lf 1004393986301149204) (lf 15906611341) (lf 15906611341)) (node (lf 7449731119) (lf 6936714439023520940044) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222795) (lf 13087408144) (lf 8707755018878469062716) (lf 11745222795)) (node (lf 3959873587) (lf 9150666010240467468316) (lf 3959873587) (lf 3959873587)) (node (lf 133605361377491) (lf 1062954526560845862) (lf 133605361377491) (lf 133605361377491)) (node (lf 9150697582724241866934) (lf 765693306419363860) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691175943) (lf 15033983072) (lf 3691175943) (lf 3691175943)) (node (lf 8120705081) (lf 119859653066816) (lf 8120705081) (lf 8120705081)) (node (lf 1843421) (lf 1062972119954849848) (lf 1843421) (lf 1843421)) (node (lf 1958111) (lf 1062939679261065252) (lf 1958111) (lf 1958111))) (node (node (lf 121508719730829) (lf 1008898685172187152) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738222010417) (lf 9150566962934502342742) (lf 35738222010417) (lf 35738222010417)) (node (lf 6778560549) (lf 6936606350433440595976) (lf 6778560549) (lf 6778560549)) (node (lf 3227943) (lf 8707709970787567370278) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155655) (lf 3506487) (lf 93464394334250) (lf 155655)) (node (lf 1237135) (lf 7084369458605781860368) (lf 1237135) (lf 1237135)) (node (lf 1459221259480481796) (lf 860280996443275272) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196226605860044900) (lf 6936723444023752441864) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1138699) (lf 3178857) (lf 7674692309255023198258) (lf 1138699)) (node (lf 101166412513444) (lf 1135024762163740696) (lf 101166412513444) (lf 101166412513444)) (node (lf 113813078204559) (lf 860278799299035172) (lf 113813078204559) (lf 113813078204559)) (node (lf 70926084153393) (lf 76971719917580) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 82209907429036952849072140) (lf 138549404860440) (lf 1062970465587003460) (lf 82209907429036952849072140)) (node (lf 499763) (lf 1080963977402253366) (lf 499763) (lf 499763)) (node (lf 1108007568553951430) (lf 105015708942384) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255266875) (lf 828743699860488212) (lf 8255266875) (lf 8255266875))) (node (node (lf 1946378259) (lf 1080966176089964602) (lf 1946378259) (lf 1946378259)) (node (lf 94905178124558541550665770) (lf 136354475212896) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555800657) (lf 14965997636) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293443) (lf 846766895805202468) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3227973) (lf 8707800044979138199594) (lf 1089541)) (node (lf 6510092321) (lf 8855446040869469945872) (lf 6510092321) (lf 6510092321)) (node (lf 13960265864) (lf 860277698176778252) (lf 13960265864) (lf 13960265864)) (node (lf 15906726059) (lf 828737105206640648) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 891813885987291192) (lf 7453250302387237781643)) (node (lf 8633913991695749628042) (lf 100066027552796) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15101206735) (lf 936853736860024868) (lf 15101206735) (lf 15101206735)) (node (lf 16577880275) (lf 990868890010025996) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570207763) (lf 102265857007674) (lf 5570207763) (lf 5570207763)) (node (lf 65424767508519) (lf 1117015864165466208) (lf 65424767508519) (lf 65424767508519)) (node (lf 67626072629275) (lf 14966128688) (lf 67626072629275) (lf 67626072629275)) (node (lf 8658067565) (lf 909808495569223700) (lf 8658067565) (lf 8658067565))) (node (node (lf 8043618171440365453450) (lf 1117010366271782998) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362575931) (lf 8855401021365870575662) (lf 4362575931) (lf 4362575931)) (node (lf 876611) (lf 111063492919370) (lf 876611) (lf 876611)) (node (lf 3490065) (lf 8117504231320823922724) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074183301) (lf 3457359) (lf 101160975794224) (lf 11074183301)) (node (lf 1466531) (lf 123156577386520) (lf 1466531) (lf 1466531)) (node (lf 129207314800843) (lf 1004413776973873164) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091627) (lf 74773770731528) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 702640716170477700) (lf 3416479) (lf 945857083797553208) (lf 702640716170477700)) (node (lf 1071961176664260750) (lf 9150422815860589019164) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 1004400584578973734) (lf 1728595) (lf 1728595)) (node (lf 7986896951) (lf 738671708655091732) (lf 7986896951) (lf 7986896951))) (node (node (lf 1677893637) (lf 13087801408) (lf 1677893637) (lf 1677893637)) (node (lf 9076653869361651925158) (lf 119858981978166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1567320846489067610) (lf 860290895269298232) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1056887) (lf 765702103586127908) (lf 1056887) (lf 1056887))) (node (node (lf 103914386186381) (lf 1080943082922508304) (lf 103914386186381) (lf 103914386186381)) (node (lf 1135012671898730652) (lf 8855446067257749012544) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990819) (lf 6980100184) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 6936777503711955402790) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 108857557303344) (lf 13356032135)) (node (lf 100617059377319) (lf 963865983540641816) (lf 100617059377319) (lf 100617059377319)) (node (lf 1062970472298791052) (lf 122605479002132) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16175194287) (lf 8117306059743079727116) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892968591) (lf 1080953530431176720) (lf 945859282820808764) (lf 13892968591)) (node (lf 63225878470707) (lf 12483625018) (lf 63225878470707) (lf 63225878470707)) (node (lf 1802450) (lf 860288695306485802) (lf 1802450) (lf 1802450)) (node (lf 8121032793) (lf 81368424251412) (lf 8121032793) (lf 8121032793))) (node (node (lf 12282159239) (lf 16644333688) (lf 12282159239) (lf 12282159239)) (node (lf 136902151184567) (lf 138551351017536) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101304989) (lf 1004413780195098684) (lf 15101304989) (lf 15101304989)) (node (lf 8658067569) (lf 7674647265562168016932) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117414155484147122316) (lf 100065222246416) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96718788228421268288176160) (lf 9150593986731289870426) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7449944167) (lf 6051198663690790535176) (lf 7449944167) (lf 7449944167)) (node (lf 3195179) (lf 91266444984358) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 7674647268860702900266) (lf 1204357)) (node (lf 1826959) (lf 7896071233846752313360) (lf 1826959) (lf 1826959)) (node (lf 56630687948871) (lf 860288693024784392) (lf 56630687948871) (lf 56630687948871)) (node (lf 1621361844068098150) (lf 801715503818473480) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 5033271307) (lf 3309929) (lf 936846584397201458) (lf 5033271307)) (node (lf 1400875) (lf 1080987063388209176) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125265038) (lf 122606552743972) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279995991730552880) (lf 8707664920497642422284) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 88520417976457) (lf 13087506460) (lf 8707809073069113884752) (lf 88520417976457)) (node (lf 499769) (lf 1008911880922333248) (lf 499769) (lf 499769)) (node (lf 9076798001593970114710) (lf 103360468844592) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 828743701202665492) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107127827) (lf 1008911880586788928) (lf 6107127827) (lf 6107127827)) (node (lf 103916399648923) (lf 138555109113976) (lf 103916399648923) (lf 103916399648923)) (node (lf 106390194929471084095471648) (lf 12818645060) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178761) (lf 909817289648930852) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 97861098684464) (lf 4630585349)) (node (lf 12953329809) (lf 9298239956233342550032) (lf 12953329809) (lf 12953329809)) (node (lf 1663051) (lf 860280996711710732) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 7674692286165279014920) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887580933094851559428) (lf 3309941) (lf 990893079265837112) (lf 9887580933094851559428)) (node (lf 26941189316623) (lf 117658213859356) (lf 26941189316623) (lf 26941189316623)) (node (lf 16174948559) (lf 90166329540644) (lf 16174948559) (lf 16174948559)) (node (lf 16309182643) (lf 936825695286984716) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 123156577935456) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 102266258800686) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003542139091) (lf 1004403883919212594) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389369917) (lf 81370840498196) (lf 8389369917) (lf 8389369917))) (node (node (lf 33537050976269) (lf 1117024657037197347) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389107771) (lf 9150593962542034059310) (lf 8389107771) (lf 8389107771)) (node (lf 1892581) (lf 1004418179583852624) (lf 1892581) (lf 1892581)) (node (lf 3408153) (lf 990882084955062308) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764803079) (lf 3244369) (lf 103358656905264) (lf 4764803079)) (node (lf 92370051022980) (lf 12214255640) (lf 92370051022980) (lf 92370051022980)) (node (lf 15906513099) (lf 1004423672578670604) (lf 15906513099) (lf 15906513099)) (node (lf 16175177957) (lf 1062924286098735112) (lf 16175177957) (lf 16175177957))) (node (node (lf 3154239499) (lf 3408255) (lf 990893080071340088) (lf 3154239499)) (node (lf 62126769446959) (lf 9298023790048298139676) (lf 62126769446959) (lf 62126769446959)) (node (lf 12470404365078690807826) (lf 122606687125542) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130791) (lf 6789149498030877360148) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312389) (lf 14362632278) (lf 10537312389) (lf 10537312389)) (node (lf 1515577) (lf 138550679928886) (lf 1515577) (lf 1515577)) (node (lf 15101305051) (lf 1004411580903374904) (lf 15101305051) (lf 15101305051)) (node (lf 115457138689183988937637950) (lf 846766893926055972) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103914654638229) (lf 7600761199080276983824) (lf 103914654638229) (lf 103914654638229)) (node (lf 516155) (lf 8265105228598277226574) (lf 516155) (lf 516155)) (node (lf 860261) (lf 129757338239064) (lf 860261) (lf 860261)) (node (lf 3178789) (lf 828753596807315494) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9739988966106397196292) (lf 3318163) (lf 114356189265968) (lf 9739988966106397196292)) (node (lf 127005875314855) (lf 1116988373152940056) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535523139655) (lf 122605479165972) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 6936723446222775697420) (lf 16040911023) (lf 16040911023))) (node (node (lf 26939175854093) (lf 1597464) (lf 8707854098070271393852) (lf 26939175854093)) (node (lf 133602945163411) (lf 14631108698) (lf 133602945163411) (lf 133602945163411)) (node (lf 14765670548) (lf 93463052279850) (lf 14765670548) (lf 14765670548)) (node (lf 113643749955258445145505848) (lf 81369766428692) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 48929945346057) (lf 16912769148) (lf 48929945346057) (lf 48929945346057)) (node (lf 1116998273120780456) (lf 136353267253326) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16980353181) (lf 105015977771068) (lf 16980353181) (lf 16980353181)) (node (lf 8658034785) (lf 8707664933691781955620) (lf 8658034785) (lf 8658034785))) (node (node (lf 221199) (lf 117657408552976) (lf 221199) (lf 221199)) (node (lf 106115624304824) (lf 9298240000213807661152) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449927719) (lf 666607516205088776) (lf 7449927719) (lf 7449927719)) (node (lf 3440943) (lf 936839988938145830) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 8117414162626811232298) (lf 1204359)) (node (lf 2214830097) (lf 9298023783451228373008) (lf 2214830097) (lf 2214830097)) (node (lf 14430101703) (lf 122604673859592) (lf 14430101703) (lf 14430101703)) (node (lf 8255283307) (lf 74772696662024) (lf 8255283307) (lf 8255283307))) (node (node (lf 9597722763) (lf 3244397) (lf 1062947375842623538) (lf 9597722763)) (node (lf 90068884532267569981440010) (lf 1135043453861691416) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750412305) (lf 1004403882979688484) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507124990160) (lf 846753700323491852) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 7674566190327676371080) (lf 1116978477548199964) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4093943829) (lf 1080977171541786702) (lf 4093943829) (lf 4093943829)) (node (lf 66526963769369) (lf 122608834625584) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846315707) (lf 7305757411287486660628) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361547) (lf 1008919577168183374) (lf 10537361547) (lf 10537361547)) (node (lf 102816351084699) (lf 7600923345159537033262) (lf 102816351084699) (lf 102816351084699)) (node (lf 1013431976714698912) (lf 129757338239044) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326217) (lf 990882084149559332) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 990889780730806320) (lf 2483200005)) (node (lf 1335331) (lf 981870486713761816) (lf 1335331) (lf 1335331)) (node (lf 12175328513094792527882) (lf 1004400582834143244) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930667) (lf 74772696825864) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1206980094371930116) (lf 3449251) (lf 891813888269008952) (lf 1206980094371930116)) (node (lf 91277957943850287122169870) (lf 136349911810076) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1843409) (lf 90166933577764) (lf 1843409) (lf 1843409)) (node (lf 1024121) (lf 990868890815528972) (lf 1024121) (lf 1024121))) (node (node (lf 12013756563) (lf 13087653934) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 123156980039726) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 1004411580500721714) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180221) (lf 6936723459416915230756) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85835946946058649289785356) (lf 92368640606224) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723839311901) (lf 9150449851752004452406) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876131) (lf 115461539430482) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 828753594659766310) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 1062952873400696880) (lf 9597689991)) (node (lf 125355399856260) (lf 14362001432) (lf 125355399856260) (lf 125355399856260)) (node (lf 15906463885) (lf 1062972117002059788) (lf 15906463885) (lf 15906463885)) (node (lf 1957999) (lf 666609716570521612) (lf 1957999) (lf 1957999))) (node (node (lf 9731956875) (lf 3539327) (lf 936852081955340348) (lf 9731956875)) (node (lf 1369155863667154990) (lf 9150548916650155622428) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 16309215443) (lf 122606687289382) (lf 16309215443) (lf 16309215443)) (node (lf 16577880247) (lf 8707610881700160389140) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910023) (lf 14631329882) (lf 1677910023) (lf 1677910023)) (node (lf 35737953558553) (lf 136351925076026) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832853149) (lf 105015709204536) (lf 14832853149) (lf 14832853149)) (node (lf 2056383) (lf 936838887815643172) (lf 2056383) (lf 2056383))) (node (node (lf 121508719763613) (lf 11275468816) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564859) (lf 9298167932724164952142) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 129749620686943) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 7453331373773036159014) (lf 3309861) (lf 3309861)))) (node (node (node (lf 92918464454791) (lf 3473761) (lf 1062970465587003440) (lf 92918464454791)) (node (lf 8486285992611741450374) (lf 1008911876090232856) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644900102929465358) (lf 1004418175557320724) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946281) (lf 8707610877302113878028) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 26939175837705) (lf 113260637044760) (lf 111057654333508) (lf 26939175837705)) (node (lf 1089971177395601554) (lf 16912810108) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 65426915254355) (lf 1004417077522071594) (lf 65426915254355) (lf 65426915254355)) (node (lf 16712122552) (lf 6789203541226405904404) (lf 16712122552) (lf 16712122552))) (node (node (lf 48932092846101) (lf 927841589735833654) (lf 48932092846101) (lf 48932092846101)) (node (lf 136352328261800) (lf 131955757547606) (lf 136352328261800) (lf 136352328261800)) (node (lf 778331) (lf 122608834625604) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 7674674287159932289060) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319063) (lf 136349106503696) (lf 1319063) (lf 1319063)) (node (lf 581699) (lf 14966128703) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 6789140484234552836104) (lf 16040911047) (lf 16040911047)) (node (lf 3178801) (lf 8707854085975643488294) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 286725) (lf 3424565) (lf 93463052156970) (lf 286725)) (node (lf 1269903) (lf 8855220860888101011472) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 1004392885984198664) (lf 1728707) (lf 1728707)) (node (lf 1108016365720617126) (lf 8117306057544056471560) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11342520453) (lf 3195235) (lf 828760194950823986) (lf 11342520453)) (node (lf 101716168335497) (lf 1080977167783411736) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912858300559) (lf 81370840555540) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722695729) (lf 76970377740300) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44533509529617) (lf 131952334995480) (lf 6980042820) (lf 44533509529617)) (node (lf 3825623061) (lf 1116988376374771758) (lf 3825623061) (lf 3825623061)) (node (lf 103367511432038939215052822) (lf 105015306240048) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615675) (lf 801722104512135188) (lf 8389615675) (lf 8389615675))) (node (node (lf 84628054252200188107210760) (lf 864793393975787578) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 67623924949019) (lf 136354072559706) (lf 67623924949019) (lf 67623924949019)) (node (lf 1827031) (lf 122609505796164) (lf 1827031) (lf 1827031)) (node (lf 3252619) (lf 7305757420083579682852) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 3547567) (lf 93465468239914) (lf 1335443)) (node (lf 6509830169) (lf 8855401004873196158992) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489704943750) (lf 122604674154504) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 8707664918298619166728) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 3375473) (lf 846777890921480248) (lf 13624270987)) (node (lf 1053944579064422562) (lf 1116985077034582044) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1513271052884099088) (lf 891817740586237988) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 942163) (lf 909804095509397516) (lf 942163) (lf 942163))) (node (node (lf 1204243) (lf 1597608) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 1008926174573494362) (lf 1499191) (lf 1499191)) (node (lf 67626206978123) (lf 122610311200816) (lf 67626206978123) (lf 67626206978123)) (node (lf 2072701) (lf 936830091722784788) (lf 2072701) (lf 2072701))) (node (node (lf 12550627467) (lf 1008923975214694486) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 9298023799943902789678) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942183) (lf 1004423676470984774) (lf 942183) (lf 942183)) (node (lf 3326221) (lf 909817291662245924) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074084997) (lf 3342667) (lf 891813885987192880) (lf 11074084997)) (node (lf 1351843) (lf 95668786282520) (lf 1351843) (lf 1351843)) (node (lf 15772377291) (lf 105012756250636) (lf 15772377291) (lf 15772377291)) (node (lf 1639378441600868458) (lf 8707773004689676255240) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9731940485) (lf 3244411) (lf 936849884542795832) (lf 9731940485)) (node (lf 131403384938639) (lf 9150404801462079504412) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948497) (lf 105014500917286) (lf 16174948497) (lf 16174948497)) (node (lf 8121147507) (lf 6936714443421567451156) (lf 8121147507) (lf 8121147507))) (node (node (lf 1677893651) (lf 12885426211) (lf 1677893651) (lf 1677893651)) (node (lf 100617327796375) (lf 105565330604086) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555816989) (lf 105015306682418) (lf 53332555816989) (lf 53332555816989)) (node (lf 1139548160517701820) (lf 6936741473815424745508) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 86322065875085) (lf 927820693310210064) (lf 86322065875085) (lf 86322065875085)) (node (lf 139101174472861) (lf 9150566947541339553850) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990891) (lf 120959097602136) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 990883183661023270) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3227993) (lf 120952453627952) (lf 13355835527)) (node (lf 10847144907794593103878) (lf 16912449560) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129757137731786) (lf 1004396185324437524) (lf 129757137731786) (lf 129757137731786)) (node (lf 16175194347) (lf 738667309266403340) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706443) (lf 864780748316999696) (lf 909830485801779260) (lf 13892706443)) (node (lf 3691405331) (lf 9298275991627431346204) (lf 3691405331) (lf 3691405331)) (node (lf 133605092909203) (lf 1062972118746890278) (lf 133605092909203) (lf 133605092909203)) (node (lf 2039929) (lf 801722100888240148) (lf 2039929) (lf 2039929))) (node (node (lf 5838921751) (lf 16107462768) (lf 5838921751) (lf 5838921751)) (node (lf 8120639513) (lf 123158187999296) (lf 8120639513) (lf 8120639513)) (node (lf 16980386013) (lf 105015977476156) (lf 16980386013) (lf 16980386013)) (node (lf 1958079) (lf 6789203550022498926628) (lf 1958079) (lf 1958079))) (node (node (lf 8117288054694580748428) (lf 1080956279210246160) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 70922862534705) (lf 8855446079352376918102) (lf 70922862534705) (lf 70922862534705)) (node (lf 15906676901) (lf 630578719186059272) (lf 15906676901) (lf 15906676901)) (node (lf 3309863) (lf 909818389160558630) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 1062942977795948586) (lf 77978150488493595035746308)) (node (lf 1564823) (lf 8855256889685120040976) (lf 1564823) (lf 1564823)) (node (lf 1459221259480481796) (lf 105012487651336) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196226605860044900) (lf 747672311913824264) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1006739467) (lf 3211625) (lf 846774592386596914) (lf 1006739467)) (node (lf 92919873962120) (lf 1008926169741606936) (lf 92919873962120) (lf 92919873962120)) (node (lf 8781650092566125297862) (lf 1004393987374891044) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129454063665) (lf 1062926485121531916) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 82209907429036952849072136) (lf 10469269532) (lf 129749620686916) (lf 82209907429036952849072136)) (node (lf 3422855189) (lf 1116992774421282870) (lf 3422855189) (lf 3422855189)) (node (lf 999917328870719638) (lf 101161445556272) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255135803) (lf 7305739396888977145876) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959660571) (lf 1116994973108994106) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665754) (lf 138553498501216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010280529) (lf 120959097602116) (lf 70925010280529) (lf 70925010280529)) (node (lf 3318163) (lf 8117414159328276348964) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3260741) (lf 1062942977796407338) (lf 872488965)) (node (lf 10805813393) (lf 9150593946049359642640) (lf 10805813393) (lf 10805813393)) (node (lf 13960265864) (lf 1004392886252634124) (lf 13960265864) (lf 13960265864)) (node (lf 16040943819) (lf 8707691939896383438856) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 3506545) (lf 936849882932084792) (lf 1155085)) (node (lf 1433647) (lf 102265050841116) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 1004417077119418404) (lf 16174948559) (lf 16174948559)) (node (lf 16577880243) (lf 76972793823244) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422773267) (lf 105564391891008) (lf 3422773267) (lf 3422773267)) (node (lf 30239992635415) (lf 1135030262674980960) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 129749620351024) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889492541) (lf 936830093333495828) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1286173) (lf 1008926174237950042) (lf 1286173) (lf 1286173)) (node (lf 35738222026781) (lf 9150548926545760272430) (lf 35738222026781) (lf 35738222026781)) (node (lf 942147) (lf 122609103208522) (lf 942147) (lf 942147)) (node (lf 3522833) (lf 936838889426518052) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1105927) (lf 3490127) (lf 990893079265738800) (lf 1105927)) (node (lf 1351717) (lf 131952670539800) (lf 1351717) (lf 1351717)) (node (lf 120410416439435) (lf 1004418175020449804) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175177963) (lf 1062924286098604040) (lf 16175177963) (lf 16175177963))) (node (node (lf 1171471) (lf 3506557) (lf 990893079266000952) (lf 1171471)) (node (lf 1071961176664227982) (lf 9297996768450533867548) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 63228026216531) (lf 860288695038050342) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986798647) (lf 738671709728833556) (lf 7986798647) (lf 7986798647))) (node (node (lf 1946329093) (lf 13825761358) (lf 1946329093) (lf 1946329093)) (node (lf 9076653869361651925142) (lf 123157516910646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567305453124927516) (lf 1004406083345154104) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1056879) (lf 8707628904894762926116) (lf 1056879) (lf 1056879))) (node (node (lf 121506572230797) (lf 1116971880478343184) (lf 121506572230797) (lf 121506572230797)) (node (lf 138551150198940) (lf 9150666030031676768320) (lf 138551150198940) (lf 138551150198940)) (node (lf 8929278100447367282850) (lf 14966128728) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 801731997700866086) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122313) (lf 3490139) (lf 108858631045168) (lf 1122313)) (node (lf 96218610196615) (lf 981880382318559256) (lf 96218610196615) (lf 96218610196615)) (node (lf 129757137682572) (lf 1004400583371014164) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040943823) (lf 738667311682322444) (lf 16040943823) (lf 16040943823))) (node (node (lf 7600842263877932630150) (lf 11275624472) (lf 990895278289256508) (lf 7600842263877932630150)) (node (lf 63225878437907) (lf 12886278208) (lf 63225878437907) (lf 63225878437907)) (node (lf 14765670548) (lf 1004403883382341674) (lf 14765670548) (lf 14765670548)) (node (lf 8121032761) (lf 891794094777827348) (lf 8121032761) (lf 8121032761))) (node (node (lf 14429642887) (lf 16643981379) (lf 14429642887) (lf 14429642887)) (node (lf 136901614297257) (lf 117661569302606) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103322218653) (lf 1004418178241675324) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067553) (lf 801730899531415588) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117414157133615890572) (lf 102264245534736) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 96718788228421268019740704) (lf 9150666044325327929434) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7986815079) (lf 666607514862911496) (lf 7986815079) (lf 7986815079)) (node (lf 3244331) (lf 1062940778772856870) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 828755795830571050) (lf 1335429)) (node (lf 8191210140627507527822) (lf 8265006115321614434320) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 47834057990151) (lf 860290892048072712) (lf 47834057990151) (lf 47834057990151)) (node (lf 1621361844068098148) (lf 828737101985349640) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 2885902347) (lf 3342697) (lf 97862441009202) (lf 2885902347)) (node (lf 58827831894059) (lf 1117015860944044056) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092016033906830) (lf 860285396368900132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107217) (lf 828739303156154380) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114908697043081) (lf 927831143905607708) (lf 114356189331536) (lf 114908697043081)) (node (lf 3825508373) (lf 1080969474960392256) (lf 3825508373) (lf 3825508373)) (node (lf 66526963769431) (lf 12818350128) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599003) (lf 828743702276407316) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959644171) (lf 1080969474624847936) (lf 3959644171) (lf 3959644171)) (node (lf 138001394393267) (lf 7084369475098456277038) (lf 138001394393267) (lf 138001394393267)) (node (lf 106390194929471083827036192) (lf 6980100164) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3211529) (lf 936838887815807012) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 909824986230177840) (lf 1409392645)) (node (lf 15100813457) (lf 92369445945368) (lf 15100813457) (lf 15100813457)) (node (lf 58829979639883) (lf 1004396184787566604) (lf 58829979639883) (lf 58829979639883)) (node (lf 15772246187) (lf 8117414143935113560072) (lf 15772246187) (lf 15772246187))) (node (node (lf 1206973497100812292) (lf 3252619) (lf 101162049634360) (lf 1206973497100812292)) (node (lf 61026184060967) (lf 119857237147676) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027448465) (lf 122606553071652) (lf 14027448465) (lf 14027448465)) (node (lf 1126035163082014898) (lf 8707800028486463782924) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 14161191059) (lf 131952670957680) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 105564793733166) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120410684874907) (lf 1004406082942500914) (lf 120410684874907) (lf 120410684874907)) (node (lf 68726792364093) (lf 1062930883168501780) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237020685) (lf 1117024657037197379) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860061) (lf 9150666020136072118318) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 114355585351760) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 8707854084876131860516) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764852231) (lf 3293521) (lf 936852081955274800) (lf 4764852231)) (node (lf 125355601207458) (lf 12482723864) (lf 125355601207458) (lf 125355601207458)) (node (lf 14027415693) (lf 105012756545548) (lf 14027415693) (lf 14027415693)) (node (lf 16980517101) (lf 666609713886167052) (lf 16980517101) (lf 16980517101))) (node (node (lf 5301723147) (lf 3441023) (lf 8707854095871248138296) (lf 5301723147)) (node (lf 62125695688721) (lf 8265069172313467502620) (lf 62125695688721) (lf 62125695688721)) (node (lf 12470512451469747699730) (lf 1004411579695415334) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130775) (lf 6936723450620822208532) (lf 16712130775) (lf 16712130775))) (node (node (lf 85771907383428) (lf 14362001475) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362543159) (lf 105565599039546) (lf 4362543159) (lf 4362543159)) (node (lf 139103322218715) (lf 1004413779926663224) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056439) (lf 90164517273636) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682645) (lf 8264843985735028801552) (lf 121506840682645) (lf 121506840682645)) (node (lf 516151) (lf 9150548944137946316878) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 120953259155548) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 828753597881057318) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188959098322862084) (lf 3375457) (lf 1062964968028782640) (lf 1188959098322862084)) (node (lf 100617059360903) (lf 864791188308672536) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028331806795) (lf 1004411578487455764) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040714415) (lf 747674508521160716) (lf 16040714415) (lf 16040714415))) (node (node (lf 26939175854089) (lf 100066497314840) (lf 1062952873401057340) (lf 26939175854089)) (node (lf 133603213598867) (lf 15033761888) (lf 133603213598867) (lf 133603213598867)) (node (lf 1802388) (lf 105014769516586) (lf 1802388) (lf 1802388)) (node (lf 2040054) (lf 990873288056373268) (lf 2040054) (lf 2040054))) (node (node (lf 18143619751945) (lf 16912449603) (lf 18143619751945) (lf 18143619751945)) (node (lf 136352328261814) (lf 138552290541646) (lf 136352328261814) (lf 136352328261814)) (node (lf 16980353181) (lf 122608163815484) (lf 16980353181) (lf 16980353181)) (node (lf 8658034753) (lf 6936804524210208047140) (lf 8658034753) (lf 8658034753))) (node (node (lf 188431) (lf 119856431841296) (lf 188431) (lf 188431)) (node (lf 106115624304800) (lf 9298276029010826690656) (lf 106115624304800) (lf 106115624304800)) (node (lf 7986798663) (lf 666607518621007880) (lf 7986798663) (lf 7986798663)) (node (lf 3457327) (lf 8707800042780114944038) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 846770195413827626) (lf 1335431)) (node (lf 4362346525) (lf 8855364976076177129488) (lf 4362346525) (lf 4362346525)) (node (lf 15503843527) (lf 891817738707189768) (lf 15503843527) (lf 15503843527)) (node (lf 7315742795) (lf 74773770403848) (lf 7315742795) (lf 7315742795))) (node (node (lf 10403029131) (lf 3260781) (lf 936846586007912498) (lf 10403029131)) (node (lf 102816082649227) (lf 11275567132) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843434513) (lf 860290893927120932) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175186128) (lf 7453331359479384997900) (lf 16175186128) (lf 16175186128))) (node (node (lf 936828446616682632) (lf 1116978477548462108) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 499749) (lf 1008923975550238806) (lf 499749) (lf 499749)) (node (lf 1549304248956297302) (lf 122609103093808) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16846250203) (lf 7674692292762348781588) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550643867) (lf 1080977167783411747) (lf 12550643867) (lf 12550643867)) (node (lf 138001260109995) (lf 7896071250339426730030) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709957996704) (lf 1004413780866187334) (lf 123709957996704) (lf 123709957996704)) (node (lf 3178765) (lf 90166933356580) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 97863514603568) (lf 4630683653)) (node (lf 303139) (lf 1008892084880637976) (lf 303139) (lf 303139)) (node (lf 12175328519691862294538) (lf 860288693293219852) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727060930661) (lf 990866690986770440) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 86321394720907) (lf 3506553) (lf 909828285704781880) (lf 86321394720907)) (node (lf 91277957943850287122137102) (lf 138548935098396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1974481) (lf 122606553202724) (lf 1974481) (lf 1974481)) (node (lf 991333) (lf 1062926485121990668) (lf 991333) (lf 991333))) (node (node (lf 14161240211) (lf 12215148598) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 131953073193006) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 1004418177570586674) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104127525053) (lf 747687702660694052) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85837127537679366701088780) (lf 9663873040) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389107741) (lf 9150666024534118629430) (lf 8389107741) (lf 8389107741)) (node (lf 1925351) (lf 122609640079442) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 846767993437683750) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134560903) (lf 3424599) (lf 108856349327408) (lf 10134560903)) (node (lf 1368103) (lf 14630469656) (lf 1368103) (lf 1368103)) (node (lf 15906611409) (lf 860277698713649172) (lf 15906611409) (lf 15906611409)) (node (lf 7584211047) (lf 666609717644263436) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956871) (lf 1335363) (lf 103359999148092) (lf 9731956871)) (node (lf 1369155862660497424) (lf 9150566931048665137180) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14430134419) (lf 1004423674323501094) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 765693303735009300) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691192343) (lf 15033172003) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023607) (lf 138550948364346) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353243) (lf 122607895248952) (lf 16980353243) (lf 16980353243)) (node (lf 2023663) (lf 90165859450916) (lf 2023663) (lf 2023663))) (node (node (lf 103914386137229) (lf 783718703803252752) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564855) (lf 9150666037728258162766) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 129757338239080) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 7674692302657953431590) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9731907719) (lf 3490145) (lf 129749620686896) (lf 9731907719)) (node (lf 8486322021408760414342) (lf 1080969471201902616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929432590) (lf 105013293285396) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946225) (lf 765688907030675468) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 44531361882121) (lf 117658683621400) (lf 1062960569982206020) (lf 44531361882121)) (node (lf 1089973376418857106) (lf 864786797241565230) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 48934106587159) (lf 105014769680426) (lf 48934106587159) (lf 48934106587159)) (node (lf 2039992) (lf 6936777493816350752788) (lf 2039992) (lf 2039992))) (node (node (lf 48932092846089) (lf 963870386754863158) (lf 48932092846089) (lf 48932092846089)) (node (lf 1531963) (lf 136353804124246) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 111063492804676) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 828752497295687716) (lf 3162371) (lf 3162371))) (node (node (lf 1319055) (lf 138548129792016) (lf 1319055) (lf 1319055)) (node (lf 614467) (lf 860264503768612872) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 6936714436824497684488) (lf 16040911015) (lf 16040911015)) (node (lf 3211569) (lf 1062940778773151782) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 548869) (lf 3359031) (lf 909820588183650346) (lf 548869)) (node (lf 1564827) (lf 9150368766067990708240) (lf 1564827) (lf 1564827)) (node (lf 178127595151426) (lf 860278797419986952) (lf 178127595151426) (lf 178127595151426)) (node (lf 66528037642343) (lf 8707601867903835865096) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11342585993) (lf 3228003) (lf 8707691962986127622194) (lf 11342585993)) (node (lf 101716168319113) (lf 1117005965339246616) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405666967751) (lf 122605479460884) (lf 131405666967751) (lf 131405666967751)) (node (lf 70926084186161) (lf 909804095509233676) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 82208726765350394861289480) (lf 136350381572120) (lf 129749620555844) (lf 82208726765350394861289480)) (node (lf 466995) (lf 864791195288076342) (lf 466995) (lf 466995)) (node (lf 135804116164807) (lf 122607492284464) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255332443) (lf 8707664924895688933396) (lf 8255332443) (lf 8255332443))) (node (node (lf 84628054252200188107194376) (lf 927843788759089210) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 67623924883483) (lf 138553095848026) (lf 67623924883483) (lf 67623924883483)) (node (lf 1827023) (lf 122609640030276) (lf 1827023) (lf 1827023)) (node (lf 3260675) (lf 7453331372673524531236) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597587) (lf 3178821) (lf 1062942977796112426) (lf 1597587)) (node (lf 4362346513) (lf 9150548910053085855760) (lf 4362346513) (lf 4362346513)) (node (lf 14027382921) (lf 860268902083624972) (lf 14027382921) (lf 14027382921)) (node (lf 16846266603) (lf 828737102790721544) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476885643) (lf 3441009) (lf 846777891995222072) (lf 11476885643)) (node (lf 1053937981793255562) (lf 1134999475544096796) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1513271053890756624) (lf 1004411579561197604) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 942131) (lf 936825693676273676) (lf 942131) (lf 942131))) (node (node (lf 1812111379) (lf 95668787241006) (lf 1812111379) (lf 1812111379)) (node (lf 31339772796967) (lf 1135026964140097626) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626206978075) (lf 12818645040) (lf 67626206978075) (lf 67626206978075)) (node (lf 8389615725) (lf 81370840334356) (lf 8389615725) (lf 8389615725))) (node (node (lf 14698111115) (lf 1080981569252753494) (lf 14698111115) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 9150512897748741242926) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843843) (lf 1062972120894373958) (lf 843843) (lf 843843)) (node (lf 3375377) (lf 8707773020082839044132) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000375941) (lf 3359055) (lf 909828284765110320) (lf 10000375941)) (node (lf 1368227) (lf 105564391079960) (lf 1368227) (lf 1368227)) (node (lf 14698504331) (lf 122604942295052) (lf 14698504331) (lf 14698504331)) (node (lf 1639378441399517284) (lf 936823496263729160) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10537279629) (lf 3375485) (lf 8707800052675719594040) (lf 10537279629)) (node (lf 855780147877691534) (lf 7084387479601361141788) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16175079633) (lf 122606686961702) (lf 16175079633) (lf 16175079633)) (node (lf 8121147479) (lf 738671707312914452) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946329107) (lf 12886237248) (lf 1946329107) (lf 1946329107)) (node (lf 135801968418983) (lf 113261912113206) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 122607492726834) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104060407996) (lf 765702101170208804) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 103914386186389) (lf 963849490866044944) (lf 103914386186389) (lf 103914386186389)) (node (lf 105565801365660) (lf 9150666026733141884986) (lf 105565801365660) (lf 105565801365660)) (node (lf 1925283) (lf 122610311200856) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 91266444820518) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3277145) (lf 6979878960) (lf 11208417415)) (node (lf 10847144912192639614982) (lf 864786790262095896) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120960239353996) (lf 81368088707092) (lf 120960239353996) (lf 120960239353996)) (node (lf 16175194343) (lf 7674584201973245181964) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222791) (lf 927831143100301328) (lf 936852083566051388) (lf 11745222791)) (node (lf 7717969971) (lf 11678318638) (lf 7717969971) (lf 7717969971)) (node (lf 8929206034056095482002) (lf 122606955397162) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147497) (lf 828743699055116308) (lf 8121147497) (lf 8121147497))) (node (node (lf 12282159251) (lf 16107724912) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023577) (lf 131954281152576) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101304989) (lf 122608163520572) (lf 15101304989) (lf 15101304989)) (node (lf 1126035162746568894) (lf 6936777502612443775012) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 8117414157133615939732) (lf 1134999474738790416) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96716463925156082222497824) (lf 9298167937122211463254) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15839568036) (lf 630578721601978376) (lf 15839568036) (lf 15839568036)) (node (lf 3326247) (lf 936839987327434790) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 6936777505910978658346) (lf 1106053)) (node (lf 1826967) (lf 9150404794865009737744) (lf 1826967) (lf 1826967)) (node (lf 1459221259480481796) (lf 860285394489851912) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621357445551800420) (lf 8707610875103090622472) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1812045835) (lf 3228009) (lf 8117414167024857743410) (lf 1812045835)) (node (lf 101166412513416) (lf 1117012562409111576) (lf 101166412513416) (lf 101166412513416)) (node (lf 8191291231262545068174) (lf 1004396186398179364) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991999184976) (lf 801717704049704972) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 79724190736521) (lf 10940022812) (lf 108858631192646) (lf 79724190736521)) (node (lf 417829) (lf 1080966176425508922) (lf 417829) (lf 417829)) (node (lf 1108007568553951382) (lf 122607894986800) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114248065300118170422165562) (lf 7453313349478921994260) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 6107144219) (lf 927847087293972544) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550600218) (lf 136355548954736) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106389051217826615441096736) (lf 122610311200836) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3326211) (lf 846766896878944292) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 828760191729549360) (lf 1409359877)) (node (lf 12953329821) (lf 9298167898639304491024) (lf 12953329821) (lf 12953329821)) (node (lf 1622152) (lf 860278797688422412) (lf 1622152) (lf 1622152)) (node (lf 16040943787) (lf 846751501300236296) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559947) (lf 3539313) (lf 945857082321043512) (lf 15944059559947)) (node (lf 26941189349415) (lf 105563585773596) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027448465) (lf 1004418176631062564) (lf 14027448465) (lf 14027448465)) (node (lf 16846315731) (lf 1062926485121695756) (lf 16846315731) (lf 16846315731))) (node (node (lf 10134659219) (lf 113260973285454) (lf 10134659219) (lf 10134659219)) (node (lf 65424633258023) (lf 1117024660258488432) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 129757338239024) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389501021) (lf 8707800032884510294036) (lf 8389501021) (lf 8389501021))) (node (node (lf 15944730714125) (lf 1080987066810892384) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311931) (lf 9150566940944269787182) (lf 68723839311931) (lf 68723839311931)) (node (lf 942115) (lf 122609103339594) (lf 942115) (lf 942115)) (node (lf 3326229) (lf 8707800041680603316260) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1006706695) (lf 3539279) (lf 101162049536048) (lf 1006706695)) (node (lf 1315106069256880132) (lf 136350717116440) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8634058124478159274122) (lf 105012756414476) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484331) (lf 990866691792273416) (lf 16980484331) (lf 16980484331))) (node (node (lf 3154255887) (lf 3359103) (lf 101162049798200) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 8855301932278463594524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033618214931) (lf 1004403883113906214) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986667575) (lf 8707601874500905631764) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182728842672787832836) (lf 13825065027) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651826838) (lf 131953610063926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567320846287716380) (lf 122607895085112) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1007727) (lf 801730896981262372) (lf 1007727) (lf 1007727))) (node (node (lf 121508719730843) (lf 756690508969115664) (lf 121508719730843) (lf 121508719730843)) (node (lf 138551351550108) (lf 9298239982621621616704) (lf 138551351550108) (lf 138551351550108)) (node (lf 1876069) (lf 129755190755416) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 7674647266661679644710) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271623) (lf 3244381) (lf 1062958370958917680) (lf 13745036271623)) (node (lf 127005338443943) (lf 1008901980485435416) (lf 127005338443943) (lf 127005338443943)) (node (lf 129757137731724) (lf 1004406080929234964) (lf 129757137731724) (lf 129757137731724)) (node (lf 16040943791) (lf 8707601870102859120652) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187857) (lf 286744) (lf 103361073053756) (lf 1187857)) (node (lf 102816619585683) (lf 13825802318) (lf 102816619585683) (lf 102816619585683)) (node (lf 14765670548) (lf 860290894329774122) (lf 14765670548) (lf 14765670548)) (node (lf 8120901689) (lf 936830091722620948) (lf 8120901689) (lf 8120901689))) (node (node (lf 14429905047) (lf 16644595832) (lf 14429905047) (lf 14429905047)) (node (lf 136902151184553) (lf 123159127523406) (lf 136902151184553) (lf 136902151184553)) (node (lf 2072797) (lf 105015977639996) (lf 2072797) (lf 2072797)) (node (lf 8658067521) (lf 8117369123332002562084) (lf 8658067521) (lf 8658067521))) (node (node (lf 270359) (lf 105562780467216) (lf 270359) (lf 270359)) (node (lf 106115557171361) (lf 9298276025712291807322) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047274567) (lf 6789068426640514777096) (lf 7047274567) (lf 7047274567)) (node (lf 3309867) (lf 891803991590617126) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 828755796904312874) (lf 1597573)) (node (lf 1318945) (lf 8855301925681393827856) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 1004406080123928584) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 846751500763267080) (lf 1925227) (lf 1925227))) (node (node (lf 5033385995) (lf 3178861) (lf 990889780730953778) (lf 5033385995)) (node (lf 10994736874783047434250) (lf 1135030259721961496) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1712209) (lf 1004400584444756004) (lf 1712209) (lf 1712209)) (node (lf 132507124990160) (lf 828739304229896204) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 114909770817677) (lf 1008895937198424092) (lf 1062963868517204048) (lf 114909770817677)) (node (lf 466981) (lf 1116998271979421760) (lf 466981) (lf 466981)) (node (lf 53332287348761) (lf 6375899184) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980598971) (lf 8707691946493453205524) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107389979) (lf 1116998271643877440) (lf 6107389979) (lf 6107389979)) (node (lf 103916399583387) (lf 8855256906177794457646) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709958095056) (lf 14966128708) (lf 123709958095056) (lf 123709958095056)) (node (lf 3227913) (lf 945846087204765732) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 936846584397054000) (lf 2483134469)) (node (lf 15101075617) (lf 10469212184) (lf 15101075617) (lf 15101075617)) (node (lf 50033081278475) (lf 105012756086796) (lf 50033081278475) (lf 50033081278475)) (node (lf 9224444023324234301610) (lf 846751503716155400) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1206980094371930122) (lf 3375481) (lf 1062950674377506872) (lf 1206980094371930122)) (node (lf 25841409253391) (lf 123155772080156) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709085573265) (lf 1004423674189283364) (lf 123709085573265) (lf 123709085573265)) (node (lf 991347) (lf 990868890010189836) (lf 991347) (lf 991347))) (node (node (lf 12013723795) (lf 136350717468792) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 113261375242286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 105015306387506) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672121417788) (lf 747687701318516772) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569877) (lf 1135043453861691459) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362575901) (lf 9298239972726016966702) (lf 4362575901) (lf 4362575901)) (node (lf 1990885) (lf 114356189388880) (lf 1990885) (lf 1990885)) (node (lf 3473689) (lf 1062939679261524004) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4764917767) (lf 3162451) (lf 990895278289027120) (lf 4764917767)) (node (lf 1026913085091496068) (lf 12885426200) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15906611403) (lf 122604942589964) (lf 15906611403) (lf 15906611403)) (node (lf 16980484325) (lf 6789068428839538032652) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301723143) (lf 3473791) (lf 1062950674377801784) (lf 5301723143)) (node (lf 62126769446929) (lf 8855364982673246896156) (lf 62126769446929) (lf 62126769446929)) (node (lf 12470512453668770955282) (lf 1004413778718703654) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130743) (lf 747678906567671828) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 14362894422) (lf 1237015) (lf 1237015)) (node (lf 3825655833) (lf 123157785346106) (lf 3825655833) (lf 3825655833)) (node (lf 1810651) (lf 936853738202202168) (lf 1810651) (lf 1810651)) (node (lf 2056431) (lf 891802890870849572) (lf 2056431) (lf 2056431))) (node (node (lf 103914654638221) (lf 8855139796094808195088) (lf 103914654638221) (lf 103914654638221)) (node (lf 516143) (lf 8265123242996786741326) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 122610311299164) (lf 7047258149) (lf 7047258149)) (node (lf 3227941) (lf 8707691956389057855526) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1188963496369373188) (lf 3408225) (lf 6980042800) (lf 1188963496369373188)) (node (lf 127005875364007) (lf 1080963973643681816) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028197556239) (lf 1004413777510744084) (lf 61028197556239) (lf 61028197556239)) (node (lf 8855513644349823500462) (lf 747674509863337996) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 44533509398543) (lf 102265520603160) (lf 936859778536783940) (lf 44533509398543)) (node (lf 837769598262853778) (lf 16107503728) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1761367) (lf 122606955561002) (lf 1761367) (lf 1761367)) (node (lf 16712122552) (lf 81370840170516) (lf 16712122552) (lf 16712122552))) (node (node (lf 31337759285257) (lf 16913031292) (lf 31337759285257) (lf 31337759285257)) (node (lf 136351858475176) (lf 119861129461846) (lf 136351858475176) (lf 136351858475176)) (node (lf 1826911) (lf 1062972120223285308) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 828752495953510436) (lf 8657969249) (lf 8657969249))) (node (node (lf 86441664369572614215221262) (lf 123154966773776) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 106115624272032) (lf 9298276037806919712880) (lf 106115624272032) (lf 106115624272032)) (node (lf 7986798631) (lf 8707529810309797806088) (lf 7986798631) (lf 7986798631)) (node (lf 3506479) (lf 91266445148198) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 909820588183814186) (lf 1204363)) (node (lf 6509830173) (lf 9150512881256066826256) (lf 6509830173) (lf 6509830173)) (node (lf 13893165191) (lf 1004411577682149384) (lf 13893165191) (lf 13893165191)) (node (lf 7315742763) (lf 1062924286098276360) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476770955) (lf 3309933) (lf 990889780731117618) (lf 11476770955)) (node (lf 129205167055019) (lf 963862689703706652) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192721) (lf 1004406082002976804) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175169744) (lf 846753701665669132) (lf 16175169744) (lf 16175169744))) (node (node (lf 936836693155233932) (lf 1376291) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 499733) (lf 1080981569588297814) (lf 499733) (lf 499733)) (node (lf 1549304248486510616) (lf 122609505796144) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16846250171) (lf 846758099712180244) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698127515) (lf 1080977171206242382) (lf 14698127515) (lf 14698127515)) (node (lf 7010609527555859234970) (lf 8265006131814288850990) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 843877) (lf 1004417079401119814) (lf 843877) (lf 843877)) (node (lf 3195149) (lf 1062939679261229092) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 1062947375842476080) (lf 4630814725)) (node (lf 319523) (lf 1116978477548142616) (lf 319523) (lf 319523)) (node (lf 14698537163) (lf 1004403881369075724) (lf 14698537163) (lf 14698537163)) (node (lf 13429788193594314408036) (lf 74773770567688) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731940491) (lf 3539321) (lf 909828286778523704) (lf 9731940491)) (node (lf 96218744414351) (lf 7084333436405832597532) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712273) (lf 1062954526426628132) (lf 1712273) (lf 1712273)) (node (lf 1024101) (lf 738671705970737172) (lf 1024101) (lf 1024101))) (node (node (lf 14161436819) (lf 13087719478) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 136351119769646) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 105015306551346) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105000063196) (lf 7674593222366639472676) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 85837127663781805736280084) (lf 783705503086870544) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115557187741) (lf 8855301948771138011194) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990887) (lf 115455701016658) (lf 1990887) (lf 1990887)) (node (lf 3440925) (lf 91264028901414) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208302727) (lf 3490135) (lf 111055641018416) (lf 11208302727)) (node (lf 56628540203047) (lf 15033171992) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832771213) (lf 1004392886789505044) (lf 14832771213) (lf 14832771213)) (node (lf 7584211023) (lf 6125057699778824273932) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745239183) (lf 10939924496) (lf 103361072889916) (lf 11745239183)) (node (lf 1369155863667154960) (lf 8855446047466539712540) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 16309248211) (lf 105014501376038) (lf 16309248211) (lf 16309248211)) (node (lf 16577781943) (lf 6789167512429386874900) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838675991) (lf 15033720928) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136281) (lf 113262583201856) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832853149) (lf 105015709335608) (lf 14832853149) (lf 14832853149)) (node (lf 2023647) (lf 990882084149395492) (lf 2023647) (lf 2023647))) (node (node (lf 121506572181645) (lf 864783497096069136) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564847) (lf 9298239990318203011150) (lf 1564847) (lf 1564847)) (node (lf 827461) (lf 630578717843881992) (lf 827461) (lf 827461)) (node (lf 3162407) (lf 8117414160427787976742) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11342520455) (lf 3514795) (lf 6936804531906789441586) (lf 11342520455)) (node (lf 8486322024707295297670) (lf 1116998268757737496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644899552838074382) (lf 122605479329812) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856913457) (lf 765688908372852748) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 44533509398541) (lf 117660831105048) (lf 114355115524164) (lf 44533509398541)) (node (lf 8929061901273685835922) (lf 963865989043896366) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426915254343) (lf 122606955724842) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056315) (lf 801722102096216084) (lf 2056315) (lf 2056315))) (node (node (lf 84626873552489231146975240) (lf 1008906383028650038) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33539064487979) (lf 138552827412566) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 122609103093828) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 828752498369429540) (lf 3187075) (lf 3187075))) (node (node (lf 1564833) (lf 6715398548333900709904) (lf 1564833) (lf 1564833)) (node (lf 680003) (lf 860268901815189512) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 738665110243147784) (lf 16577781959) (lf 16577781959)) (node (lf 3244337) (lf 801734195516145706) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p33801 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a5407e868309491fa62e790b12376093c71480a11d2a00b42e7882f0f1a1f6c3f490d10bca47023f4c82b0f0a1e84413877f110620cc3f4824f1c5242c41fc80a11d2a00b405490150482022c00f861f080e469c86190830902466a2d7c72f0c8d101e01680fd0169093e8588fd30b5a093c2e78407104e1dfc3f490b91d2a027c2d79014a38344ac7be45af9fa61a9c84185af0b52093c045801f234f16ec2db91c0a1733f4c35390830b5e16b42d485a5049e022c00f85cf0b7616dc85c91bb0bce209c3bf87e9234e40548e0c29906fa0bf28d3c039234d3f4e7e990b921a146fe8dd91bd905e1e348a4c7db225542e62e790b1237620bc3c687db0bca3df48a4912a9fa7093c2e790b107f246ec413882b0efe1e144418fd3113642f405490150482187c2d886430bde1a0c85c8427218546ee1fc84069fa73f4c30e824f21620fe400f85cf1106109c85c85ef0b6246f48dd9153214946ee1208243202a465c8414fd3a186173c341824f23763df485883f9002216ec7e98406a37b0fe42e7889b0f0a20ac20351bb8c7246e612685e6a36f16c48dac8971182220a8d8c6850c8545d635286a7219204fc84151438d061f7e30e8642849f1f7c7be824f00860c84789424f8fbe3df412785bb0b7200a4190830f1e2604cc84147df8fbe3a548a19174881f0fe420751938c3e190a8bad0b100720fe402285cf0b76103c7e9cfd31051450e2f2919321a11f7e2f290d10fbe42948c985e521a21cc432280450b9e16ec7e988989ab71a1430747df9aba356c022824f0b7616e401487df1e2642c41fc85e521a2173c8c7904b10521a147e9c783111a094c141860f0be23f4a3efd1a903ba45c408780ca849f16ec2dc800f0036093c8a490d10fbe42948a190b1007200f474a8f1303ba032c03d8252a287093c8a490d10fbe42942dd85b51ab635747be80371d2a450c80a91b10551450e127805f1fa64524868823f00c242e42f7804d20960abc8a19154a29317948da47df8b9e013402f8fd300c242e42f7801b049e45d480a861f0e621f7c3bf91488fbf187c001823f0b7616dc3ef87e904ce0a64185832506fa0bfc8415175849e45d48dacf7d007e42c28bac24f00ba016c00785bb0b6a356c6ae85e52162434401c803d1d2a3c4c15382ad22ea46ce06581c503a208528bac0ef22ea412a8d8c05d00b6003c8d483970429093e127901500be3f4c8588061217217bc1fd804d0b9e102c413877f0fbe08fc2dd85b5054e0ab413251a78b9e102c413877f1106179486885b1235e1a9c3989083232e42928d2d13f112d093e8d290b1049e3df42f290d10c3e018485c83fb0b9e469c8528731235f102c32391ad905646ae45a889aa34f469402f8fd32162093c7be85e521a2187c03090b9047e0fec2e791ab1d2a024420588270efe1fa48d38296a357017402d800f1ab635748d48215039601f406551a983ae044c065424f80be3f4c11f85cf049d469603090b9234a42c28d3c2af209546963ed878d105e0fec8d1c5cf081912062388481217217bc0298416a3430a643f4877f104e103a8cfc5cf0fb61e34417840ea33718e417082430b9e16ec2dc85b31ab61a9c2f385b10bde17c485c8fd300d610948cd827d233b1b840b7834ca3370a0c714904b233303ec05a51978b7616dc1c882fca32b38a407d904aa3271a148255191807209042f1824ea31f177c01e840ea31b1b840b7850ea317087c0fb85910f8e234443a483d907a23043ce518982be1b1c0c291878de61ee443f88bca30b12b4334869aa30707f40fd82cd0eba0d3a8c0c66b059945fe1ea815d0d920ce4379880711a222da8bec7150a7545ee04f80ca8c9316042ce46458c9216843225179a2e205528bbc61d0c8d3f8e85482811fc545d634285d10e620b743fe87ff0f061e1444c888f22e719042d1860ea2e304c40978214a2df09141408252a2db17c48ae916b8c22456e8ad87dea2d319d4248516787be0b2a24ac5870cea12528a5c0070006452a3f3c58709211e463c887e6907321cc41c51658ea61a4c467916391a222928b0c8c11079457e3bf8832a2bb001400085f104c9456e460888aa2b323043f45157906a20fa8aac0050006187c14b51538e62191a42cc61f0c3a407a3c4c78910b1454600380010bde105a8a7c7831119453630885a50d8120d63c18834a297187421d5149912e191a8a3c647107a230444b51458c8e190c3b58692a2871fac13247e191861f828a0c5e522190b1e1ef82c690871e3442147eb8fc2230c3f5513f91821f7a3f6c8b50fd944f6122825aa27717c4308513990f61ea645587a8a26f05a40b68028977705ac0b3802887eb0f641fa4b0d819e0b440864b0780d609f253fc3bf045e0fd21f5c3d107d5020609982fa80f701ec040802894f329e41b18355161929e658b8359160d29d653c8a7f06ca0d6453a4a7f94f22eec1ab8a7e94f30d8c1aa836114f144d62548424a2671a3434490d6a26307ec10181e8a25f07f410281e8a25b0cec1ba512b847a093a894c2470b7e0bc413f507fa24a44a483f512586264492891c313224544a618383171ecd449e7a9830f206141fe83f912586160c747b25123863a3d4283fcf75061e41fa890d1210d121a0c82c5121a0b61a3487a511f80c6019c10a511d85a60b5c503440987f2102288dc22b07d1) (ReplayFast.packedGroup 6 0x1f4644185b08f9f22242d841f78f9e07da3e6c7cd03ed1f2e3e881f68f8f1f2c0fb478f8f8e07da006c78f00191e2e3c5800c8f0f1e1c00647818f0200323bec77d00191ef610f85790b2621dc46587bd031a06fc382887511a2203c188838c87130f4c1c4438d87a60e321c7c3d3071d14b62bd852c8a0715f428145018afa1402282c57d0a0911fe2bf847e88f315fc23c447d8afe11f221cc3fd087110f61fe843c89af0ffc26b45918af216422c7c5790b1d491e1159246a47b0f6c91e517d8b0645f2915c28324550fde11b83f6a44b1d5c9125223848e488a916c249245948761ed921ca42b031c90a51cf8c06473a8fac24523e9478e11491e2a17b1dec85e51e9846647a28ebc6b323ad463e1fc918e8acf08c42b3501587a640523cac3fb0f2945ce2c19172a3030f7c8c0516f809645ba164c3df05910b3e1ef82ce84a709141294255848a0952151c24905450a9e12482a6854b092415245378b0614da227c403089d02061258080891f161c247448d8b0e1232249c58709250d2e1ee834a869f0f741a7435187ba0d421d3c3db074d0e861ed83a0873f0f6c1cf427d848e09f213fc24704fd0aa612482a885ef092c17b42fb84960bea273c40509cd09e612382788a27161428945118b0a1442287c5850a1d0d261ee8348869b0f741a64a7f87b629fa17fc24b05fd0be612582f885fb092c17e42ab84920aaa212c4010849142e2c2850a8a1b161428643f387b20fca1f8c3d907e116662c085988a7f160c29f453b8b0614ea29cc5830a7114f62c1853c8b2f16042cb459b8b02166a924c4012491483e124920ea3cf08bc8f3518d8b0a463244dc24b113546761ee919ca4bb19ac34e525b8242018c8d352598302495e43c87b591761ed2165c27904fa17f41655255960e10ba929c72f1ebd494625f811c8f931f240fb427b8b661fa413d524f807a103a42fc87f10bd202645d8808916720bc459524d845e0fd23f4c05f0fd1492e3b382c50429492603586030849039e07380e30051491e2bc877b0b2149162b28598a4870f7c06f9180a483087c44081bf0f8b20943e2522f845648ba91fc9db05ae2bda91ec717074116562bc8594a477199c33285cca47321e445cc8bb117148de02f923580860222919c7550e7d48c62c286dd08421442789cf1324421732917c5790ef6164486483eaa45b100c31a85cc87470f6c1d1522b808a017c0445229a442488a913c01b011148963128744a447017c13e52218c0217f43b3521f85aa2e8a90ec7170745486e30f8241111948662f780530c2201dc8b1c8930f3321cc3cc47f1a2c61fc290bc0cf0579485611683c30aea48421d2c3db0749484e1ed8717074948460ce81e8a41f18d405482a8859b0f7c166520d87b208bc1f8520b8baa1842904c2c9240f19cc33785cca40b09040488298a40710c42178487084948062189135085d10362ea840ca3ff113c241846ea3fb45643ce51fb9dce38540bc904aa3f3012c0aa51f78eaa1bea205c0390815096e122825aa343176c30f83f90482024401c91a0905f21cc41751f58092094a12dc04904b547ce41887af902e1eba8f8c5b50b6e1c8a583c603160d47be261859aa3db08dc1fa51eb8cc20f5c16a80cf057547a606f811ea3cf0f141fa51e58ede0fa28f1c5790eee127c2c951e187f2102e2ed840aa2a717648a951df8e221d9a8eec4010b0e1614212412381320a5a08ec12303fa04728edceeb02f2418a12cc245009609622cec581046e16728ecc5d91f3d475e09f84e6866f0f5419b51d58f0a20a285ec3d12179474e019840aa3a3100403280eb0849473e19d8b06a39b00a45dd82f30699472e0248256a39320648e3c8d10fe1471643b91c391961ef2389c51b22fd1c4638987110b99470611980df024146d6316867684af091412b51a7848e09ea583c247160d468e1ec836b07ed467e1ec83f6a33707cc08551918e2a15843a25175831e14ba8b4c58701d645a2248c401059a12440358424a2e71c6426f853aa19b15e411590bd0b264326410887d90fe21f285ec22b07d9420e023917100514056386819707193f4e1ed871f1e2719943b345678b02159c2cc489b8d6604fc17d41ed81be08cc08c41eb83d607e40f6488d8b6246d432347958bf2016420c478591861e52127d0cf0f0a3df42dd85b72162093c190831d061e3c4c852908302660bf41c8901523223a543bfc047090307740aa424f849e38a4858877f090242f41fe919e9067132c27547e980d610ba3c2c24f1c5242c43bf8481217a0ff42e785e521a2102c4158785113618748d8904a8f1b117c21847838e2e1d9a3bfc0332161120624083f92161120624090b08a9f46ac3eb44818fd2093c71485cf0b7216d48d18827105220ac417877f0f061e143c68833111a226c3ed8fd3219a153c2278481218643242f290d10e5e1a0c8b950c98b7616dc7be85e708b60c8418e830f1d2a3c4c8529083232204cc17e83912029153e7e9824f234620ac3c2886f21923c4c8d38521219a4344397854f036a3a5422a8430a19314847e990cd234620ac3c2886f104e1dfc42b91a70bce466c0929175026a135c86451a7849e114c218519b8bca012c868872f0a9e06b40aa50b990b623443d84fd3a34620a43c188510aae1fa41278e290b7216d4227845708a2116423890d12186)) (q (ReplayFast.packedGroup 6 0x21ec3d48875101e0434085802d228b02e40ca8091071d19763ce87a30fa2227c32e91450bda22129bec4970eda087c2a4932510ea21dc43d884723861ea445492f312d227ec4b68b8f233602bc05886b926fa4dc293fc0eb24fd4df6068865f08f611f408686910d2618742f780530c7a49829bdc40f26f302d49bbc7a510614dd6418840ea6e70a64028878b0fdd4bce0a392f2a6e312a45b9536f8c224db68a78828a6d701b49a753698086498c0145367a4c602229b2c20502414af638a92bca52308ac9485363808a4d862f2913ca6bf217443c535d883610a29adc86b10ed4d66068810aa6074c0c207456b8ad648429abc06d08594d560fe83f4a6a7216c43a859484eb09d41778028a6a306640cd8028a69f0974147534d834208529a5c23307e94d260cf81e8868b0d1417d47cd8f521f32452c8a50d21484e0ce9212a68f06640a881e6a68b165492b8186a5d34ba429e53438eaa1d129a0c7a511414cfe32a8744a67b1b643b3533b8cc611ea356c6ad0ecd4ce633182baa66f012c89e53358c224cce8a787d4a6632084997c87d0b29210e42187cea65b00e405c532b89b214ec3aa850e8aab1c542aa8744a6530eec3b783eaa64f033c168810aa64b15243b68592a6471d5c1d253218c560a9298fc0c725b94c7625e869ca63721344445319818e4b7a2b6c4bb0ad94c5e118859aa55303340f992a8a50b4a143485315801a20ec20c53138b2a495c0c253118192054c0f252778eee49dc8f1530f886611ea953c779254d4c3612e828ca61719548f25309858e0b3433782a8a58b1c5496252e18caa4b82983c5690b2d4c162b492baa6071f744185301a272165297fc3e92506061297ecbbb069d4bee06c847ca5f315a425d8596a5ef1c8429f52f5810e4702979c18b037d4bc65dd8348a5df1b3c976c1650a094bae24f82d725214ba6219928d8cbe4a32973c5b705f54b9616880cf0e370fac950810a85eb1c6c0d082f5074d4b8e33082d3254f4a9c4578690a5c3125c34f47c9a3861f2296fc49725bb021c08e52db8ae213aa96cc41d0b994b5e02f91a6a5ab0a9c1d352d3823e116c3f352d1a4ee164a8cdd19b03814b3e0af81848adb08c42b6859aa59b15a42cd526f846249ba965c41100da10ba964c5e504a94b1e0cf853ca58b136429b52c38cbe11ea960c18f0a8e1c0c29752bf8952119295ec43f0a794aee11b8598a573110c05552b7887e45a295ac0e1018e047a959c43f256306a4390853ca55f106c249875d0a214ab611a91b2a55708dc8d952a9871e0a4c8b352a7843a4a963bc83eaa54712fc08f52a18f56208294fc0df22cd4a763bd83eaa537011412b5299815a10cc23652978cae1cfa94ad1c50381461632a9184a52721f43fb52918ef60fac947d0c90b254a36068847aa51722cc8dd48af904622ba465c23511954a268e187b2a50f08d44695285a5021652941c7b910414a0643e88aca4ff19d48b3527d8cc60af293dc84708f91f063d487c08f131e2441652798e0614b293bc737116221da93ad1e324e744e40865271897a1a7a1fbc3d907ed49be2b5859aa4db20bc3e7526b910a21d2934c0cf0219499e3c78874a4cb08bc8cf526380b6017410a52618f161f3a92fc1f71111492e00c8088a48b106c288522981a2043290bc04504a548262ef8f54a3ff15242c851efa2f6032c07182c6a3cb132434f51d391521a428e6c66b059146ce25d8648a35f205444051a9827e1acc17e518b892e02b408e51898bb21cda789c2471e2512461ef8490a3070f7c925517f808e46ca8bac40323fd45361ee91cca26b15e48c5511b87f246ba866c5d322990b2e12382ca84f7091c13d4b0d87be482246dc2472451236628c918891af0d7c8bf45af8bb216ba46ac3d121991c4e1af871291a71604922440d80661032468c3d7242d232e2c091ee91930f448f248c387f2474a091c623024523062bd9174917707fc8c148b5808246a2455c6d30de921fe2eb912a87db0f441f642bb87ae0aea14cc24105310a6e120829a852f090414b4873844e2c322c9c5790b2510661fd841886730f5419c4267847e099a131c23f04c5099611f826484d308fc13442bd87ae0af221dc3fd08750cd61ea833486670f54199438b87a60e2a436c3d122350fa61e883e887cf0f441f34825880244d226ac3ff09a9105e1fd841689a30ffc26844d387fe134a297c57b0a5d11ee2bf847a8f9720943e54823904a208a40ac82510292036412880c8ff320943fc47ad904a1eb20fbc87f03ed1f0e43f87c2909b21fc426481790fe21b23d5c87f0f551ee643f87b8801b205c0064803902e200a3eec8170fb91e9640b87a48f37205c3cd478b90e61e2a42ac87310a91e8e43987a2915322ac454484b9156212a3fac8ab0fe9201645d880490bb22ec42e48b191962322435c8cb10d520464658810910b2344442478f91a21e3a434c8d110d1216e468885a908f2344423480f91a2203a403c8d1100d228e45188b090e3228c43848679146219a387c8b50e1d21be45a886e90a722d44294841916a21023ffc8b50ffd1e8645a87a090c7230c4314851918621423fec8c30ff91f4646087d08efb23043be48579182215a3a9c8d70ea5233e46d8752918b234c3a9488991b21d4a443c8d50ea5221646787528e1f231438745b1910e16c2441c8850b61) (ReplayFast.packedGroup 6 0x29fc98453cf876a2d62462c15f0d8e140a408c81111894f362f1840e8ea321e443d88b911521d4437953cba35e16423a8c7510d1d4f262ca93c5101a2202841c09f0492420a9e3c08727614a5610f818f0a8a4a542c853b786be4eda9e2c35f02ba1b2419c53c38dd61bbc86b4e5b836e06e472d53c1a77e2e1c2a28abca77f150c2a48ab4a77b05bc2895313844a4c4a520c54314812f1e3818bc6a77708940c253b982ba057c5a453b782ba4eca09cc13d02720852545ca9b0a2a2a2a9dac15f276548460f4921103360aa29d9c773044a146c98953b1897e47029d7c22307721dbc1b083e8a75b0f6c0ce8214a75706741d253a98ae2032423751299536150c5474345a2520d125eec0c70239287e50f8bf11462126c5ee4a1f943e127c24e8bd8943f28b424c8a1ea74f19d40758492a73f4e7c5c748b38bbe103c45986c0a573066c07292b8978305945e053a58182110c23353a383a645c29d0c09f27354e7e5c5849f13f54dbe9b7840ea73b021c090539b8c560a9a9ccc2a70146027c08f52138786484a94ec22b25394e5e0ce921ca727089c8f58779238e20641f652d98ade1c5421f92bd252e14dc232820509be193c96c848e914b2214452539181a2086c24d9325271f44e4085538d8f9a042a933c04101951efe26c850e81eb15e428b815f24ce1652079c18d07a6086c07a81bb01e603ec3e387b502fd03d63df87bb0f6a1e3c07a817ea70f0144133509f8cea427a9c2c2c704160d42319c63305514e060df81f102fd4dfe0a48219037d4df63818736a5e70b5434841958f72202a0b1c163032a2da2974c16706914b4623d92b7909621ea0ccc19902a20792959c2e32029466e0b2919aa51304cc17b527782de14420cac5670329466e2be83d30d9e0b8c8c4c337101a233a0cac19513f52f1e3b692d0832b2e3c5e3919f032a2e2a8a2c0e7059906562a1819495b72b6c26c87550a7514e620284030a71065653f876b0ae206b45c28b5b033e1c148c48af916b60f4c24f82290af20da45318b51270a0b8c0ae9037095240cc5b980d10cbe0654740810b08aa1e9c29c888509b21b3c5be419587a600e420488310f4a451405c8813032a07da8c4c571033e4c444b5896f07b20b5457c8b3f06d24e148c4815109c214e429d8141241e1d5c1059166a313160c073821523121d5c3378ad900520aa403382c6a313459c166920f04da14e426c8170a13f03ac1664bc797160fd42b8919f23c621d4531835310d221e440483bf16b61c145e38b85033e4c4484f836915f1427e5ad896b12de2d449c2815d05c6427c19b85170d862b6c5be4bc7832e20cc2964bc583ea04325e0c6cf066d2b6e26c85390a1e111c89b4a11a2d2483c93f416382c6284256cc447034e14f2568c01b02a9284650884bb17152b2e94481ba958b1c143818bc48f8304343e081be94530da48cf4a118c922e2a503c7b50f8d27663e481be82c72aec0b189fa91831754207416382c64df44608b8e936b01444da48c18a92478c43b86b9043e470c979887b11521ea443a91c7093e1db4460891d233602bc058896912da2cfc067866123d6043415e869300a21a4430f85d1136b17c4930491d85aa2cfa460c54923c621d4423849f123a2e1439088c0923b15248f18877043e470c0c7938f037d246e2ab853c918306a495b855725d22dca3dec04722f51e1e2ab92b2871f011c0654163a6fa1db40b18a19179a2f04568849f038315243de41638eda058c57189d91596127c38281c10a82150c56e838f15860b548cf9387158a0b8c9c29036871f08a424f8acb256e2b64068865f233e0d4c9c38ac505c60e3c0f8938d0b2a28fc28b8adb0cbb1364275438f87a615e41c68811118a1b0c1e9838d102621340fb847d02ae0594208851115b5070638283d30452127c48e891b0eda15e48f1938124ee21d443d863d0c7622a435c91890cba2b0c067937e82c71db410f854902c628c450883d3031a1c143de8499143e07045038661071e087c2bc89cd029206fc3dd91c3110a21dc36185910a2e289c0b79244871f283c171838d10261f0c0df8149139907068b4927f086610fc1498a29071e4e4c29741638a92087c3b68579272226d44d98bc707a6063438287bd09362f744608bb5019e467c9cb8bbd05c60e34409887d0f8607dc2c892f30382058c0ae8165015e02c428f88670f0d4e5e1b48b2ea72b0f4c407878f071a055c170834c918306348b4927f086610fc1498bed071e23049c9c81710254e462a4876d093e1ef45ad537da6fa2aea9c6c87910ea2024407938d06660e2c3ab825d05260b229c6c80f108e0e3423d8189086614f29c0c70507a62a9411482d5123a246c3b685790b264e4493b8875110a18f431d880f0d72467c1b48ac505c61b341c585b10fda4e041c6537da6fa27ea441d14f11054df69be938d16d14e2613582c9058e1d749c4538d8a92087c24b932510ee470c43c87b515f2467c1a9836914c64e345a853918e9e19f493b538f8292298a9c6c14902ba070c07d817e908711f423d85ef108610f29c5c26b059a4e26105834ea6fb4df455d538786d22a929c2c2f905ee04ec8b9538389b246329c0c195052d4aa60c8838ca31308a43b6859310f622a443b88b110ea203c48e891b0af20f4c3829277231218ec32e937f01a24aa433a8ad8a6ff))) (q (q (ReplayFast.packedGroup 6 0xdc0188de4a7e3099416e8d818ffe1f8a180cc9d060131c61808c9d06020aac69b830d18e132762f191be992b097c3e84c5d82f201da62cc2d504c931162f1803f081d0c061558301193232841b983dd07b20dd43729439197217c4619ccab24152276451889c9857014460943058c3e191a180cc95060a30ac62e83db07b20c046038c9c9827103c8ea80768f231e444184bfda8021f92182c30519290aae60982ab185633241ed83dd25122ff41ed83d9078e078c2794c27a81a227c3234bfd98ba0c7c64e42ab87b60f7417c85b722ae0aac18c825b184d0aae1ed83dd05ee0be42db85c507be007c15586a127e23164a218bfd04b631125fec25b07f20dcc11f8c3d18660a1c30f8bfd18aa10342f8926c98b33604a258c5907b60f7417c85b704b5512e1fc915706e630bca048c33289630f49f8828717fa315461b8051081a17c41578827289b44fc132544b8632309aa24c5731551510e60985df0bb232846c0cc4528123662609cc13237e3602a1ec40f287746b4321542f881e1e2426a540d905e463a981c051286136066c08d92a2af0f6c1ee9288a2a320c48a5c7dd10fd36066c08d8d807e4c0a6c0c3db07ba4a246bcc32118e116be30f85ae8a9f153c3214ca58d06183a611c6f10c21300e346860e86e70dcc6018c13849a50e21b9cc03049a50341b94c0386e650ec601942f194a300ca1e94431af200cc01e85db18462ffc1b9916f182535e6a1e83732822364c6bc8455085935e61b994111afa35e4652861d0bde300c8a58d8108be363468a85d10d0a183c44791ab0e5e18fa8a5c4732296455c8a85443a87a300ca218ca0a87b0dcca1dd43b19420dcca1d8c91194a32e434285d107ba0f7c02f827f0bd232fe3078cab912632a641791ba994b300c1b99411287a32e46528cbf0bde5124650845b08c217546548cab08e632448a8868d22be222c3075449980650f46158039194150bea178033005a3112a17cc1900722ff23cfc4bf02411e1604980b50f3e1e1403a542d8bde183aa11d4231131300ea1e8c031941287634e811f0d1a03fc50e47ef8fde1e8ca034c0386e6300ca1d94391972103c414914f287650b4a178c98980750f4601544185aa0b5c533543da87a0dca601c373282250e465c8ca51922300c2f78053118620c4414879b229e01d4307944102061a146558461197d511e3979176a88b0d6c4f55443807e00cc6015441992203ec61554318066103c8ea8074a84f00cc41888290f36453c03b835f241530761af83671689304ea1d8c13284e50c460e936ea87f50044495431a87600ac01e8bff227a16dca188307181d4ff61ed83dd07be0a949fe82a2a87b5044217943b85064fb2a1cd4390bae175465054399b26178c65c543790121f1aa1acae705a22bb2a19d14f0c1950c61ed83dd02660bfa3f8c2d525e61fc4468542fa82232949fa86f1196150ae0298076a84f1bb4609540da84e50aca1383dd07b246fc64a8307193250b460180330d4e0c2c64e940d0e4a103c41688a327f61b02a16c28527d94c0e981887ea8573284a14c30f1a6d509e1ed83dd07be0be417b85bf003609faa12c0910169508e8a7860e983b50441ee83df0bd217bc13f805f1839508631a80a90555507e4418610a83b4ccc307541b8c3e1f42a0cc62308754cbe997880aa82f146c5f04a2d8a2e2faa511c5190a36288a513ca27139a145c516541587ba0f641b854138afe03640fb541187ba0f7c9ffc60300d609fa9fec5bd003209fa9f9c7d30fb61f5c8b087a3235610ec05a849d0c85338e0be807699bf1a0c3214cd18132188c21e4ccd812602e2664c3db07ba04fc35982fe8ff31fe44674cc58d3a118434c4c8b87b60f7c9fe4c6196d20d6c5a84c2f87b60f7c9904c0783ba0f1a1b9ccc918c2334466493ff281a0dcc3ad83db07b20f1c0f1873e86e733149ff8ce318c24fcc64583730eca08440ff8c2f063233341438c070232337c34c940f81f61a144fc540d87b60f641e4540b8ba246c29ffc3db07b24ffc1e48cd118c14ffe63093f319164ffc668c31f19a14ffea0483db03fe081c1ec873d27fd50262f2825a99930f741ed928919925024a0583db07b20f1aa05c3dd07b64a2466493f31916012c3ad83d9227a1794a0481e10e7e0f22a04c30b19a1501e04880b8a40b187c90253f3a7e60c3c66454058f421f5aa01c7e708495006417840ea7ff07941e353fd813e0a8a175c2eb0fa14fe63ea914f0fae46ac2eb868527f14fee3728374a7f3190c2d1860ca7ef17bc0298418a7eb17bc90553f387b60f74944832118c14fc61ed83dd05f20bdc2db801304ad4fbe3b086f686e74fbc66483dd0ec20f641838ccd0dea0dca9f7c3db07ba0be417b92890b6e004c63082570642322a9f6c3dd07be09e602f8278a5e7198497948c58a3223129f5c3d30e0a221238dc779044e0b5c38d51bf807e46fa9f4c249048e0b22358c4e50a251ab635886ac866b1b24171835906694f9e78883211ef54f962549168a677036499d52d1845203449688594a7c7031c11681e8a7c30144019807723aa10229efc6c702be1dcc11281810f621ed442d88790a0a1654208849708594f760d487210a75037606d80dd00514a8695083eca7b71b7c1a853d98eda150c2c953598452126c9ac53d78d9e059419c53d584664f4e1b7919ea7a3) (ReplayFast.packedGroup 6 0x161c30b861d086a322422e8b6f18f220a4428914f01aa16142c386e9094a19e432c85b328011ba66d29487093e182c28a8c7e887331cc049803901aa175463f840f104e458421c8829229e161c2c28c752492318c6d28bf90b0215dc3af85830dd21bac37a8c010c162fac213849918f11ba62e98051005a024c2078827106220a489f91610f36453c1338265087a10e403a86110c1e1b2406c86610c4203f4374931b08f92a1e54384f49b4b16142c385f10bde318c6cbd24918e9357637686eb1ab935d62d485a328bd33763d8885b0a0932f624d80d104524c040864c218b0a161c2f885ef17c7334c9248d7a951f51cc6514a87997a03543af86f5184235fc6c586eb17c6334c5438a8f1b152a1e2f8823f0dd6174c1fe85231b0e351c54386a1283d2f8e6c586eb0ba60ff42c285830b0e49246bd85ef151e148c6c3840523ae351c69c8a870d42090ca0f4a8f8b0216142c18be317d6145c5474c21997a03542ea8039081e209c4188829227e1e6c3d2914f1aea1bb437586e91aba365c2f88da518420144a258265184200e406a85d5015a10c424b860f00ee50c40ae8221030203ec236866119b936966d18cb5061e34ac6a04da380860a1c1294d979b5a024c01c85850b0e336c924842f050a48dc07780b49aeb00e42ea840f1052453c5ea920a9ac316142c38cdb2492368a5ecc42f08520a1425f923697ab17542d285f10bde13ac01c85850b06161c20291d7081e20b445186c10e5e2f549248da71a7651cc1878ca697ab33946659473061e3232543c5810b0a161c21a8bd917aa145c5434d478b0a160ca3a4cbd81aa174c6438cbd1b1e103c414914f1b8e1bac9054cdd8f6e18e48e94cbd8072363a643c5850b0e17c42f78cdd2492369262bc03901721e949ba4c258c5619625fdc13305f928fe207803722a128b6022913c93b3501c9bb91e0919b15d40f340d59b2e035401e8c870072315c4668d610626452451f48cd8066309401f8cbd0072315c14391f481ab370426584fd01a911de3b9859124721bca06ac0d51b82132c27586bb08ee16042c28dcd0a32146c2b78be681ab321c6e086a5145a177c207882d114620c43d2882710ae0fe423b8bfb0b0215dc3af85870d82505c6eb88cd1bba1cc46ba81e11b9a1bd46d78125026613546a3815f0a2e090c5ec8ae101aa08640c789d89b5f177c8fc91bf197928fe1838317291523366eb870308ee1d8c2c0875f0c72117451f8db90432063c1de81bf1b9a1bd43e188cd0e6e1dac2c6869d17e128fe231845d08ae315c6dc8daf012628fc05954178b06161c29185470e5e36bc6ee845b0c52113c62b808b017137062c285831b8210148eb8d470622321c09a9496945b11dc2c085850ebe160c6e686f5282e28b45f154178b0216142c18519282d526e0af82250a2e1db492c8590a9331504275549789ce16dc18793371979525603091dca927176c8dd5481904e46ea8a4c1dd1ae934aea4884ea952f11742184a958bb6446a548c89f105e102a546c7a322912a2e2c18587150302a431a844e947f03fc6954909899613f60a184f088ef11dc6e644fb8032032a23bca810ae22a2c2a0948117f615dc3af8a8d0dea1c0c5438a910eda145451f8909031e087c1de8a951b8213c427e84fb028606fc3dd88690f1e221423b852e952b16142c191d709d2351c1888c8695231d7c37a8a8b0e4a16045484a878b02161c54340d581aa035c3be4a8b950216042c2875f0ade2a5c6e686f515152a1e5418515150d2a362c08583151a52043af8dcd0dea2a5298fc4bd263d523e1c883c89503375c54085810b0629742a18a5e95032a045325129a92213ca540ca811bae1d641098201041244a4643948f197a1cfc9649409050e315c0f28d2b023230940da80fb1371523e8948c87061a351ca4794918b0a160ca3d548f89da44a68948dd70b0228dca47854514bd523e2c18a5ca91b0e441e3548986a20dd2894c759225232f4a39873ea25344a41878d46a25344a41e1813305fa16dc99b8cbd0bc246fc6cb51298eb21d0a54ac515151d2a065408d61063252246434a818ebe1bdc6eb85810b062a4489486bb1ac208041b1919f15012a4654b86bb152928ee51d948d151a1524548548d8a8a151c54b548b9a8e51f465e533981b24ce2a44c7590e7e0c5ca398cbca3e747cc0a7486390c620a2a43c5850b0e126c5b654858eee127c8f19281a5021a4aa41d1e126ee515a408c70d10224acaa40c58514b551c66288c570dd651c2a3fc5850b061a843528c4d28eb04d427354718baa51c4449882f28ea103aa3ec13323f151ee20291d6a8f3179494d4c598c1e316403a5477989249246185475807e00f46168c2928e7179499b54718baa16142c393f51892492489d8c30a8df17548df546d8e4206a41d2546b8c3a51a62ed943c948313049374a3d848e09141454a3b9476290451e5467a6da183a511ca23144d519602c8264a8c703fc05a54618d9246229f9c0930c3a4fcaa2fc4d5001610628dbd1b719bd517638a8536a8b74ccc895545981fa02ea320c5a90c81515e04980b4a8ab023c3be54538be2014413254518126514220bc5ef00a6105aa28c61d0875513e19d827ca89717c49c354438bde1842a1cc7e10f01503619d82faa77b1b849de5401884a01842185147812618748a3843a9bcb)) (q (ReplayFast.packedGroup 6 0x353c6c38d7f1b0a1a0c1ff861d0dee1bb435289b30b591d662e88bf884b3082433d875908be16142c3843128020a1c2d982588eb3117c214467b8412001406a875f1852183462d85d10eb23124a3f86f518a21bac33d868518711d663068c5b01aa16142c39249186217442748c4d07fe311ca3f94810be208fc2e887d10486187461a8a8b189519ee2f784e9189a0ffc2c28c5109f2182c4d4888b22be215c6ba87d0848709042e8941a84131d64121873f0f8a090c002867b151e2a6c104820107ea28fa104c7630eb2084c10481dd04b647d48b782cd079e0f342da85b706d247e4040801f25a92a3e5478a9b98a61cbc62d4a8f84022a6c1008a8e95370fc451f4a8f83ba467c1e74a3f951e1cbc3998c5b147e35da547cc531bb21cc46b88a3f83ba0f3a50ec13325ce4cda4dbc2fb074d19ee3e28243000a19ea441c1810e5b4a0c1f4467b8ec61a6406a82010ebe19ec37b919f0e5a343c3768bd106c22a6a396cb910d0a358c3768b928cf745bc99b85cf0b6a16dc6a3867b1bb21cb4692467b8cf6084c3b182cd110630e46978d19198e348406083f90be21a94153921b19cd220e2c18587170e220c22780a10e5a316a441c72d1b62148c6e147c59902090c644872f0eb21cfc64480d50ec631ac34c872d8d0a2e4233dc5810b062f9c55e460da8e2311a2d6c8830c19090e00282432812311a121d40928e1001606a8005151628fc12184530b5a1cb433d9473191d1cb601c8a8e8cf7114c33d9473195919ee06a8a8f118220c43d2942501fe28722d6cc6518f231cc2ea8039081e20c43d2942501fe31aa121c5ad0e5a001406a8a8b18ca187c6d285d1080616142c18c7309e20fe420591d7104e090c63645ad81aa1cb42e88005151616b42748c7517aa0354002872d0b5a26dc33d87c4958b18ec30547c58ba200e42078829229e2a2c375845119f61a0c30a467b81aa1cb42e88039000a16b4207882b235620c43d2882722b20fe463a85410aee1d7c2c182410122187c6009205016a446ca0386430fa21bd41e9837d158a06341da821b0cf61a042f681bf0f8a233a63ac4e90b5231d435285d10072103c41591ab19be11446d949b789d226dc3528dbc98eb13a43528d86936f13a42e88a8b136e2f5667b8c211b0e090430f83ff236e11446c249b7951633fc1fc85d10482187c20588270fa217c42f78d60911b4db490545ad81aa2a2c63a85ad19ee00e42e885850b0e103c414914f26de4fd42f88cf92492330a383c72f0d8116b663a80d50ba2090444685ad0b4a1a846a389b70e0e361a4dbc5a50ba200e49b7488d98ea03542e887590ebe1cfc37a888d19ca2f54643488d8c3e09042e88c211b1e1cbc4db888c8e0f1c1c445861099cb0fe430f824118ff49b42054c75951603543758cff1b16371c548c3f9152216ba600c61f048217441fc840f104e20ac3e891ab0c0e190a396c0d50e5a2fe62ea8d9a8e5b1cb401c8d9a8e5b1cb406a47078c3e1c1a5f3cb8d0a8a2e1a51fc03701aa175c5f38831081e28fa5f3c0372296035251fca3f1a312a1ea0e912a947f00dc06a85d7000a160c2c385ab0fb61e8c4178a3f0c52114c227840f0116518c6c24a3f800a2a2c06a85ab0fae46ac3ed882f006e175c2078d9b19ee187c8d84005800a035e06a80370bae28fc06b47cd826605522d5c03710fd035e01b85d71842362c3758007a66a44aa002ca8701ae16ac01c8a8f01aa00e42748d9b1b0e174401c8007000a35fc68c8c210c3a46c444b87078d4a1f422d5c0d50b561c1c2e9872d9b36103c414914f1ba616142c386eb24164fd42f8872c8e0f2a1c06b80ad01aa1d8c3af94730e0e1bd43e682130b0208042c3845d023e287c6564a1da8e6324a3e6c45d0d391cde2ea80fb26f516ae06a87370ba2168c2d5861d1a3a35fc6d6868508161f06375943310511cde54380d701aa174427487371b5234746bf83ff0d0a50ec20547378ebe2a1c06b86f50ec618e434c80d50ba213a42a083fd01261f04207946b0e6e209c418882b0d061a1433d806d22c21e948d58d2128a210f4a2b80b922a614a406880f9085e06fc208927b0f751f062e88d871842362c68c86a50dd646c4342889713661f4239bc0930ba2103ca358827106220ac341868522c21e948d58d2128a210f4a2b80b922a614a4068821b0f811cb66d3924919c91c1e3758cb48dd318ac15446c58c461f4223ac5f10bde10ee6469249194d035e5438c7701ae10ec63c847318f202b406a8763042608042c38a1d18d510ee639803901aa1754207882b23561174644861d236231aa21cc7cd0219090e12186a70fa1035e6398a870ade31dc01c80d50baa103c4139161105e31d454384390b0e16149248c63047e0ff46d28bf9015a15dc21d8c6f08ea3224234861d28a2125c3e7911b28d61c1c396867b01ad11d6414914f1b4a117463c860f0d1a31aa21dcc77007203542ea840f104e45844178c75150e10e42c385852492318c11f809307fa369437487cf087611d463b80d5007251ac3428c6a81af20a48a78827227e18443628889109a11f406b80d904c911d638383a91052453c41887a5007217540498da517f215042c085850aee322422e8c7908ea184430787710d8a127444488850166205c463818f0a5a1cdc266849917cd1ba601c80d50baa103c21c8c750b02) (q (ReplayFast.packedGroup 6 0x36ba6e6d2171c7136be57d8daf0ac615c42ab8af5153a2bcc10f8bc69b5f3c8c75181eb21e606d454e4d9f8eae117c3a28daf23ea331c7da8d9f15f62a746e3854923da2bd26e3cafb153a0eec5764dc3998e3e426d9c72f1fbd307e19d8c1f289d36be6638dae9b631cbc71a4dafa3ea3e426d2cdaf0eae343c6d28db31b7a1a146d88da1972236841dc83bd16ce29fc55c4db3850a0a0408e8e011f5e503c7334da59b6236946d98dbd1b831a143988b909b432e445ac8da1075e49345b34dbd8b9e3fd47d785f1050e440c7248c598066332c0288827106220a489f879b229e31626dcc2d50c1d36ce14282811f5e38043428b910e6a3eac22c8f951f46332c30e882b2356502a6d8c5cf1f1243a4140828721b63f7471985f111864db46ad4daf95ee1a148748faf04a6012c18f8f2e9b5b0b048d38019054d36a63ab83a107460b046d3c0a7054d36963ab8d0e9b432ae49e78b909b3f031c91f924d15d912468e884908e6f00e439b4d9d8baa4dba6cbc225268935ee3ab869c81eb089407a4275849609d2316c62d22e935d62e4914c99531b646544c73844e31ca383c5d90e0d32962e88ca49ae300b4a2c4cdf8ba2337a6adc5d11ab52f1e2a18bc69ac3126c96847f18cc21fc21a2c067068935763bc92e29aa7089c97241c18766070246dd3ed11b5314610f8c50986b08a461a4a9b8a2a2a6a6a3c037225534be2ea924e8f070f6c3c14d258072103a690c5db22ed347e2e891429a3b0f5ca094d1b85ae4e4a68cc5712621343e2b7929699ff089c9934cfb84524baa67cc7730e2509c60b5827099cf00fc6f246b18db21ac2672c21d2651338610f932499b7157495e440b87f2102a091c241024521b63bd886c895712ac61c42598286096221dc43b19c1336681482af1fe5335e0fc8205023d3356125824919a70f24667c3cf033a0e9a665c5d51185331e3428af69987024430f82969953172c2e491370052108c2884ca7888603942474c8f8dc249da640c55b1901323636483369913027c04d9166990f164c95b847c990313640cf853a98f31d743ab86b5247531de10181fb03c90196032821484e309c41a74c7581b2198c23f4c7385a20f9c8e488d098d717c41324c6586420c3c7804c63861e0c847824c5b8d5a0bf2629c58701c20852628c5450b2123fe47e88ff0b99312e4d585171361312633685cc9873154c2cb4c3585aa033c24f938f23c523563bd88d49863034424e865f08f930a604f82a898431d5c39f4c038cbe5212600c21f037d2f9e114849b27b12f8e16b89f697ab220441190bc97a30a049644a9b8ee608949a988c4951f0c841888c96947f00fca1747bd83ba1ef2362c41126ad1a5e3b992948b4f0e441e6443b99a617542d3840f1052453c21d460b803e004c065443b88ea10ec90545a7807a00fc1048c8c88771bac66d420f841e169c5ea420f8996083c21d84fd0411169e107843b041216142c184050c1510ee2c28587087510368a58894841f1a5c5ea83ff041e2f4401885a722a2103234bc5850b0610148eb8a3e8b830f0c3a145a78b0a161c5f1423d806221fa107c20f0b8617042de84750b0a161c2e986970b4e49240308cd30d8a050c104823d191a28fe1878be68d8b16142c1847309e2182e8eb831117cd08f61fc8005041211cc5478c8d008604cc305823d007e00a466b840f013e209c3628cc28d2f16142c186a50d4e2f548eb8be68b4f169c6538cd5041e16fc34b85a70642329a34bc473061e0c5c5f38a9b067602022d3ccd5041e16cc141929a841f52541078be718022a6c2d38ca70c1b0c6410445a7841e2f9c6008a9b292a11d42eb8d7b007e3584378936e841f525466a805f041e1d7c17085a715360d3413e82830606329a2d3d49519aa0a1496b831119aa0a1423a8763042600141048473151e329c34b85d71a36459c6cf860d151619ec6d38d9d111e46ac8a144758bd217c42f785a717a2525451f820908ea167c8df8c20980352546014a3f8be217bc2d38bd10bd23354600847505064a6c2db8319063e0c4454d8a3f17cd3006186831517ce300454d4c0989ce13c22d3c5ef0be230245f383110b4d307e00d82fa9813524427e85a6947f1d8c1098cd51ad20cec17d82f900360e448b3827e8b4f082423a80310b4e28fc2cf91bc97cf16142c38be698073354600c28500be513a5fcc82b235618fa5f3cd3b2492332a5eac5850b0e33649248da097a316142c38c1f2492302254dc5850b0e354c9248cce8c1b18341048a9b04122f446464a9b8b0a161c9248a9b194d2f461878cca95370c3c69d4a8f8b0a161ca3b4a3f881a30824d9c28524451836a48860d08c613aa4ced13f0f2511d62c2858708e91f1612082af02451d6604f82a68c1b00143064697822a48da33dc5d71805182e2c185870142113a239c20918be0354a378c728413096430580d50ba6369433d82090ec61164231845f18ee31cc644869718f20ff430e86830eb216142c3823f133a318c2398d968eb332a43e7460b8b0a160c35286a718f651ec63642598cf6082423180d5041219ec3ac825908be1f1430589b31ac61bb4619460b81aa19ec104845f0eb209643e2860b136716142c385e913535004214460b8c161a143418d1e8c1746ec414914f1aba182a3e2c76308be1a5c22c80d50eb213a43af8d9b1842) (ReplayFast.packedGroup 6 0x1cbc73d90f101f6117c7504dd38eba38c46e98b909c63437c44f82871c6e0a047f082510b9e1a248738e6305a60b5c7208e309c03115470090e49c83439c86f8e3700663f84028823f07f21cbc8788e7308be39ec7208ea10b6a16cc22884af21ca19dc049945705861e7408c877d045a04940aa4e7b8eba1aec37a89fa9ce74074228845f21ca3a8409191fd28ad398e34490e7006608fc1fc8b6b0c761cbc35c86bb23c243c45b488271062117c1b687d110063a845a2825f01f60b6244fcddd1cc62bb444f8af70d120b5c7208afa9cc7227c1fa823304a647d40228ea118b238da720d0df1e42439c397803d231e43c4418845f08a21e94750945721c9378e20b90f51bc60c4c86b4de3882e43d46f18e411f6d1a3e34786f31172229a722c0df058d39063ab8741050e394c12882810b6e1d943ab87630f0a39146f48e4105a60b5c7288e6305860ee44fe83b7063e0c2c55e8f35214606741168081067a0852731c3a5040a0b1a728c3b9168139161fa924d046639148bd8ebd01f627f41de89d09c8b07f40fc8ffd0eae0b1c81683a5055e2ccc1d98b409c832dac18f830b0d763cd48518b6906da02026f1c4171bc643d2719c87b11521a3a6f1c7570e82227a20bc4171c66378a71cc3b9172138d61688b3c9c671a143ab875d0e821bdc707cb911bef1aec5c74de3882e1d7437b87570e820fcc6f187850d1a37dc70783b905ae38c625f89fc9c1f2dac705c6bb16d137de18990c69bd337a41dc83ab16b937a65aa83b316d5378e85486ed1bb32da41b08a629b5308b4090401b8b6e16d42d987571b520cec17d801b034209fc16083a49b832aa41698aae9b4307e41028118994b04dc17d499d80660144a29899d00e9316607d89da913f2bec1dc83bd15da493454e4417882e31646e0889f0d1a368434685b50b9e3e0c6528dfd050a021c79d89f91b7203fc15682af1cc61d647a24ca5999620a4415914f235632946ebc5a3281537061438dc09ba71aec6e1c6f5171d370624b84309b7317c46dc489f8d1a227c6d08f90913f0d4c2e782870f0a227a62ccc59082d36e6307888b112644fc4178da5a2ba103a663c0ff13f131663468af6882f105c6d24bfda27e514a44fd0e11fc6316471c4417998e1d5c44f84170d0a2ff26d9c0391b63519c2074da18eae2ff66878da08f0b1d5c3a08da0882f36c444f85cf0f0a39bc5fe84511f4e3e7c0498039082e3d0414685f1084e3e8402c840f104e20c4414913f0f4a453c6358db901692ff66d8889f0f0a39bc7da8db31e820a3473785b50b9e16cc7cf846d0072120c33b8427055a3e8402c8bfd18d536ce0dc82851c0e03ec01680bb0f4a20c46658f9e9b3f12bc33b47858eae0a0414387411b3e11446d98fed1d5e390487e80fb005a01443c24db388a216dc2e78db318b237646f48e450072024c6e188311b821e945c883bd0171370e2e78d249b8317c44138831227e1e9405a82d504c60c94040830b1c4931662f88c589b6739ec7f887371c1d367e2db85b50b6611b42418677055a367c6d98eaf1c82442c07d81b90e6627f46e98abc9b6717c46d98ccb0f22514a6d9c5b70b9e37646f4830b1a4a38944138081227e0c941314d9f9ff6367c3998b909b63227c3ab845f0e8a37043ab845f0e8a115444f85cf1b623e7c7d384171e820a34a4085b522b244fc3e28f4d013e0a9c1568c6b084e01647d044178b6a16cc1428e071996209c8ac915f1b6619dc2388487082e3e826d9c2ad0582048c7a64db18b6e0a0414380491b42117c6cf8dc31b62375c18f830b1bee36cc7124dc3a2161ccc18f830b1e52426c6d9c13301020da45b5815505ae031c4fe4db180a200cc6658827106244fc3cd945305aa01d26cfcffb0e660c7c18584bf1db63f444fe808105ae0da45b5489f913e370c3428d9f1cc636c479d828d1f0600e425485f10b6a173c2d98677084e0ab47c2805917fa09926d8c2851bfa03ec25f89f89b3f1a143ab8281050e1d045c88d9f08a236c42f88db31bc638bc718803928d536ce2da85b300a236cc07d89f927e212bc15686769b673a6c74e803328d536c67398fd91fb61cdc7054d9f8d0a16d42d9846d1b6636c424185f100a219dc156826527e21f9407d882f19963a6a44fc5cf0eae117c22a87451b861a145c88d9f1f063e1c30e940b113e2264417914f199637f41428f3b1b9b17c43074d9f8b6a0a041438db11b6617c40288dcd1b3e027c15382ad04ca1f943f1882f2356332ca05861d21b137362f882af0c3e09948d2940a9b870d4c2e790e11f220a1c7f18e390be2332c0288827105250c489f914f1b72514c6358e3900b2109c8714dad8b6a16cc6d64d9f8e5e406a663cd9f198e370c6e685e69c03187454a4de59a1e2bea6e6cddd15ee1a146e692171bb1377602582529baf1ccc7284dcd95ee1a146eb85b50b663abc73d8ccb0be2014441384a9227e19dc15682649b87367c6e18af70d0a3a8c6e68dd781f6371e25f89da998f1d5c6638d0f1b8d1cde04987369b8f367c6eb85b50b662bdc3428e6f1bba381c07d89db095e19dc16281ed023208b46e34ddd8b6a16cc02f92d7289e0b046d48f731e9a0dfc5754dd78eae485c3a08dd69bb30c7c6fb4dd795ee2bec1de8a9d249a2bb4169923f15ce374e06f8daf845a0462663cd9f0eae370c3a08cc722de))))) (q (q (q (ReplayFast.packedGroup 6 0x4cc5fd80dd05f6465c1c9848104e24e240aa80290cee08b40558483023d394e3ae86f71ff6094486b85b71fe63af480d919f03f640a41a782831cc6394c07d8365137940a618383192146020479a501b994a0d8c7c24ff3a1ae3e9c7f94ffba1ae094c0258ff386323cd27a6cf4d1fbf3f7c7398b8e9fbf1d5c35d8d0f17213d367a680ef1fbe0a1c72982811ffa01448a085cf286136f62dc85b50eae1d8c3ae80df1fa236f47804ff18eca1d8c0ee91789e9b3f7c1438e5305023ff40288251228216dc2e78f4d1d7a03eca184f4d9e9a0da47d38f351f0e0c448514f8785f20bec1df8f869fc725c433a81629e9b1d5c7398f4d19493f7e3ae825323ea011475e8e5301f6276c7288233082d36b62d987571b5a513c1d34e519ca2082c08c4fdda38204847edc0e10ced1cde1e08488835706ac39b4fd181be39140908c29072207eca444edba48e43244364e0f8ef64cc44364d9fa2c601d239bce73171e1d5c35d8e9d1721122635d8b90835701ec0d584890e6e2d76022808704a51cde24492510eba1bdc244868b0d1a16dc2da85b323ea0a3c39b8b5d1b3e121e3ab826b090e36f622f873e8e6f1d5c5b482d3167e09ac2438b510e7e0d5422f90c68d1708cc8cf44898eba1bdc244868b1c1e467c0fd873705060d3c6de8a6316a20d5c85b8fd71d3200e4724c5f11b391cde244868b0eba1bdc346828f1c92398c5ae84510dda42dc7168e990e6e4302731c9fb12e2298c1358b5106ae38b407d8e989c931224345828f1c1e467c11783f70eba1bdc6108e490dda1aec7168e9901f627f2724c97115762e4c5c58a6304d615245a8835721a9383e3ae86f7194a36f69e186ed049d32965b4870f85ae27ea345c75d0dee1a2c3468af9113e276c9e183f7233e0b5457a821703f62b9c2ca8a430cea21d4577884718621044217806d24564edc1a78ae889131d7437b868d0b6a16cc02491f509120a0c387919f03fa075c8bd82c70cee25c42548b5d8dda431a387c7571d461c3c39f81e323dd1c3e1d483cf1db61e12244d1f500921a342db85b50b660a3c244919f03f2075c7d380cb003e028438782fb04d619dc95f845f218e0c64797470f809245ec3ab83a71d3a0f32244c7571d4609ac16084870e7e078c06583c7003e02744db448785821d5c3b1875d07920f3c0ce81d7194a460a0d5c07b0b6a16cc0d582871c1e0fbc6de848703da047408c84890ced121e0d5836906de0fbc14383530d1616d42d9865b1fa21504387867712e2121c4f489eb137a0f5c36486eb0d7627f42b28559078227dc4fa89ed0af208942c8870d24d5121e3468e49090e10ba4bac14927bd25c648e89fa8e1f19d40b186e70dd61adc35d870f0ade27f2387c6070d161a3432d856f0b6e173c4ba897116ea2d4c5328b5d0ae215fc06883d502ba08841be8abd029206043d888470f1e221423d818f0b63188438785b082c70f841d489fb14c62d445b9816302ba15fc1e283c11576398c5ad4e499d6a03ec7244fd183560da41b783ef07c20a1c1a983a91842058c7e88fd98d762d0416a89fc9fa30ea41f08c2102c61a342db87570cb619d435d86eb13fa2dd45a98a650afe03441ea815d04422d741df8abd029206043d888470f1e11ec0c4818f086614f45c34b5d96a60be45ae82e31c4a03ec749416382c62e4a6dec07b1c1e36f40d58fb587de0a1c2da85b3276219dc0708fab895e04826dec1ab04a20a043468fa71b7a13d27d3c1dd02aa3e1e00f80ca9c1f01ec0d58287050216d42d9875d1c1e39cc7c38fa3823a367c7d0ce4501be04641ba81fb045a52341a84f878eae3e1416b8f4d13f53e163ab8b691e9b1aec3c28e9d8ade1cfa707c07b0356094414382810d1a16d42e785b31ce63a740778e0f0cee12d48818ff526063922780c3c9079e02f47804e0f8b7216d43ab87631c8a037c614809f1e02383c1e74f0183ae4eb45dd83749d3b06ac14083a91d3a1c941e78edb83ae3b6c35d89fa9db70b5c35d8162994b32941d34ea39d460b5416989ee9d472cd416b89e89d3b1a343ab87851c1f1cfc6dec45f1b791e165b582c585ae27f20d5d1f504a601143c283ef1c1e39cc129800f0f0a0fbc00980110b6e16d43ab875d1cf62bec39f83c507820aa417e81ab2612082c1a8837683571d943ab87630eba0b141658341230615740d54e7b8d762be2739c75d0de9398e0a480f29c1f16d42d9867715ce0b544ed8de381c204623c2c75d082f1bd41bd407b882e378c3c2807a9c1705bc6e9c26b069d01ee3ab875d0e821bdc707875d0dee0fcc2dc87571ba6382c57d8b6b07c60b4c16b8de9168227f41db831f06162af478a9085275604cc160829d00f60a3a705c75d0dee1cc46e9c3f3214e374c5b583631725374e3448dd305ae382a6e9d0e70e5e43c422f8ea108a243946e990de9ca316d42d987651b42046462980df0ced1f8e3d087e29c832bd4521851715e11e163c285e681771b2437940b78176000c05b4e3189362dc26e9c0392905227e4ed82d715d91e163ab8741113e0a1c1a98dd30f0a1a243438731061638c41b791ed07ea0da45c98a65171a085c5a9851b02ba4cbc6464e3196d60b4c16b83b71ca227f455e80df1c0308b406381189ba7227c1438e371ba60dbc1fa82331c1e437c019868921ce38c44fe80fb1c023a82718c68921ce) (ReplayFast.packedGroup 6 0x60e0c381ef0305452610d854919c2070c43c887701f61ed48e19380a28f07c40df4e93861e3a4a03dd1b900f5450e3ab87630eba37fc8c15141901232320e1c54919c247140e1513393b612745774df59bea2bda44fc89f15ed07063b681c0a23749248e882c697d32fc454c851717d144460548468941f02a422749c1941e0d941ac89c0941f283c1ab89cca2171a1474b50fda1fa0d941ac8a76a1fb2ef41ab8a9893c327944f090f38932278a871ca7d06ca2f32863d133218e1a1486250db949a2c541ad8b0a9fb716d42d991e91fb6047a86cc22325fd435e14e83c89c87027472150cb98520efc8bd50a9a3520d42851ca4d165e146458f50a1850e485a842c4dd005140a62ae873ea02f12fc2184ff180d6469a03cd1d500f137fe0338dfe9fbf12ec218480581c620127eed15b0c1d3ed60d4819f07990e4e1c982fc9f47089428d815d0ee63e8a7d3c5570cb93e8e2ca88791f431ed44048c8d06220602797c68522053cb67978f2c9e6b445434291169e5f1a343448f349e5b3cbc3428f2c9f0f1d7437b47378d921ec4403833705c61cdc5ac4f858a362e2279cc773044a146c2ca44fb801e13ea799c3071ed53cae4b883651b7938fe1b28e3e9e03297c75ec51514b53ace5218e7986ca2be2731caed06c2290a72ec51b0a322de2727c3111e71391e5318b8b0a2e2df23c8c7911a5d390e0e580ca9c23011c7d34e0f8b6a16cc7ee4e0d8fd6099241cc7e510721e526c0c2651b020b626ffc34104f937d64ed82d515cd374e6fa86891ba537d67db868d1f5d01ee03d85e69bcf08ac7074dd38d0a3eb26dec9bd05aa29426d6cb3105aa27aa690ca5705a62942241c48316d11a1e5b482d306b62cfc1358b50890f0d74529448385a62cfa240c51b15e911460819430864700bc6ff4263872e0aa203dc07b1fbd06ae1118ebc80f712040d5807b0b6e1d74344868704c61bdc19183f7233e1a2c0fd822f090e09446d68e790cb60d9485a90c50d7636f474b840b105646ac69090bf0906114461089fd171a2dd428d8d609b7b3e9c22f8f151842052455e4dad8d0e1a244fd89711716298c55d81491b5a0d5c6e98b509b5b42d478a8fa702aa3a5c0928133026a102c07d90852196209c6cb86a710ae145c26a448784a647d457c8013009601146fa8dad13b50c8e13181ab0d12120403d83a9064603bc6de8de704a238342438e3f0eae42d470890c4890f121c71fc36314ad121e2da90b5218a1aec08a84871c561d6401990171c47187c54a4e0d81de1a243ab8365216a43147068e119d2e00e420588310f4a02dca2b81ad217e0f3c228873e9c1b0d9435d8689218a1a1c3ab8117090e04447c28ff105a63c545a0814928921cfa6f3c25323ea3fcc025804501be046410b822d14860d947158f15029205e45578e0f205136f63ae86f70d12298c3ae86f716d20d8425f90c4890f16dc08a8487051d18b61b38aec86471d7437b87571b79098e0d5848100f60c8c316826298b31d943b182fb05f20e4c09b82148c5b3ed462c426398b20da41b783ef04a20a1c14083530eae3f8c7118e0d1cc638fc3448e470b6e16d42e785b30d7639746f3840b104e20b4415913f10e246ac69086471c86168c30f84831c2219dc05482ad08a218b41318e4f0a424edc2a54e5d9f4e3e1c72e4e2386a60fbc62c836f06d23f8c7118e798eae398e35d8d0f14c930ae0198c2a9c470d4c1f78c5906de0da47f183e104a20a0434485b50b9e16cc7118e630cee39e428d8eb313ee12c43244eb385aa03ec59d84b11d6539e62388eb9222a120c35d91472221398e1568e630a3639e48d989f69cf303ec03780711d5a39e435d8409104e44fc13285a31529398e75c910501f6102c16c87ff1055388e2db8fa71f0e1a2471181791e5a3c9c35d8033081220ac8d58d2108aa3caa711cf33062242826decca50d76343c3c2432380f6120462c8251050e0a043ae8e230dca0c8c6de8a5705a6428c5284dbd864601ec0d5848118b20a0414382511c461b941a986870d120ea42da85b30eba3e8c169822307d220843e18dbd1f42047433b84b71d7a2cea6dec3a90b7216d42d987570ec602b46de867701c23c0439f854103c6398c5544fa38dca16d42d9875d1f463e161d48757015a031c1e78aaf0e7e08640a485410386470c43b85930aca2d92191c07b0356120462c82811c461a1c1918da0900b027c16343238dca0d4c1d4875d06ea3e1416b822307d220743da880521520c8c170835102ae05bc0c0851913e542a60a1814913a215c427a4f858dca3e12711cc5904a20a1c140875d1c461bd43ae8b6905a62cfc851cdbd1f4140a61168235156d406e0a48ffba4b21652711c75d1bcb1bd46524da194ae0b5c4de4c599bba094c8fa8013008a36846f28c589beb37d435d831115f6388c748c3c105f937963ab86bb1bc936b607d8dad0d760bf41e08afa98b316dc1f78e5115f20dac17d8c591cbb388c1888df498b316dc17d8c591b5b39741888e909b43094c0228013001e47d43ae889f06e2368472881fb045a0f1c6d68351232e39147f9caed05a62b9a7a6c18103e206ea240c48103553af628d8e0e9cc705240e144818d0a3f7a0d5c07b0eba06ac7a686f721ae12045c78e5386ca2982240cf4d21ae1d742dc85b70b6a16cc7fd82511ca60c1c18c90a31e6a)) (q (ReplayFast.packedGroup 6 0x47142c74c59a4b2163a0e1d43513b501ee0b783508037006c03d927082970ef40e1407b8ca6006e0a59315003601ec9738a630d76195c532401b82964aac00d45b197160d7c5a64127844a1ddc28d859510ea211c2bc89db123e248c5748d6101a230c41ea815d2372475c3c7914d00b23fec0388127012e50e20fac54515e5006e0fa814b00f64c4400d8df525ce17946fa85b1171e1aec91c45b9a1fa2e3c5c48fa3169d16c66d6897125ca0d5c28d8fa325c61a34036930d19f1006e00d8b8903ea4c4433a801b0eba2d3c97f83571f46370a0b1c06d0519006e33a81630296006c1fa919f06a601ec98a92e7262207d45c585b123ce4baa2d8c9f7044219d45b7857f169a05744ae896117160ea42f286390b7616e42db85cf0eae196c2d88ab70406082c0a484c318b203cc72e8b57074e0b0414e828d010a44da0b1c14b00364c54973931103ea1ddc1fa83a9233e0d4c0b181871fb7146c7d189eb10222aac8f38d978d762d4a408c2250b2a21dc8e181491ff6365c0f880fb0375006e03d814b262a4b9c98881f50c72173c10b81fb045e006c2d846a987aa20422d8c65b0eba2e2c5a6896112ba2dbc4fb8ab707aa05742bf80d109863974288850f082213646188b81109e063c3e544c38292034424e857f0d9205741ea83650ee2060426186bb0f62181c40388470f1e2214646847b070a063c35485b0968749042c9401b8eee4c540fa801b030f127c7ed401b8af2052c117807b25ce4c440fa85e500360a44145806d264a09745a889fb15762dcc1ab80d10292061a00dc14b045e07ec10b807b25ce4c440fa865b0eba0d4c1f7801b16a227ec55d8b7302ba03440a48ffb1cba144428784d908222e142a28c8680370d4c2f28fa30a3627ac5558595029221e443b8d970f6a470c03680fb03020a340f8801b03760ec45a153158eba1bd498a4b0995ea2bbc3bb84990b2a21e43da818102ba057c584531183ea052c988931b1bea0da49938b89264a2e3a993c97125ca4c9628d8365049d4c6e03d814b2622179498a836904d60a2a98ac07b15f2195c98453118eba0dac37b53098d762bea97fce3113f13f6e24c89f09c1f089411089e283eb052c119807b1c1e021c0fa4e0f9ce6383a631d2ff18c531966328ec906223daa707c14b0d1601ec1bb86571c1d2c8628b8b209c1f08cc1fa85bb0b721d943b184bf1c1e3f6c03e8083021e02fc0638bbb00524d341e64737971e2d3c55c815d0e6e0864980c14903014bfe18883211ee14bae35d8b8ca5cf1d741b786f6a5cb27dc16a8b3a907320e48a652e382ba1dc49db93bb0d1a39463dc88bd017507d672884611c1d052e0fa814b15ed46f60fc853a83eb052c8de875d16ce021c4fc8a6105a22cf40fa86f5171e146c396c949171107d604389f914c201b43ae81f51712159c55c8dc30eea0d9c39641f58cea2dc43ae849b03ea370a96ad0b9030937965c88ab9128b15241dd8eda83eb0d9c3ba82230eae16540d588810752208c9d7872d17222ae42b9874282971d740a581f5090f1bd457c41f59bca052c8de8a4304463fcc33a8aef090e2bd428d81f4890f052c44f8ff301be121c03d41f5948618b4036865b09324ecc93d93b703ea057c43a8ae9128a2bc26f2caed0297052c4a4c4bb1197158c2cb468f828613ca261c7710d1d121e26184631195052e8de807b0bca18e432d875d25aa3a8c33a917702962f8c37a84991b42088c16b806d194a121c28d93b7276649ec8a581f502be21d44f98945908e11f42088c8e82973684751867522ee01b432d875d16ca37944f780d10452127c3bb8949128a3a8c28d93b71c6649ec6b0914b0c0e21d443d826b108e1ea41458c3102120d4c04993b31b2e057c0ac815b02964c5296ac08723794b460ae9312890f0d4c243828aa37b46f480b889ea57f0574646528f8ef64a3c43652bd8ee6475a94bc15d02922b2a94ac6c70a09475e11291d6a4f71ddc2ca527782ba0602631cc631d992b2e10c8acb0301232646487b0a4d709ac1ba51bda37a01ec3ae86f50bca48fe146826b06ea0a4291cc657172148ae4048338a4470eac5a1521b876e2aaa8f7cb6514ae08948f751fd876e379a8f7ca5716ca2d145af8b690eee12649e451d7a78a146c99751bda37a474e75191c193f238d671a8b66a37b16d42d98677096a10c24bad1bd05a62aa44ba8b38a37b2abc4ba8b60a34b295c52882d314c1461e6cf942c818b03145dd4e338eee38cc2ca407b8b7601ea816c087202d39362ca887910ea2024423847d234a2dca725ce4b0d0a39327fecc8f083619da503ca0703011cb61118149076e1cb40c14d218d1a461a343ccd90d123ff4157902c890f1a1c6908a6304d6121a8dcc499276d46de5b282d316751a1e1b38686a36305bc1a751a5a78a2d1a8c1d44d0fa545de5af82d713e145d62ce8b88a2b70b8c4f651538c3e190c44b88a122b21f748aa912aa2a344e4084514d8bf251928a5cb4505ae27aa72ece5d1c8d23264038338872704ec1c947fd8ffa1f54895486b843a0eec464481b90d6206a7f9cff315ed450e2ab844e898708d4261811e951b126457a47b7806e2a34a12474b806e2a3405b41ef84660fd405e81cb04661a2c06f914327a106c601d912a830f086c1ea815d02fe1ec43db87b5100e1e3c3d48879067204243a581b10b25) (q (ReplayFast.packedGroup 6 0x2ff405d4075844a1ddc2bc8ca522ee452c36491b90a3612641ea815d24f6475c7fd887910ea08fc41c8051005e22e44238885186211e403a80bb0d46188447087930c12181c3e8452b812e09ac0a2801b0eba14ac9c491b111760b0c72e86bd010e0a243c2c25b02311af66528e3f0d7914ae04b826b028a19bc339867500361d5c3ae83530a56397435e80df010e39143c284970932048408e895103f230a47e884868f0b0d4c3bb87850f3309ac04380df045a046412d828c8f0b08943c2815f1ff60524557831f1bcd1e165b091fd15651af611287770cea32948bb84990d7a0b5c6f3883313e51af6112877716c2057c54d8ffb09961aec0a181490f0a2abc2d8c57309e514ae04b826b0cde19cc00d875d0a4705bc1a8918d0a07092c20286b30b99130e4fd8fa313d5051604b92e7028a19d404b89570a06297c5b78b4d171639742d893b91092297c32d82210ee225744b086bb171a479c55b814903021af43dc84c3117a1a1405d4503828a19d404b913312ae0f84156865b0af21ddc2918b7d14c62dcc7238b5102be08941ea86cf0b2a21e443a885d10122214281850509961054209852b13f63604345835327ad14ae2bc87570cb603446b0878f086614ac0c4853f1709148e3bb81450cea025c899895707c219bc33982ad0036196c29180ef0d160b641a988010f32013c5298e0b14b6145435d812714ca21e48f3927b043e28da027ce5d044a4ee49898ffb005e01d4027805300a23932291c777028a19d404b913312ae148c514c5790eae196c52c8a53137a296c1ea81650d9208a406885150b2a358443c887508662174442878f0a0614ac0c484cb0a5314fc52e45238eee051433a80972266255c72e8a2907e6467c0fc822f26d60ea4112859510ee470c3ab865b168e2d244f58aab1536358426584330a7e2d2c2918529029206fa514c09712ae0d4c3bb822527723fec18f8fda92af0da4514838584d622ea0a2c09725ce0e143ae8097028a19ac00d895709b6143c0fd919f07ea0d4c9e38fe2870b19d404b91330dca0e12899c49722662dbc24e92f513ed44ce24b8499093e4bd44f847138ee2126452c8713168d0e1604b875d028a19d4899939314be2dbc5a685b1070a21269e389f6870b1b240ae83d50afe1dc43ab865b01a208846188849109e212c40487cb0ea632340c4838505c22d5c1d193bb87824baa9c9d1330036025c4ab875d028a19d49e385790ee2196c3ae84db0a1e055c101939314b2294c4de83d50d9208a40688c31190e213c42585410f961d4c8b9852714b94e4e28d8771044a165443a884727264eec9b5d1d726d64eda9ddd39327630d4c7d1539393d630c45a35133812e104400d895716db1d749bd49578eba051427b866f0ce619d41568b0912a21ddc5b68e0b0932255c1128839248221d44238c31278e238a705c8f111e617325b6c96b12de17324a8c94d12a21732584c95f12c617324abc957240e24f48eb88f092af23cc8eb893e828b0da470541278d9e05943ab875d10ba202409340978cd6025c44f92ad0cd6051457b448785e20e8a0a2c097090e0512492c4db09e1051633a875d15ea2bbc24c814506e21be20a2c14515f118b61888f6c890f025c521867500362bb457a8aef124a1de424c938115e2121c57682230c5a06ac419c51b02be0c7c7fd4145948618b47d18ae8812f025c956866b028a2bda3f0c6b309e11e06202840112c6142c28b895683df09241238e4483db08943bb868d09322dcc46c8b6c828b025c345835301de0f843398675055a006c5218af515de0b6449282250eee126440087990f020dac0a28e4127724c4c7fd806d029207b40f78a9c8f03290c1a98af906ee1e049c08af08f030894920887910ba1ed428d86c702be14149d98181082a00bc03a4339a26e1442093c5031782132c17086b4812f4aac3ae81270df20d4c1b58096828b1d5c3ae84db26f6143c35a8b0703f6082c0b482c707ea0e4417b40978cd6290c57a82250cea44cc9c982ad0cb62bdc57789db123e248c574877701a20f540ae883315e2390458486cf01ea49ec6b09313028a00bc04b887900de1e0442e88090fc20ce428248338cb61d7426d937b08225264643412795ea20cc093539380362492471c8e311be1732492c921124a481a093c1270ade3082093c66b1486089433a913315f2490443a88470ee615e43378673055a006c32d875d12422bdc57789db124a2bec61885cd08224dec57886c727d62bac7598a9b09961d5c32d875d024e0bc435a537b89b6142a419c66b0cde006c32c93050eba1bd4335866f003619642b7867515ea44cc5218af926f62bc44198a9aa6f719ac337801b0cb215bc9bd538189b646329bdc66f0ce6248449285cd09b613aa899d13325fd4dd64fd82d1167d4c5698a89f68673453419c536f81460a9a9abc195066d163e2c7935382922aec7d18aaa8b1f089462c858f03e2057443b8aab238630029a2c15f21b14cd6043843083570d9c0d5533186222f02997c3a316ad121e3ae8486a4b74b5c92d53298ac24b1a993cb5f05a22cda992cb4105a22daa98dca5105a2295a98acb6505a22cea988c3910549052e0a4814aa4b30d4c14852418a3648e63b985948667201c19951c586ca2e343b48b6f16ae2d342bf870505c60574a304333901e0ccc157838a9b87) (ReplayFast.packedGroup 6 0x25c8f3868b06a64c64293cfa31b2d052e04b823307ea0ea4345835309fa149c5c58abb15f22d440a4814b07822d6c0c6852b1cba021c46b818d0a8215646008b850f76203c959452b8eee14ac94b8497015a4b720a5cabb02922e2c3bb83a9172615244198e5d010e089425f842b023a106c0568b730932052a293c09704660fd41d4868b06a613f402783770a4e2cec55b8b4d043205740a488d907822d5c0c682e3191a202c3e187b91a3a06ec0bf8b6f015a01b46f148d989fa025c34583770a4e4baa46bc4bf09d613d408e84dd119b011c0aa48878c4a1962293c09704661a2c1a985270c42025c345835304660fd41d487710a36052441985450a820f0400d87570e7e221c0c688d7119a021c9ef8b4891af146c3b892e30a564a5c036918a919b19745a548878c4a25044a185cd010e12fc2fd842c8c43149c28d87710d762d4c971852b00da125c24c812101c22dd2293c51b15564b8c7d1806d092e126409080e1156113f64668567009e221c8db8225009e221c241851b0ee2233433c8ff3056638fc27e85730c42149c0af8a9b1ff61a3e265868e8c43089428d87710b2a21d4423804f0cb618841d48c8f0356104420d8b3525f62d7a27ec04f09061aec27e48cd812e4ab40278887090622ec8db48bf810e0a3a45ec24704960d2a310c679009e489431048bb809e1dc46e0851b1c7e1aec27e81490cf23fcc04b88bb075220cc2a08c210c4a021c4ba862182de188245dc757117315bc3a14887812e08cc05d8799153a29fc0278097018e15c4443820b2545221e3b287570ec61d74063819905fa0d4491091a725ae018c7004799812e02ec3458af904660fd41d483530f32220e9568af48f33052410c8771009e146c35d8afb10661504610879915e2057c9ef8ffb00da1a3446c48338432164443c88770f6a470c8a38180900308940a481bf03e231623ccc16f0cf21894310d2311ff9149e59c82d316c113f65b582d316810ace98c809681770da434540978cf2013c7518df525ce013c6de865b12e21dc427e92e5012e15e4112851b10021e64363815f0c4236b41ea835f0d7a049c443868d093e21e446b80bb13d2164445e82b30a8207dc0c485270f0b45cc4fa4621809e19e46fa8ea31b7a20043cc815f12e21b1c27e92e50a3608943b88369233e0fcc11783a90c423cac0a487851a420602400c04f12e213f404b85bf0cf2171433b875d0f3f106c9bd44fd809e13f23cccb3905aa27ca27ecea3046e16642b28fd8812f013c4b887710cf237d47518dbd00364b9428d84fd0d7a36b41b48097233e0fcc11783a90c423cac3c2c225102205244f9878182be3fea35ec35f1f4513f624c849f09fa27c2336c6711891025e02786791bea3a8c972801b0eca1d5c3b1875d06d246c41239221012e189433c8ea31bea0da46de89710a363cac8688685219d188655482d513a113f6338866d11c5025e47185cd05aa24ea027c01b012e013c3108e730cd613f49568b8889fb19ac530866b171e25944b392070a36089427e8b7b0d7a2d3c1af812710f24904389c49726691af60af82250a361dcc06f866b12ae1af45b38e3f092e051455c80871b5113f63358b8f01be25944b3920727022d3c1af815d09b6089428d87730eba021c28781fb0242125c27e8ffa8c4319ac027801b012e2984335872d0eba1bd4335867525fe27e4110896512ce481c5c7851b248221e43108b7b0d7a2d3c1af81268d7b057c92088790f6a146c4ab8b671c7e06ac339c31f0301188633a866b16e24bfc4fc80d10cb608845c7924110ea211c23e841112ca259c5b6920689c72ae41dd8b9088f70ef4557414584460512027c949009d07ce3ab865b03e606240c7847b14ba10cc271853e8a5705741128357203511e6135836d236105160a483b71105013e04b8145009e2d948168be286bb07ec0dbc4db0a1d013e739804f028a06dc23c835d1d7a298a23cc675093229621aec01b0ce619bc7058a5708f208ac93d887914c60d740938a5a88f3295c6d080970036294c5318e3f08f2379a0dbc04f028a025c33786730036368406f8e0b0eba021c26d81b688f31e641db8a3683db0c245e041b78a1e07ec3cf404f9ce6013a03ac4050802142a027c2250eee051433a852b109201d49dc8e5d009e125c346849903da2d7c8bb8b73168e01b406f80bb024222f445f822d10fa1ee44118ab1248e06040db886c809f01d472e852b2772051442482250eee3fec0278b69194a20046f3404f80ea3974112927b10f222e429593b90eee051442493130cea0ab432d862101de013c23c87931bce44fc35e91d728a602ea35ec22510662d22310c8491f46452a03ac52b028a025c33786730cea0ab400d865b0eba13dc310807501be07bc04386bd0f02173426d850f052207ec3c246bd8cb60ab433a8097028a14ac27b80750c42212404386bd0d1a12645b9934f0e25212660e8c608d7b089432d82ad0cea051429584f700ea1ddc35e8b6916a2379c0ae8ffb1003050c1d483b907564d4c5c98b5b045a067446646bd844a49ec43c88b90cb60ab433a8097028a14ac27b8075010e03bc310877708f206ac35e934f23ad1af61d481ef01be1d5c3b1893f2436488c11693ad27560a7408c80c3226d01d6652914b06be01d2310c1450a560dd223cc77705b22d148f787fb25c6)))) (q (q (ReplayFast.packedGroup 6 0x8cc1fa83a906a605240c0818303e201b40dd80ad098a0472093c09715ed008e04b804f0036052c0e193150a5616e41d2812713f227bc01189eb0a7e07ca093c04f029614ac2dc83a5262a08940e180970036196c71a8669264e034424d924110ea211c23e81951092049c0f982d11689065671f804f032a16e698d89bc8a574dd45b443a5809e052c98a809700360e944fc89ef06ea008e29589d1004606ac29fd2e10d7627f2295c6bb076e27f497081aa80470ea41d5802313d90e960a583a506e9049e112924110f2146c3b9893b12722cc491d91d7024e20e21d2c353032b013c98a80971c6a0e940ca86bb264a120e32a84828a530eac59940238cca1d5c0ce93ab0746092415382f100450e9602780971c6a19a428d8773044a006c0a486bb264a231c1db894712962d7c91d938109361e045b04195955e0b44554414b812e013c00d875d02962be459f8b8f12d625bc4fd8a631716033c334923b04522dcc24d83a5233e0fcc0fd822f07522aec2948b5114c60d5c0ca452996e60f5c1a682e105e22d6c0c6938116fa057c07a8d1d0e92204c1c643a5812e2e3c3348b731716298c0278b3f0eae196c1a9836916a205740ca91e7249a29fc5c983a916b61db438282e323360ccc5be887519022f9c5c2419594c62d440ae8b8b012e2e3c3348b73093615e41148665009e4d4c55d83a516b606541d483c122922e4a0cac3f503f207ec0ca43a5876203ca0cacabb14c62e2c9a98b5102ba1d5c3ae83a3074a226c15380a90a7e2e142a28c590a1e39720a5c14b13ee297c57a8195233e08bc55b83f3075207ec04b8b890cd22dbc2bf8365029214ac5a6815d0a5114ae04b8b890cd22dbc2bf801b12be258c91d875d069a0bc45ab80f302be4e045bc4195809e2cec1eb8097171219a452f865b06d206548f38a7f238906561b48b4d0d92297c0ae8353012e2e243348b6f0afe006c4af89632476013c59d80cf07ae088455b8149032a0ea4294c0f327762d5a0caca5f02ba1d5c3ae83f503f207ec0ca87b1030206dc72e4195900e1e3c19b818d05c24cba0a5c14b032907ce3b9936a832b467c0fd809700361d740f98a61137a23c4479923b032a130e28a81b714b5065604b8a610cd2296424d804f14a2033c3338665233e08bc51b83f3075207ec0fc82170ee615e400d87570cb61d746b085950d7610cc43a8a65078229540c6819514a60d349ca85030e1a14a20f9c3f30752467c11781f90ee6025c00d851b06ca130c33286670a562744471814903e620ca295c097233e085c0fc822f07e60ea426186670cd219941b2851b03f61dcc00d87570cb61d7435d852b118e0f045588aad093635849208fa3086621d4555880f069a0b8428190150a7e2ad2295cabd16ea126c40844c386ca146c3b989f91572204435d80ff25fe2e4434b8cdb170507ce2a085450f09052e0a5924d075229fc8f383530ee615e43ab865b03e6290c5328a5506d21c14529919b0d92296c3548c8114b907ce8f386bb0a55052e0a581f2890f07e41fa4023804648ea0f9c7730af2025c027801b0eae29844de8a5111e223cc51b8a430cd208a4067923b06d2296424d8a2909b607cc43a8ce10b2622ec53241f387ae196c3ae884725f607cc208878f02ae144a0a5c353012e121c55c8a9d13a219a41b48ab102962aaa243c51b06a61dcc04b81490d7614ac24383690c4216e41d48737118e4b8426148c7a5c22042310c2250b2221e443b87b52386060c0c081f102ba06f407d89ea8b730fd40fc80970a8a18842dc8b8319b64bfa243c14906a6013c3ab8df506ee121c1d48833117715043dcc6550e7d1e6624d8aee890f199c3328149044a006c3ab83f503f218844198591076221e443b87b52386060c0c081f1037a03ec4f6848711c518863ab8541267d14ae1a9809715f627f45c883690cd22d4c5ba814b89363e8a04bc097205a052a19ac20322f90656171887910ea202440781948297052c5214195866a0abc1c4414b9ce6052a0c4c203074d052e04b8679009e052c2df85c50cee03840c48ff3032a08d425b939c832b013c0c48679029616fc2e28677012e46dc0ca84fd845a13f2241c757056715cc39f4195809e06242418e3f009e062424182b311761ee20c4c04f029616fc33c85c50cee025c11984fd032a025c345804f15f202ec5a8823307ea0ea41a9814b0b7e19e42e286770eba2aec0c484b70c9106260a48b8b0eee188429588330312063c2a091731709065604b804f029616fc33c85c50cee08cc0ca84fd81c2031c257811e832b025c27e9287012e08cc1fa84fd07820ea43458353009e052c2df86790b8a19dc3ab875d0f3218843b888c702ba235c55b8b57043205241718181032a323246bc0e125c601b47d548c7969a2aac0a488330a8215145a584df087e14da3ccc09701761e6454e44fd812e4ab427e46218f3e397227ec0970d1608cc27e83530c424baa27ec0bb2611052e027814b090613f442487b9009e0acc8db92ad012d0ace02786791fe61eec6e082b31f451eee28d822502ba1dc47d181490d1a39440c047b996620b4c5a2414b812e4ab404b823307ea0ea4345835309fa013c3ab865b0296479c53f83770f722cfc5c58b5117262d6c3bb822502ba1c14171919b06662df443a88c719022e142a1937d0d124f623dcd1e725d6) (ReplayFast.packedGroup 6 0x447490f4945928a28c24aec95d2882270c16989be92c30b545cf495d94fa272c1688a7092b729bc54982d5139125462ab8c089297280c1698a14928b447450c479f8eba1e7c33649438a2e2eb249fc51b0a322ea249dc13509d51fae14b87eb2299244e73b82af1cfd23ce3468cf8896f08d407084b7023d0d3e1438283069d238e8d484f091c33e24187908a91b32fa447088d91525238628d851917c9236628a8a8891af17ec21248c7a1d21a1487348c59d9e0c447b947b98f722efc1d88ace91770c3c78348a189ba143a424cf350d1a1a2488c4339861e425217ec01f05f909c61388d7480eb01d419c481187560edc1dc8acc900317c47f747fba40617ec21747c78bb650c23dcc3b707562b2204ec09d013608523c0c2e317811d2605382148e6f07e49b2471389d61aa609a81548d2f10148424677840a0e9a29bc5570a6d19960fd86968c43055c1a845c981c2021c7d543a583520e92293c545031e44d2269c55727b9130e8cf81fb06990e962ab91728713087c0c6927b235e0e221aec04922f506ee0ae8fa0832b0924123824b2709060e1ab8b44828b2134410401b9ce6006a05dd3370521025e13f828c809f08741db83e8804716fc2e286768037252404b801b0eba008c05d804f14c223c44798a6314be48ec5218183028a4c7c51b4145828a149c5324183898607ec0c1414594ae38fc4a2404f8176008c04b801b009e2e3c57c8145263e2aea0a2c1450a4e2e4a0a2cb8b16d225ac4b7923b0eba051472e835d037505161b08944809f025c0ca804f0a4e2e22027c023017606540a283a5009e131406385750caa11ba027c097009e3fcc063921516b20eac96f81aa874b025c1d24189a396095c022811c828b146c3b981950176025c71f8145074a149c55c8737169d051605d8e3f0a361dcc0ca8097009e006c1d2814509a6052c1d486650eae18840c483b71225134e28d87571db6150426983c7267d134e436881d10ba146c76d85410356125c26981890806195423241898eca1d5c3b1875d24763c4c124824b0311134e3ab875d05e21ad426584df09b623145bb85451565052e1db83ab1559051655c83b7028a3b6c0af85410a8a2dec0a58b82874b149c5b34195a5d602ec71f80230e9208b40ca80bb012e0dd438985c909a6146c3ab8781079237a476d85410a860e943548785848a092c83f4781812e1c4c2698665045a146c0278757077206ac76d84970a82150c9cc93ab19aa0e9435444d3845a251c4a58b4509a63e8a3a4c1950176146c3b986bb16a62dac55e873782ba0512354c22d0d5106560118195045a02ec04b87130d7617264b989770b9105ae1a6834b02d6469a389c22d12ca259c5b38b9107721aa60d584d3892e06620cac51b0176025c00d84d30cce199428d87730d762dac55e8195028a057c9c08b7e8c430bc41d08da70745134e6f28b668177025c05d8a6109a6149e3ab86208307060c26144d381760cce53281278d76298a05dc02304660fd43458353012e013c00d875d024e2cfc5c7896b12de2e2c1eb8669247615e41128b7301b202ec5a8815d06662e4c8f383c106ee2aec5ad8149031a1e3c3d881bb03010cce09380230d160d4c04b8b8f171602ec5a8815d0eda089400d896f12d648ec0278b3f04660fd41d487570cb61d741bb81bb0b1e2aec53f8b5b05c61c148cd833316fa21d464085910a862e120ddc5271cb9060e264808709a502ee0278127167e025c5c7866916e603645c582250af2006c4b7896b2476199c33283d7004608cc1fa83a90d160d4c3ae80bb0d52479c1e08abb16b605240c681830e26496c29181bb16f91c4e1128757092e1a5439f85411b862002354c12700461a2c04b8b8f003625bc4b5923b171608cc1fa83a906a62e4c0c1858f1576172626281988b1f1db40a485491065060e9c08e5c824f008c11983f50d160d4c04b804f024e2e2459d866907ae2dbc2bf80d903062d340ae92eb23ce0f0455b8b570432063417191410f8d149e26d84c9010e143c269c20b024106ee0af8a068307008c05d8af5024f008c09381830d161c4c1bb41838046049c04b868b04660fd40c183a906a60f84077801b05be1fec401885711423e8c49f893d247606ec8f3852683773e8c28d8773044a4d4c2c781bb15563fec2a4854502be05649dc864509a6136c2628655222506ee28d8fa30b1e2aac2a48b5283070d4c5a793b1092e259c4b2851b0466066439b4127804608cc1fa868b06a6025c027801b0eba02ec093849703061994333939924b606ec35491e7092e08cc3a485c90333031c2b8811d023e335c0cc81e5008603723a4c6670cca1aec0ca46a9892e092c1a880c70d2f082c08f41bb83761d5c489890f247614fc1e686218caa3a7229fc7570eba0bc40c4c18906a106ee33386650a361dcc1d487570d76052441985410a8a1ee40dd43a5880a100c29b895a837706545c38fb522e5060e119896512ce060c55c91e7110e031c2b893a9023e066406e41838d160d4c11983f507522cf41eb851b0ee608942bc86bb02922e4441983c10a8215145ac8b83031a052c5bd815f03022b2c3d880ad0f1e033408f414b8eae13649de85370bf610fc8da4127804602ec0938225248221dc8e188790f6a146c0a5818323ce4c220cac97312ee17320c1c02301762a720a5c68b044a)) (q (ReplayFast.packedGroup 6 0xebc3a08b40983334541ed83df07b230646178c390a5314a459a4ca1803e00440aa4c199a2a0dcc65d8c1900a235946178c3919ea345c6508031196e16846384d1787b607fc10383d928e60f241e3940918c132ee9b18ca11af232de1ed83dd251250a261cc373055e33d25f0c223044e27225ebc03908112f4e056846e95b32b6465b820904b20c448948d4296eb08fc5ba4b1781f62c5a56ccc9d1b1d2a1e9bc88c2923713e49fb44d78d4a135a2d0c091123616842cf8e0d052d246e895891b0fa6168c8ac82969237460c895485380762a1a3cfccdb219235d238cd23b0d39069e2ae8ad88347069c0d1459b80823c022bbc563046a166a289c41b0a2514de1b5920c8a6b10fc23244d183521c841d1444d8daa4912201c4031975112e24b879f1872112c29b879e8897214c3cf84d10aee15f42bc8497080a112c21584d9134a138426f866d091a124c22685350a6207f4108936909e9112e20288530f3e13442be8579092e106c20e89a50e32137c33685cd08961f9c102891a8347068c01448538afe15e42be8bd31f4e1e7a29bc55709d5111622285368f3f15fc2bd857d0af2125c3cf8d1717c22f5c429850d0a16082c3ae84929a2f1e7c4d6c56309d51e7e4a485790af626b42bf8bd70afa2f8420284d1092e214c3cf8493041638d4922875d0db2123465dc4410b99144e246848f0eba082c2894cb383524bda38cc7190e3a1732642c0e10925219602480ca90a715fc2bd857d0af22f8420d8bd689a313446ca84d10afe15f42bc8d890dd61474432885309421a3468b44d18b9e13446598cbb190932ce2e78cbb0bca32cc6f1868d1a4532ee2be85790dd646ec431851c990b15fc2bc91bb1052214425086831ba11e260ef838e89a3173c268857f0af246ec414885109421a24694454b80c210a2268c789064232142e7803f09a236fc2748dd51b963114416887110ce15ec2be85790a3a1aec2a547899bb6179465d44d1881e1e242bd857d0d4a1342789c11318a53c0605080289dff027c0144ee3813602843f34ed9826a00a26f1c57f0af2378a0c8d159012a0a640c8877c9d9f187421e4ebd8be201444139427227e4e1a73fd27b26be141272ec7770b253946115928e8b9308cc2e44e4d87ba1b5c3b34e47a23e09fa700ce0106420c3c77f4e358dba1442319c3990c65380676383111ed1379633591811bca0b22355c6af0d561d9a6f2c0e30551378e6228dc309411ff63fe82da9b87214c41544c189821a726e0c717074d36f60a8815301cd36b606c927c9b531b4c36885cc8d23197c24e86909b03089c6c04da78daa1bd26cbc6d50836491410584929b034a840864d7585ae2b32690c15f0a324a5268ec7550de9336e3bb8cda99f3106c9d34cdb8452127c2ca4cd586ce42f2652c4c508d5323611684b92569318639e81e498b31b5428849dd93ba2c0c4f282d116292bf62ff876693bf4134397905093bb277c16b82d313b9277e57e82d513bd31269f4802901ce017c1664c1d848e0b3a604c22707d53006a0294068ff315fc1eb86630ff20af22dec5b30b7a196238dc49d0e352ff62b9874697d31d5c34c4be78ade1d1a5f2c16f191e46345d890a897c7448482a4b1780a61a142e89186960b2c141698b16979f00bc2074345826e0d125abc5e316ad06de36c81b688f31b5c23c4bcd86be4afa5e5c6d926f52f2633192fa978300cc2044bbf8bba351a5dcc71526512ede37091b09763180c7f846b182d21ac25d5c3c3272d2b6e28a93de8a7314e456d4ba989524b6252dca5b24011fee52d87fa974b391c72e8f00973f1dcc2c8463f8c7e2e5e8d691ba96431bbc55a48ff91fe312c48348ff91fe240c28c89a491ff146c28a88fe94972cac58e851914952c4e20d8c8e9603061494183e6951b017c5a5486f8a9621bc4154a4f951a2bda523cb01162529165268a4705a62912524cb21149e14545244b218a362c825c3caed14860d9c57c4b7f95d22bd452193b715f12a365468aee96f30264a0c4b77957212645584b7580b249824cec2af13392db648289a70a2e26ba5abc5db0baa3eda5a6c5d70bba178c8864b4b8bfa469a5a4c5e124112c0659482d316012d1e30e900680f3230c019807895a700ec6f94acf831e151460047b79d1641dc7ae900b0bae1eda566c77907d92b2e8318ac9993a3d7255ad04b0dda41da556c777250929f6115877b0b2a432494e48af915e4a92062c0bf0189296e200842e94ab04fc2784a078e06063c2a3852c902b150c4bb438d87a61b241ac82e3119e203440a8c8d03e20e324f8ca0705ae27c2514d1a92779289602c82668ad708c42b54a1b8ed2146c8ff4a1986ca146c2c749758a3625244a5497192ea25c2509ced9055e3b8a506c3b107662b4a505c1fb07e9282614883410519281e4f882d1176d280e37590c49403430c3769114937f08ac2ca496792ce286a4bac9bf05ae25d24ffd1510b2526fe4df8bb893e32f3c16a8ba493db32748584971941625c450649bf85aa2e524bbc76d190d239647582d311c925d61688b9692e30b4c4ff496f843205247a6496794120b4c5194963a576117c2ce496192c6259c500494b92c2252a4b1c96f05aa0b445e4496192c60b5c4b0496f973a0b5c5d5494b929628aa4b3ca1305a628924b1cbcb05a22ec24a2c94512c62f341688bb492c7) (q (ReplayFast.packedGroup 6 0x183c449888f10aa46ac2cd824905be3e547cc832b1a3e3e4a16fc59b0492023434285d10e9633642f8860f111e46ac21380610802011416f802921fe02a468f90f88b370234342874b19b217442f8860f1116456489f858d1e8e0b7c811458d855e187c6358009052d0cae2138f9500c210042cd8e652326190c07f8f470c2e129c25280a90b1611c48a18f9a85bf023434285d10e9633642f8860f111e46ac4459159084e01842088401048a0114014808b05be166c04f88590b1a347c1958bbe8b1b43dc3e2902085bf1a142e885f10c1e223c8d5888b22b20b7c7538ac7204202a43ef90f685bf022c88886850ba217c4307888f2356347c44a8803112621543d1888b227e0b7c66f432b855e0a5a16fc44b0c36186430f8e7d19e603fc32284a5016a129c16e82df016e31d4000858d0776213c425826710461d4c195886c99b31744213806108023f9c7f48f3d048a011401486eb0c2a223c8d58d1f1fca02a47dc861f19bd1d2e04686850ba21d2c343912a8e9710040308427011a1d2c02086850ba21a7c66c8fe70be2259430780291116027c8ac9021055e455266cc03b08020184213808d0e960104342869f19b23b5c4b280290182055266cc685084e1a7c2f8867b1116223c89f91ab22ba347c1578965177f010403084010b3600a404f901e8e9717443a585ab225639d4753802b0be219ec445888f227e46ac8ae8d1f055e3a9476c8e7c8e971a142e886878fae37143ea408d884e10443438b4d19b246fc8808feb1b2236548868ead01fe1a240468037177e1d2c3ed87d727e621543ff91ab094a0b7416f864518ea05144354cd98d0e109c030840100823bf4014824919b13bf604f8cd999b244047f5910d189e409266ccb4d237d1a1e2008efd048a0114780842708020184122804500523cd42138cd90d0e2d74424869f1bea3a8c143859d14a22cec28d86fd167d3cd6054809f08d13c06073801b05993366780840100c209140228029084e1a7c4fc801b14c2088479a809f100a028404d8b3d0fce0b4466c8b7116ce126c8ba4f3588d211bc22184470ade10cc2a085710ac62dc45c18b9115722e240c787030eda126c2974f2ba1fa2edc46c859d21c60d841b18a629e03021c213869f15ed3bf6213869f00c210047ce8dd31f6e2d5c8dd882b2356190c8c98efd0c3a3d2c0418ed91f493bf62138fad00c2100432191930c3a3d2c7d282490152166c0148e6d010a03fc4f24ed9849202a40144e359c6a0ddc1bd807b0466314c2124e5d8ade13d271acce3084a314c11983711c1b1b5c1a84de39ce61a725d6cbad1766145c5394dab8c5636aa6edc45709d5375e2008421270217326eac1fd05991396200842102d213926dcc5d51b71139628784e50b99374601c8dcf8baa17c46d8495192a213d26e5c59d16513726414882b1b8b453c8d58dbf9bae183a6ddc75d0d3936ae37482a501460b326cccc891891364e861868d219d363e7d4868d1f61362624d8a849afb006c34e4d798a32057c96a8d209adf4ab40444d3f8cd2235a67ec0df059912e6070866909721f9a671c6d50a1d1fbe10f85450b2514b62b783ce87cb132492e43298e1a14b2175c229247101ee370807a856b2234665408f8fde4812046cbbf0fae1ffc3ed87a30fa644fc2ee803701fe1a243a580b505ba0b7c1758009011a023c15a821d07ca168c30d826706520cac92f4c238be2308a664c05119c5306660c9248962f00b458b4cb1861e0c741908efc98fb09ac1664c6182ba50dc5e64a2994524672296c21f0a8a39749ad852c989f1774157868922a52b1e1578cc284c309841594a919022283456342619522098469f8cc909e109861308dcf189e02b45488c7d07b607fc10383d9078e31841e44c7d952231f41848d6e952309846e794731521313e1308dcf152250246274a91952232c2603c3db07b2301a548ca91061e34fa548ccc907b60f7494484f084c3176c1fc83db07ba0f7c1308cfd284236ac30e8c8b189e102c4138a9118fa0c4418f8d3f1ade0be42e2931095230dcc11f91571a7e1a9c3e885f11b9109861308a911af1098663e831104c234fa548ccc91a7e0f6c1ec8a91189e0c2c6038d6e95232a442748dc484c3187c2ed83f906e608fc8ab8cc9055631f46dd80390122102c09586a5104e1df48ac87d104c2330a6bccdbb0d4a37242ed83f906e617c41219480903f2084426849d0cbe034498780d1093a208440f87ab1152042c34880ad0c7211aa6b2c5852679134e26c84d287170a4c1c54d438bca0a4269bc16f0dc246741a8826b06f534a60218ed89a470f540ae87ca8e37034438d452f8b264d6c2974d15895a1a7267ac4a919f11d1638b87448e930a8c051874899770dac36b86fa996f0b54330877719b6127c94040b3a6ee02ca61cc5e30bae42d260ec249183930668c68b06912f323c5d88bb685ff0f741ef82e316610bae2ee854f177d0ace61c8d15196e0b4c1ed83df05660a942e283dd0546007c17f8d37183236649078d7d07fa185c1b9823f0eca364c34c85f1281617445a78b5905d6225a65bcd151832366465b86851b2532de1ec8c190eca1a645b34c3987be0acc1ee8b3107b60a942e282a3003e0bfc69b82e316650ace60c8d15187232dc6b2875b07b60f641e482b3078d32de1ef83db16660f6459a875b0752) (ReplayFast.packedGroup 6 0x57c96a92ec8cf713dc0438849094a1c3c1a984a71606109c34f841100da19ec54c895d14ee1b1c2ce816511b2256c976877310c2216c40688b7066e1bcc18782de8cf713dc0af89751af225145de859d0d9e236433d4975844608941108a2b0b3a285a424c4a50e1e02341a984270d3e10440368a4b1092021c1b4836d12c225144ae8d790446088450b4849894a1c3c0468a4b06a6109c34f8061082201b45268849163e284c4ba8d79165d292e03d8a47827e46324bac1670dae25d41a8815f027e463458f4a13844608946e58b1492eb059c009835300da0dac36b8d6f162a291c1a8877b05de43641d58b0e909329340b38013109204fc8c68b1f0a2e35bc594484986a201ec36b90a28e1f0a145d844a5884e1a7c4ba86fd094a021c387895d128a0d9486391c08e1f129c252828b084e09ac3878bbf218d1c3e25284a7051609ac5d680870dfa25d4213869f0e1e11bc298856315491c3e424870f003e1294253828b04d62eb404386fd12ea109c34f84590a62499c98b8aa490931c3c00f84a5010e109c23484650ae2499a387c4a5010a2d742138061080200a4073801b16211296387841b094a3064583919d027e2ec44ba8b5d084e1a7c03084012352227c0418029053a006c94f44a58e1e1bf44ba84a7084e01840468bb70026022434f8a7916ae431c59784a50a361922387c6fd12ea2d7425384270d3e0184200870f011a0a2c009801f10924bf42ff8425213e3fca424c69f14f22d5c86390a28e1f1bf44ba84a7084e1a7c525870f1092284c597836316291c3e52580610dfa109c34f90a30e1e35bc2cd4a4b8dfa25d4213869f010e2e641358bad177e431c5254bbf8dfa25d453a4bad8dfa25d42538a7514252e6604386fd12ea129c213869f128a25744b0851906ca284a5aec247004a02325abc69f1092436c5094b4d82d2338a588cc892222459a581cb4d16ae47624bac6fd12e92b8e5718dd295ff374c5a68ae3a37e2b1e57f868d1e5d25d625389750d16109c5638dd31092431c5a68ae30de246fc57fd1010d124432571d0c713f6298c16a8357167e255c5a84ac7884e1674253869f171e1a7c7298aa51425289e3769118942742c47be8b57237d070624f81c092eb018434584270d3e022457b870f8086129c2138dd3218e0c5479644a796ba129a324d2ad1651129e8508045048a109c03092170506023438786491092431c253894b8dfa29d2253d0c7003e1a7c2008bb7094e4bf409985ff1e5a10940bd909f12b9192638792170506023400f90a1008a0914213869f00c210045138649176e4bf42ff8425213e25144ae896106ca14644a54649944e428402284270d3e43f45099217084e1a7c513870f0506023452588a10eba25d416681fd0c9214c4552cf8514c125d6513870f084e1a7c4a2897512b9292e2988a610a322dea450c1691141289e85086fc941f05a44e0c4dd19c5252e8508a0e8f13252c4ae851712c11c3e85086fd1382109c850921705061c3c2ce869f0f1223624e0c061084e011485092170506023438789c11427093c89e4789884e011490b8283011a007c20d913d0b6a137427884eb0f12450c2344a0fa162434486785d51605270634f8a611382007c122869f08021bf487e8bb712ae129c97e801b02660bbc2ff919f084a07f411787e728420d945718bb50292284a4e0c69f0dfa3caa387c6fd0e1d110622086368e1f431c424859d0e1e27044ab8a6306ae2d424e0c9c1176e2eb416a8a269383270416a8a7306ae2e62387c8490dde431a298cb690e1e2e3a280c41b231a11bc2348531141d06160af8517030a42e42804a49877a2f0a51acaa3154a146c51a432b82720cac08f48c7a242231a3d1c4dd231919ee66e81848c372c7c57f82d31621166e5248a4a89af052479644a7804a007c00992f0894b021c52642df811a007c09284270b360b7c07f861b1f3e3cf42f8860f1116224c44788570f4621548d580b7094e1294a058d1f0c8a152423886171f263e6c22785210a62135c7cb461ba3762b1c4148f41229e37322cdcf950b363cfa16fc08d003e109c34f82df23763e7c7cc8f3d1cca17c4307888f2356186c7cd858b0c8a1cd47c188b523662e2230dc60f111e46ac68f84591f250b7e414914f0c1e17c46e48f40811b023416f85d50cf61a3430d8b039b9246ea30dc08d0c3619ee33d808d05be17542138b031b1a3eba581c5d5084e1a14a378f3f0be2183c445889322b244fc417858d1e920cac6928e668cf719ec16f808d0baa46ec3428dc8958f1a142ea8dc91a4928162ff86d5084920162ea91ba8cf710040308245008a00a404682df0baa109c33d8ff5222e17c437586111116224c89f882f100a027c81582af1b4920162ea8d251d6919ee046861b85be1754346861b1ff21bac65586148c37023434682df0baa166e2f88cbe85bf0234213806108020b7c7f691030be2186c813824906563abc33d859b1f3d19ee33d93330b55186e04682df1fda17c42139103055e186c7cf8b4d0cf61d2e4458895227e1f748ae912a8c370b7c7f682af011a109c881868d0d3e100412280450c363abc07f8f011606021c502461b8802018412280450052441c213869f100a2c0c14390b70de21bf45da459b808a4444014432b8492018420080411dfd0b7e3a5808d0d0a17442138cd90be2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1db42c849718066304a4b0c7550e85133e1b382231ae9104e20984cf24c125760a48ace92b72f544df4927844a3fea45bc5d51a5e17bc93648a1a4ae2e7a339c3650f6a19ca44bc03913b12186114927290ab3d4464e904290a7218c20446938ef20b4c34947ef8eee126432f888910fa1fba428c4bd0851101610e818f037d0d2ea1f93f4804f1b5c1a54017802e101496d4017880a009c00b815509e1149e3b685268b4300dc2d0454f806217742a7912a909f17e451248498eaa1d02406c1150851200e11793d28f9305741ea87c926fd1e8e3ae82c88f13057c28b93128e970d9456d4735845e0f141f84723a0760c3c7af470f8cbe2ab2343c2e318c1121e1e084872439192675f8c9d1dd518960fc93d28c371df43c980768c33158c23345398ade1192299c56f08d9148e264842c8a0312fc233449581d61252253c31d1ed912961b583f289430dac36b834d03f6468a248c31d063e0c2c760447f8ade13ca20bc23323450cae10f854516850a86299872281ef24d449382d312590236150808d084e1a740308da71a7d023607b8ff301ee0a84046842700c237d411986f50eba0cac50240f7854203dc030909f0803281437a43e98aae14e2195c0e125a50ca631286270ecd09d613a8ff285430a84213801b0d3a2bda16fc3bd14310a86150808d084e51e4521859d15ea2be428d8d8f193a43fc346910485bb37541fa42a18cf203dc13a8b0505420dec33c8a45084e225c30d851906ca364a150c08d084e29e41bc947905421a3485a8c9d1efd0a867bd90ad28de431213ac89f046b006c67e41f58dc2148a07bc06101ee48dc046860323ba2ec41238427080208d433581f522d2124460c8509036e193432985cc846b018407b8089008248dc046842715ee227c2ce8bb10822276c57a81f5093e08a43bb916908ce2bbc2a0865f01a2321a0c2cecb061e3c0a0a0c2bf269a1ba2098d2070b9a18ac8b3412fa6a208b410a811f017a2eea07bc131010e2c1c5d88083048e02342138061080203dc00d929f025e02a4907845b1a5209d438b8cd707461cf4275412f810e2ec458380f7003602340a080610c0647741238427025e124207bc13101ee02340438bb102822c1c030860323ba5044123842700364a7c34e86590b6e08d48b484911832467428486e10ece1efc0c2423580c2100405484571a5213aa098c0f7011a021c5d88141160e018430191dd2822109c09884f109ea006c94f86ab0aae115c248919d0dc21d9c0c2c39d0e4504c600d81310ece1b840fa849082631ce427a40f7811a021c5d880610c06477421380f7003604c4248818503eb115c27a4185826a376a098c087026203da0a0c6250c564a7a098c7a3160d03de0438bb10106018430191dd048e109c200802900364a7c64480a9092247a40438b07231a2ec420080610106091c01483430c0637fc06f91dd2822109c94f829d065608d411680f6825f195c6eb40f7a31a132c20d835301ee0f9457b40f781ee2bd45778aeb153a12641d68e510f7e07d207bcaaf16ca2d7c5aa8499031a1efc1948b62811b109c030840116ba129432480f701060a8404680f7010e19242528427025e180c8e78dff02621c3c0a04131825e1294301806123ba0b7432480f701be0f7c1a984270d3e104403684cb0272085c11a8a611712061426e8b7a825f192407b80df00c2427c166875d1142235a046c64901ee037c04383df094a01840468135026604bc09882df059a17ec71a42df810e0f7c2138603136630641a18f1323d2105a046c64901ee037c043808307be12945ae8061080202340aa86031bfe4d4411691dd04290a8604680290c0626cc15091dd00364a7c64480a90a02124216ec42705b903de21380f705bb129c57f40f78e96192425284270d3e018407b804301120a1484f82db084e232a16dc9f91c622e22082c56308dd03de213869f094a03dc1428af681ef1d2c32482ad094a0d4c2538b03082211fc16f8b031f623edc7668f9d007a4784a358831105220ac7d2880310a246ac16e82db0c86191408280ff01ee18643b78e6d08b20fa47d9447f855a46fc3438f27221a441401d87fd22561f6c3eb88550ffe46ac16e86430c8a041407f80f70c3a18643b78ead21f6116488483e98b161cd425083e9028a11fa343d1bf0f121a1c895800100763b5c2f88fdd18d51e267f6880d1e511d2e25284a7084e1e241428aff0e9520362f888528e97192415684a71606109c40691bf1fce44042f8874b0c1d20362538b03084e0b7c7d645aba7f216aa3d6c6330ecd1e262538b03084e1a7c5718af68e1f0684379ca1118310a86150866f253d19ee58d849b16511926253842715fe1294387808d0026109c34f80610cf6022432484270d3e129433d8a4d142621245858353082201b43c48b1f0a2e1bca3c4c4a50e1e109c34f867b109202340b4878913822cba3c4c6e506ed19ee25284270d3e104403680870cf61e245448a7112ba272c20d80cf0b3a0dbc542895b1532198c24d82290ee611f4643884f0a821eb45e981088f1312943c4836f084e167433d808710921a7c0368b8f16f6106c4fc8b71169e2e2424d93b68f13129404384270d3e19ec4b0884906ea12943878a0f011919ee0438849094a0d4c213869f082201b427b867b06de25744b889750de625243c446f38d9e) (ReplayFast.packedGroup 6 0x195415b8217268615ec0cb838311be033c1148687004202b41c3894d0cc6126c9ac938d0f4e055c8e3880f06a2234480a832d12790e1e1979185073d00861cf80270aea0cbc32a91910042171c1c3844f095a11ba1c3c32f073e19540138575097a11aa1c1c39f065e009c32a91910aea00842e38c8d018e113c652432f865e009c0638027065e08b41cf83830ac24d221c1c383065e009c01085c709fa113a1c1c32f004e0e7c2ba8500865f009c1cf91e7065d0e0604c838105a20b544ca438191ca0262197c195103e1e1404c83d70496091c12488df12ca251c067866105aa089c3bc92a520063ef4689881907020e0c3c7832f110a055c582893c864f254c440807b1a4624f215cc0e10fcd0ade1cf80270caa46444ac4217804e29044af4195804e0e7c8f3894707561e12013c90f004e237c0ca9287073d009e0ca91ed049609241cf923d12820adc4a38217031e15ec04c82d10436033c1eb82b90f1e07dc01388190fee204c49e8c0907ce40543a6832711a10ae61258247057224f403d895302be23c215cc15d11e10ade15b8195073e256432a8554804f026416880cf07ae092c123878f103230241f3877506a6009c4b542b7856e18e404c894705a2085c1cf819512ca19849538497260d0ade0ca839f056315a43a34217842e0ac41d689468563092c124839f247a085c5628984842f47b40cac217049609241cf923d0132091c1588941121e257c0c6821f032a207c7de838305720adc171893d0c42251c1c38920832b092c124839f247a0652310c57901320f5c12582470ef64a74410881903ee188444242b18132085c158824b04920e7c91e8941121e257c00d818d043e15e434388df2696251c16989b312c91a1e1258249073e48f44a0809907ae091412382d11242251c1c389c1127a1a1c4784217849609241cf923d01320f5c474934b07ea0fcc46f821711e22504487895f019e06342bc8921070e0dbc49e86878d0e25aa474c24b04920e7c91e8245128e2b148078f45004a0054186815511d51e161258249073e48f44a043f18a8e4dfa198c819238e20841eb80cf044e234419881f6873f0fc4125824911d225cc47d878507760e7c0ce890e91f7207c04c824b048a091c1249127061e3d141578f3a91d7026412382491dd23b841578ed491d30fc44a348e78496091c1b68026903f026412582470492403c81882af1f951e1656789468c431b0c3104677a71e164a1c6c38d12e50fc63c2892112e60dbc1c6c6bb12d50e1e125824706d20d240fd83f086ff08bc9a4409981322a244af40999272091c1248e45013224820cac9410762243a0b1c2c701d707f48cf4099832a08ac1bf893901d6026424b8245048e237c16b8387253a20843d5894d02c648a21c3c93907522a641d58940832b0dfc3bb8387147a23e404c849712724fa43ae819512f20d4c1248247058e082c544824506ea0a34036842725a2316457f438786fe172c2dd85c70b86382c124824712720b1c0fe93e9233e0d4c9e980990eba06541058777092e0914146806d084e14441c38fa32766057c4be43878132125c544898318964b421bfc6771271026649c8387013207bc47388e909362c3c4754099927202640f788de813324e4125824704924fa4163875d0eae08140ca83a7013224ac40f8928813324e41c3837f071a4fa43ae81950492091c163820b03fa196c8e688fb130225e43bb919f27a60d4c47a89831e72146c43a8d61108e30c420880990fd614444be47eb8a36057c18889268133092c123824920263f3c04c86230fd523ee49c838706fe092c9f487570492091c1638205074e091447d8985147a0d4c1718fcf1ed623e47d1909d0bae17c4308916d28b523ee12593e90eae092412382c7040a0e9c0fe919f27a60d4c12588fb103e263247dc24b1f4623dc40fc2e3003640da1c6d3e90eba06541248247058e07f4075898f125e25ec8cf93d306a623ec7d189a086ff0e1c11480ef0af224e4075824704921dec1c6867705ae0dfc56d929d103e4fa4163875d0cb603340ca8b1112f50dfe49c838d0cee0b5c1258249206e0dfc8044677961e25921c6c939070e0e34125824704924fa48e682c70eae19dc4c548e981d6091c12491cd133d0e363bd822901d6092c16b838d25224a7440f8987142626642a28543122a2eac4d1481f8a820b5c40f438d87522a644a04387951224e4075899b12662c3c4d7865f0afe092c123824903de4fa416388e911ce1d743ab80cd040a07f40ca83a712fe26241ea8b1113260fd49e983a9120626c41108771071a0b8c809838718c12c461ea824b048e092416b8779044e40dc8048fc107020cbe1c1832d065e497a587c24704924732585cdc1078d2c16361835095ff264c47c851713212b8e0688d8091cf2a2449c80eb15c6239c4744ae3951224e4075849f093a266a56dccfb2522239e24c88e6959f0ebc4a04ac5921e0eb44a04a99849609241cf83a1040a1d5c60e40eb81d619d460e4a899272091c12482c7150b07f48d94a779f1a0c3c8474a4d848a091c4e044ef8ac613ba509c1a9142529161df946c9457168c5fc4a258be2175c3084a19847e17c456287d0942f00f48f9840e9427092c1248721074d28463348d1493b305dc0bd8e1a93830dbc14549b3898a1a724adc77b12b525d63ab87428b23)) (q (ReplayFast.packedGroup 6 0x193432985cc87e3193c32b893287cf01049b341f583ea2ec464743c582661dfa1d1c50b02d214321c6c6eb23760e0641688291146453c86641a983521c84a3683a3131e226c65943278cd21a72006c6210019089e1908efa82ff1e74a03414da29e512c1928192803b063c1f8400d91be00740a6800d130605fc49b8369147905fe00e800d048e092c0a6898300f626ac483815f04420e0401083a9132e0d841f3881d0f6a16bc3a6817f0f3e050c2b184f4801b0e0400e824b048e0e34331800d00f60dd2006c381001a00841258025048a092400a8227078a0c9c41a8f4f06223afc0aa81dd089603f427f43c5844e0e041c6866306a600740068021075201b41e28995134e1dd411d43c58132033c1258771078a14946c084b113221e7c4c987eb20710f163b885cb004a127c25583c5132512ae01083a9047626942e58025078b12ac27389ac847714649a2422787020e3433183530b8e0264067800d00420ea41eb824b048a091c124890511f223f43308771044e0f9c2be86c710322214146806d1b02125c1e284ab12021c0c386890b11ee08ec96646638f0a0d8c1b288f88b8f0e341c0801d06f623b41b28784871b05341c0893d11e20d943c2836912410e063318098829b0264331801d0702003427f838d02990f16482849f120505361c08025002a05540a684971232127c2ce8916829b0534478438d80420f141c645258496091481b830f1eb50e06192801d070229d41ba87848897092c122825f9cc20c3c7404107861e40ca00ec01d10360e04292401d848a091c00e8015001a206c1c085c701120a2c1a988e700da0264067802107520f5c24b844b106e088412f8981132a05741f3874d103a20843da87ab03ee39cc0bf81071b2e06bc5b685671231097e40d849f04be25244c9425f893e0264330881b0702005400e85c7106e0884122824701120a2c1a988e700da033c01083a90ef23024639881d10421ed43d5810710761b9404c824b048a159c4bf815d04be05fc0a1803518c63674700483b804a00540aa814d1292245a41bc021120a127c481856725f20f3a2e3c6e5048a091c19385af051a23b22d7c0210496009412285bb0b8e092400a88351e863d3c18886a71d7e05540f08f5f0b5e3d8c5a48f55237620b445186c10e4a196241ac071061e0c842f08fff1dca05540ee81ad1d023004895432784960914193481b949a24823c2c24b048a1afe7a8830f205d198e16a89648c4328440064525801a13fe12284a9086f3d6c64e9060866308a408542d18a8e206a006c00d11be2524168894c864f37e41878e1285a3172c2dd85c70b86126c584423b83f237020c9d3fb0c21053612582450292051e772830f1d7d003646f8193001a25240a3895f121e053401083a9013215144a382d12521051e4a4895f001a237c0c9890f028e05364a08a1312b1051e11485790132033c01083a907ae063c2a28941129a23741e0866312e633843b68bc70e0625dc43a89890656187444286bf0d721e1421b814d028e17d45ba4193801a25240c9892111be02641eb824b048a091c06782d1121e25344af8947043606342bf89c112d623c43b98f3901ea0c9a0c9c94912be0034010837d078e24844878025048a091c00a89c112d6055447881490a363bca006c99b133e252446f894712be253404c802107521dec6a9929d10421eac439802d1032471c426929114fa198c99d8bc9267236b4049800d0a4a20d2006c05307fa00841d4929d104620643bd82290af2026406783d70476233c27f8795107620dc006884119a2064c3c78621066205cc47a483f897a10c241ad33b17924ce46d68cd1108a20fc3cd88352856145c3ca499f8132266c46f82d1128d266e0108245048e0f1449089c10719157e270815109d901a62af80c1088e119a032c06900c9266625f819889bf1c542c788ab09d6343c32784df0b99263e0548635054d26361888f66931703a4014433589b21efc2ac83349037063c93c881b10d526260c7821f0a5d261e24f822924e9261624e90f28a17142c64786d905f518563818543110a21d42c846138aa216640fd87be8b3f18542cf86128bf700bc62e41318bf62bf200bc017026104be00b812e92fb005c8a2497b802e34a20d1c01703451c6600b871892f3005c6244953802e36f249cc01726a124ce00b8da8818b005c062466d802e19b20ccc017033124be00b8c7881bb005c06e492b802e420a494c0171751245600b936891ff005c58648fb802e477a388c0170e2123ae00b8bba91d3005c89b4029802e00a22e6c0170b9923961d992b2913b335c055481f802e020c6cc811e8c8b1cbc3224813807202cc20747bb86223d3a3cfc5cb0b76171c2e188fe8b5f16bc44e87068f0b092c12282470642393a0b5c099055a092c12385c3049205aa3a6c223160105ae1a4816b04061d541d346938496091c70646878cc21a4a2c7c715205108ae115879e84e3172c13845698ef626fa2b0c22b17c115561138d748a031b4437a44fd813e18ca235c44b1b050eae2258db6873f112c6da40e7802e0ab404c80e6870f08a44ff438386ca1eea0ddc35903750cbe1a98b2084e31b6c138432d877a163a15bc2191435085e1d58a0c832f49fc88d4195a4562072013c7d1104e3492010c32f0f0a0654013839f01320f5c12582470aea) (ReplayFast.packedGroup 6 0x215e8a7859e909f00b48cc44b988b612e21d0cccf0741211679c90c919a92106658898d1d89111626c844490770a740d2932322cd1fae1c891a88f9f019c031820e8f5b12644e44791827e1acca0647858ba644ea3c1c05d00fa016c232439b8736083a3b3c0430d591d8e38b83c10e851aae1ec834306821aac053820e8ebf083c49c86ac8e931b5437d45118dc205bc5f28a4b005203740d2820e80cb109c2884005800a019235ac00526cd0f9e00283e68263001409846ad800a45e20a0c00502810ca600283288d5700143d6412f800a04ba322c0050e91188e0028c5a813b001404e4621800a1aaa306c0051c8d171e0028e4c8b0b00143c14583800a1ab22c0c005274513fe00293ac89ab00144954139800a04e223ac005122911ce002926288cb00148bf443b800a48821e2c00511b50cae00288fa84b300147e94215800a45c2109c0050ecd083e0028214833308b40cc4209800a07148bc42018b1621bc8dd41938776394206bc49f163103563ea914f2859014e0c7832a804f1d642da825a800b009c0298004804f009c00281930ebe035437a843b041e0a045e891f506ee0cec06b41938402001412c805108e619140c980d50bf613c43cd84cb1062332c27f4193800a096432285850b06064c6a04201800a009c850800504b219142c285831822064ea3d84f0824b298435e8b4e81af001412c84730c8a30443108c3b162e341a01ac791109d001606b8785000a16042c2875f01aa1bd4107930d0b3500160c980350c8a049469e84650b8e0f140028c4c824b035c3c281250402082406a891b1835082601f93cd104e215c27c86a509aa002c20c847501a90806092915f104e08246228200841304941908472840300d432281431a720f140028c46824b328c3c280d7180a064c6578bc1104e457c48d80d481af08041048473032600d432280d715b2078402181550f9a049464b8d3d1a721a942f08a3e8403064c01a864501ae2b6410081e100861f3464b8d411a721ad401f949501aa17a43758d9c8413050c100c19309e100d610486451a6a00d464f832118de04cc06b8ad9000a08046214209806a191406b8ad9063a0c7c64b8c5f02660014616820183be23320c9c0d715b2132c274846480a74284013403584120c7c01a8c43032633c41208052832701240138763042644f48fa85b505020b343ac40538b06161412c860d28f6082418f8035188650246bb8d6d0d4a0ffc06a84750402090c41380531076305a029c5830b0a009c12c860d28f6082418f8d6d0d4a0ffc06a82872536359c2d988b7292a35a201ac5830b0a009c12c860d28f6082418f8d6d02561a941ff80d50ba611d401a819319e2090404882010fa21f3c413878b00a6305c14394791ace102c6bb420181ae2b6430f86231aee115c6b5419384120c7c6b3802704120c7c5458d6b012600d406a85d3249e064c8508c16832703540298829229e209c2c18585004e0964306947b04120c7c6b6812b07fe03542e9847504021df411f843b06760fd40c9460d8c8a34d418f8c6c804f18340138d4d063a0c7c1048c9a8b4f07841e740278c1a160c2c286451a6651ec6ac86a507fe035c56c80d508ea174c2d387eb1082326c12d8c3f108a33b412088931ac6115c6aa8623004e353a449c60d08ea160c2c286451a6651ec6ac86a507fe090c413840b1a9d21161008391233e0f22420c60d10811fae06b856f15b1169e30686451a66035c56c85a70e7a179c06b8ad90e7a358c2da80d508ea160c2c2947b1ab21a941ff82091a9e463c413824319da0e448cb801f0551169e06a860d01ae2b643f582090bca358c6a7857108ea18342c185850c8a34cca3d8d590d4a0ffc8c788270486169c67647eb8c1a326c1908005187e1fac2f34841993a353a41dcccb1acd19161888644906f2f3c8ea85fa906b27244e385151399191632284729037003c5684645861e19123f5c0d708c62b62322c259000a30b465a80d715b21d7c37a825901aa1d8c2c085851926117c656869d0d1a2362306c60d0c891f1602187cc8c8b19143e2831508e51f163228c5f194600f465a80d508ea1e7e3788d9c8c8b0c1c18b8143000a035c56c8c2d192e011c0ef87cc81af035c18b864481af191406b879f061e34ca3cfc5411a5519163cf82090c8a035c18c8d4e8f3f328c322c79f007a082406a85d50c8a46ea3cfc79f01aa1754207864581ae326c414914f01aa11d4376920a8b0f010c0aa40d781ae16142c392490a822f6427a460f8baa30ca2d7c543154111962c185850b5e51ec2e38c7a81af1e7c06a85d30a82119406b8c2d000a050c18884f32922325a06bd1bf01ae311a232c79f0a8216142c1846519260c3c683947b09d5119621d80d50f3e084c3b182cd0ba61194230860f19463304397838d1969183e06a843b04261d8c166846508c2174c23a8c9d1b361a14a11864488cb174c23a85410f8a119454587eb0d1a183c449882f2376328c6cd8c4f19ed1f1623a93a108b61fac346860f1116224c8ac882f237633dc3e28d7e8fd7361464e8cac8f3f09642a084f48f0b362c64e8cb48e9b3af466546b59a7a13e469d466382be249a310c3111a91171e1908cae8b5f2a3c62f830f18d9014e0288053041d149635a85cc8a172cb435d8b2a89ff361ca488d388957231419088ba8897))) (q (q (ReplayFast.packedGroup 6 0x6c4bc8df48fc31f844a849c1a0a23a0c8259043209e411401c85db081e17bc413915f083212ec27b859a937f1a0c827454b8a9602224dbc16917490b2e5b38b8f14c20b2c5bd40f783de03da32cc5b70cb126963f38a048f6f193c49944b989721eda197c32f156a1bac827498595ae275c24d8ade8cf7282c91840d793c219ec4f0898501ad25f601c8e6085971dd411d4279a7da017c13c80df0595245e4df9030913b004c9134667954a2e3a0fac4bd03e9120657c8a4315ea4ed457841f58d3e019c39b81f524ba4e6a0facde303e90de6a0380b90126401a0fac1f5085219e4033869f113a47341bc869d0cd20034329871900c2235c1bb919f03f606da1bcc1c306f212020fac89d239a1a7c329869d085219a4333806103ea235a26ad3fd09a91e0e00c87828cc7145c331423b86ce08ea00bc1ef002d157e2ad855e91ff4fa44be483b83de23fa38ec7711349111638e84448897038c41d42fd85fa112a481c49d25190bf6033800c83df07bc00642a9872216dc2da82fd055123f6042807f010e003401448e984ba273246dc5d114311f2610c87c8917b00cc54347ef8af61fba3a8c7710ea122ee1ea8c60832309040c848b78dc22f9245acee706423d4244ec9c30d39120653c89c087cf120457c41cd83b207341f34883a08222dc7a847378022492a1ddc3bb16d11a865e58ba48d2f3bac7aa830d206516b67aa83211dd514fe47e93e68a4711a4227855708dd132618e830b1edd13161a688bd11d50d2645a82470691037601480dd113912e62cd80750a1e11ee2118696827704ec10741a5803e06944db443b811a10a21e5c36f0795085e10b8a4887cb4ffc14642f191d2143a139ce730d31066671f8dd880cf4c2c262869f00ce066404389030521066657d8e7b00ce13243584067898a019a061c8bb0425019e061825d06e6019c1198199050a0a0448b925d0e6e35ec08b41998466030c92e825d06e6496c6bd843a80cf030c1238199050a479408e806706ea09cc25c852308960a569c0924880cf030c6bd8285023a09741b983e506da10ec033419981860f9434e8bb1151a148a061c0c3098a10c206cca0d08f62daa061c4c50d3e195406180d9010e290c57c8afb1106248416f81991539036634f836b06da51e432a924315ce1a743348aef01b2006c32d8a431246248448f8aed0dca1a7c6bd867915f64ebc1dc8819238e0af499c829311b61a84178853f1ea6416457585d70be20a542d640c3810e13146f18376817b02f4061802894470e543114a1b879e41021f6c21d07d90eee55d83bb1725285e38a821294274ee40c04a0d87720edc55e451187ba14424ffcb0b079d26662ed8b970c85181636f8604845b08b44cc49cd86e610ea4e4c203015623aa059c03901662f5a4e3c3dd11d600a4107813b06a11fe606c87f8833313140cc46b19b761bda0b4c1690d6125fe2e686dd12fd270e3358a8c93833a0c82790431ba23eea083c1071ea918fe211802884b3176c397863e83eb1b840fa825917c90e6e1ee816f0736467225cc4b923c926fe1888ee893670c8477447118c9619443888990936317542e89068935f00f475f48fd862e23f245ac6df069921be540846684c70104925886e814f029c131486f916a21ba4d6c29f07221b7c1a846b189ba1432272cca909ca1ac24d5c89b09e1269e537893f176526963b9876917e5268e3888e9c93431884278499f89ea13ac09a88cc92f725ec63881388c8b291c8ce4397872e1912499c9330de9266e194865890df010472183e68887195c32786de854b08cc1ec810f018a02fc063886f041d07fe22187e6823307fc108811885470a8c15280110b6a44f24cbc56f08dd1ab63768eb88c1b1ab40aa881b0c1926568d484f290df21bc1e6491786d20a42306c01f01d9045e21d860c80cf09741b993ff04fe019c48b842d0223045c088820e9327195434c49918dbe084a4c6c755072a0d32178c3c905e20e824c4cf6506223b0a355c3ef0d5509f61298255001e09f24c1c5492935260622e92ba8747226c1d148bb9aca1b742e6462da1360c347944185830a22ec316497f884218124b9c45d09e91c7e11289c281330ab404c895285eb0bd41d3871f0b9925ae907846c92bf4f0c51349598ade48ca4a6ce950dd63a5a41ac93909e51b7e36f86db0b9914f651188348347068c29e494788be13d24a0cdab059124f631585cc8b0303ec73441718b02074c0e38170872f0e5c1074939855a02641ef864f0cae18842e648f391e64af2495c73b0425246648c86ed0dde43ba48dccef133a35ca48cd0a70dd6429248bc4bf0e6d2456a3981ea921f1794612427d8b6609f2485c32b0cb1241e1419216920b068410741898bca06240438903a8120472480c27d127223ac107400b82f22f3c50b883100161e6c2fd44d5813e13541c748fd86323b22251c58b0946370c204445180a2114226ac09f08ca074403384d482e305c410748fb86423c2247ccbc10dd6215c414432b92660caa1c0c6eb07022f0247bc03f0bde23c247ac4f70f2923c62ea8db091cf175465f48df8baa36ca08fc233023d0cee19d93fe91bb04cc01448db898a194c38c47bb86421eea467c62b2621231605f80288b07160c17d46318c62113a45dc321030922de18d8ee691270694437c1a100511b4637c86d105f5) (ReplayFast.packedGroup 6 0x134020808900b6020c02e873724ce03149f78465039a13d2062c04d0082022402e805b0e6e499c27f8371009a0104044805b00be1cdc933808300ba0f7436b835108ca07344ca405f81060134020805f01120454214810f0226045402f93ed00822c1c5d880c50682059c7c3881e818b2ec4123809d041e00a40d0813d0de5020e04180c5138a020c033812f009a043c0898115018a0ddc8fa82751fe6006c9f68279103e04dc83f827509fa0f12097c0c506ee2e1c02691f50106342c0878113018e1d9c1004083818a0ddc04183d90e6e0134131920d24cd020e02680410112016c02f8083170e03141bb8d0b009a010404491f504c61e0c441411f8c3e1a0c4cc40f794662fcc24d8bde81af0c7c75f40c5823e031406b868b009a035c087811300fa0454033801b011a0f74020806d170e3fcc13a80f7253e207c6448277120206140b3820f0282068486382ca81af0f7409d80d6818b047c11d807d0d160134087811507ba010403680c5048e00840b583a903ea0f1a062c04d022a2e1c8fa8f51021e044c1ee8041025e1d9c77380c506364102062c3dd009a043c0898115008204bc1e380bf018a2414014423b823e01348fa83dd00820224131839b0f062e1c441411f924201341ee837b0276044c1fa83dd009a0dec08f813b021e044c03e8115008204bc3b3806723ea290c11d8a9d09ae2bda11dc041021e0f7408980ad017e00a4475897b026e10e4152413b8476013208fc37b07ba01341cd807d0226043c08f80bd842a1d9c0ee80210179047e02691f5023e01341bd839b021e044c03e91f507ba04ec09b814688730f7422183291396195c39d83510bfa14921cdc04d07ba08ee39b8263249a499a09dc04d0082231209bc137027507d60338bb7025e24dc49a88ed126208ec49640d7809a0104044805f00b6020e44f91810385013604184bf01ae010c02681f50e6e22744bc4185873628a206bc083097e10e402681f5030a47dc7c380d71976467c1e281fd059a37d20c2c43901062274026808d00da035c90b83f70916166c3f0818489170fdc24b8c8f16fd12068678f7d28de42c2003c5d7000d10e621c8e73282a22746d389a112a1035e06b804c8873020c026808d06ee323c1bd8353092e01b4955848088031a14883404d8106013425f8736827313c437e9415027200a4122811f8496051a026c083097e003444e804d07b2047c2c3822f08ea071c1fa434ba35213aa08fc11f09e2226c51e421b9dce0c44817405586360152100c6191169047e0418427191e22743f089510b6e4a6c0a3404d823e01344f083710df906be44b900080ab0c34818404d8106109c24b806d06f62e1c6868d0920863a0c82290511382102c01c8009009a015402b883101121e940218ee7017202d410d81af0871047e04184270976047c37282010086022402e8c591c823a2c831803920ee418c83585df069508064b98082823f020c25d845d08a651e4213837b170e412c82390431d0641145eb8093104e20c48af87a5023e48dc7dd88f50b35047e821897d1d06413477381b5017103767a98c9d20a5036e3228fa881af07d444f40838876485c21b843b01ae020c2ce80dd0852106c245811f0a96270a06bc0830b3a036a041c43b01061bf420080d70402038433292af096e020c0fa8b87209641444df88d8880310ec06e947901ae080423880ef01061bf45c3904b208625f422b84a32099080621d820101061bf2100c0d701de020c06e8b872096410c7418039040241448f088310f4a410c741803901de02d4a12808b200218d429142019d0600e4a3c8f510bc63114418882d0f4a21c410094252001080654084570a4241342c582010a9a1c940d681b91435041664e869681af07d406b8401010610a420d88cb0dfa2e1c2cd904a81af03740fa84b9020a035a25cc4570b2e035a200c08d274e2772041ca270972020c11983d90cca335c629807d080210a225cca270b3a10ec4c88a190107289c041859d03ea0f643328cd70466314c5274083810602340fa84b9274e37d225cca270b3a264206dc1f5149d020e1bb8a27010610a42ce80dd0836122c2cd811f20c6152c56440838b3a07d406b91e90466047c06d8429010601f433280ef01ba2ec428894010b66170c2ff93db253600a41779421097128f690b8146944f0dc44f0837a9433152c7398d9708522274030808900861f840a342f385e60d42506c9d709d5186618c83171d7d03ae075848e8aef0c2c18e8f6a881b103451242b99eb60c5c82440dd81ba15dc30c40dd8852186406e806105721bd24d9c9b31ea50ae63ae82b91409282e7ac830f2069278636b86f493af04d42c349cb92564d2a06ec43b01b9191664e90fe81bb485c30c80dd159610a432291e900c2020c4e5859a939b04cc52a49cb846614444e2c3770d151446288824b00f519161bd859b176e29e48218fbb209e0cbc4be8e4881bb0374214429d829202ca06ec05f048e18645838bb10c06020c8f4916928020dec60c86451a6e00a406e829d235118662a5843b0c311eb64e587ad1389152e022854a8c3318644e6842884c32e9413049cd886e07d406b841b13873904565499183ea035a3ddc32f143d051e3dd81468f730f744c841b39d6e06cc79842cb8f720b2a11dc7790475125693f920f092925f601f897c92f3)) (q (ReplayFast.packedGroup 6 0x1f1434945af84aa12ec0c28acb06ea2e946478427051a20448968882830b04f48e9813b20fe2e9447d8184873b0e7451d427784ee2b84572854315b90e762a6893f0f4624ec9df85af171500661ef85bd026e00642838d3704260e748d4401988a62094273801925621ba20eac1d50b991496143843084ab117412a8513a6c610c212ac45d04aa167422b87e3174a15bc09b859d07e60da403e84e90102149428982da8fc70f64565813b091a129c00d83690266160a162cb6b058a2e4212ac56f08ba25e41ba85710b7a24c406c8431085202143f182550f9a449a3f1c01b103e1f8a4bcc571152e02140a0487185b6036a0a0c1410f9a41fa24ec42d0c060a3220fc41f10e10b6e16d8187830e27dc24e8b6e8dbf09e45cf454b968227f416a8b9086731b7c19c4511930a144424f89850a9614424b3c2cd1282081490e40178b7a04dc00b4945877a2bea4a1c3b115d51ad69848af8837317fc06e81b90d6924fe5c98b530d7a2e3249dd3bf077a2ada49bc953041d245e47e842c82a3054c0a8802884ef09dc2a4854517dd0cfe55482d5157109561ee89171dd20c8419f82551ea524d61c189f886730ce41a6438d8ba60e32498c285086124b600d82c923a5244e4fb8b8905ae2d92482cba5094d09e6112827885870b0c9b745738ae613d2480c30b1e9d23ee1358bb691eb1bb43c2414182820c5c18983191d8905060a088ed863a0c7c76148e1885210c403092348ce328043778a028cdb19c433644b1885e10c425884248ce30c4c18c8ee88cdb410418f8ee6891b19b418e831f1d950b3e8e89249059d107620e86710919232e0cd80aa8cdb3c7c1908f8a81d345a45d880e881cb039433687e685a3132c16848c586423d6a14bc2970246024474348bd9ec20c3c81e48b5802650342df944e913b074c0e384728bc317842ef85d31f3922262f8860e8de71bcc7ab48839692041c25384c901ba1ccc1c6487181ca124a429c3211e311f8e4a286bb0fc521061ed82f69077160447e41ff805203940ff481f91fe292c3c1453d87ce14f416a88d89023419c64e8f60901b3c9c1869098810f021c02047fb89d6160427347e393e2259a28ac9130a291f868ed8e188a2b39dc41c8eb08597074416543e7934e0f9c28a8a7287cf269c49f8942858f0f9c16347ad993a16b22c0c93b09e910e61598c9d19210f9e56583e7193a160470142c7887226ea073c0e7058d1e662ff87991c7a3274702427784ee2fd21f2c36907c91e8e7b8830b1f1d1e6607d8e6b1d7651bc75545158a2a146c535455987b2285c2ac89608f07474416647399136051a39bce19193a37e238ec4f509d604d48fc448f806600f46f5432b801222f2184c24904de0b041954055861201547a740e9891e12340748b4a8e1f327408346f3993a4172371c281239d1ad67308c9d1d091abe82c8e1720a607647de469b86f61a4e135828c8ccb1f8ca0342f38f460bca32cc7e904fd1916146837a8c6b49ac146461981ce459a2ffcf5f193a4192179c83b058e082c17980e68b87104461845af8dd63e2a10bca911022085a2cdc7ad15061274549458b8cc2222207bc0f70d76287a2bbc71d0eda1ddc5fb40e581ca262a2a6c31d193a148a2a5c49913a514962bb88e085431ce435782a08a473e0c187908886a323ac1a844c9899229da290c6eb1cd901f6278889b00f9129e290830b094d1486846830f1f1514464c289d5093a2b5227fc7550eba1d8406144fda1ba32747c544d797460d94533435986b20d5c1b28b508983078491944b9851e07d225bce2f01f63a6a1cbd36f072d128e8ca8e94893734fc260449180361a6a245ca3706b62aaa242c9bd288a27ba232caf512b62bb2221cab713a2126c558443993ce278c19689ce8807416c397905686b3294c1ac8a6287cf38ec07d8ea8878b1e6457a439b937a27ec4fb81f313d50d0601c94688673082c4e4431b8e2e0f1a17ac5b722790b2e0a881c5000a00a2152c40f145623c213cc229043e26e213bc54717d509d62a485ae81db12140764235a3f608d413a42478e7a165a0facfdf03e907360e6908082d71fec123413b82d604ea123c247085d04f6891813d027109d682589d91de5098e27884f50aae51ea12ac5e51335091e10981310dc508ee429851e846b05f40bd8dec84071ae43e841f594861bf475981f503b727b40ed41f58dfa0f9a0edc24f04aa3df20ecc5f1056907560fd9230839f15043b141cd861e3dea0e5c661155907261838f4e8343290c1ab8ae8830b226c275416b862e0c4c7c5414191f63dd209ec3171ea504ee7be831d214904e68919040826f171432c40f781ee04dc517849d17b504de24c849f144104be02181d503921ad2089c3391f31043e7498e6e818b03147cd40c7861e424a062c30f212d02f624c870e81070c741858f6880fb1244420405f883a100a02dc1db039e083a026c7ad093e3622020c041011a016c406804c8083013402d8115085201f4041811300be0f6405e810f008239cc37a81391dc6281205fc067046a3fca05ec10f022602f2044c1a105e9017e02f86fd0105017e041805b009a043c089807d00be01041b886d7018e02fc4e382490496008434983c7079e080c6e0405d83ae072c107405b80b61cdc026926707b208bc13183f480b7013439b926700b607640e884f480b7) (q (ReplayFast.packedGroup 6 0x81c02f80050032021414280c506de474c50788fe818b001400c820702760a1402f8287010a0b1c0628429048e106c16d80c701b50316002801900be0a140428207058e01ec1ba898101890b1e00d89cd11fe474c1b48378818f319470882c7018e3e52163cc9d1e7e3eb473385f10dd622345eb40c5800a0064103813b050a0a1c2f0801b00be13dc042807f001a109c22e8c8f02d204c427a84eb06ea00a447f85871c22136404581ad23ce0efc2a5932105e2031419482c685e332748dd883110521e948a7932d0a2a39b472f85210be2482a10bd06d0f2a3f1a103c00d0032017c25e842908421a7432982fd09b62494275892f0ae21f120eac01f09ba0bc2098cc8f0745017e0ea8005003201fc00682070262140437a8d1d085222ac50286570ade017c2854131800a006403f81d5040e085c104800d1cba04ec39d873d07de479c0a8837507ba04c49d28424842f0754214420783aa001400c8287010a01fc142800d040e0dbc21482090b7a109484f91d31ce634740ff801f0b0227349cd857119a60e8410b9126840f0754002801900fe081c214849b048e04ea103c00500320a140ea842900fe081c2de8425213e0a1c1a1853d0a96036c35d939e840f001400c807f03aa082421441d5840e16bc0ea42078976081a1f7ca0d1cb9081e0028019050e081c0ea82850276397422e873b09d6275c8f383750cae148c1a1420783aa00642138005050e0214142800d098e1a54259820707de0dd2103c6510c96181410343ef8c961a541ec836923ce0de42438de5120a1cf41f7855c83ab12f422e84530b7a07542bd8d1d0a1507560028019050e15ec25e813b08ba114c2de84bb092e0214142850b0ff6160427587570eb6075439088ff09960f241b48ba50c2a06e431383298d760ca200cc0190861091e123859d24de0f3a2bbc01b18fa474a291c00d0036474c3dc862b059110f639c84f2872f0ca44fd4379939a160a041c0830a4509de308838d0b462f1c21e416b8c9e030a011c01b23a60f7c1094019800a09dc00c842f0dea1b54369800d02d6008c146416b8bca1eda011c7e9104900660b5883f04ee1174002800d00320dd439d84f528e6193c32b84a90f7219ec349802282d720fc13b845d000a00348f3930500321cec0b584eb0e3a0d0c26d864f0cae19ea1a1cba5159505ae13b8005107e006439d91e708ba0da41ec801b125613d440d84eb0c4205ac283842e865324745c74277907e114c22e85bd026e15dc230845308ba09dc35a8005051a09741b98005107e1ad430684f5169200641ba912d079e074c1a18693141206b4194839704be041c01c840f10621e941bc460d907e001431a91d284ef25cc374845d0952118425d849709d620fc09b800506d202041b7813b07de0f642de800d051a10bc12e86590fd2492428385091f4e266c30687110c2a1c8c38f82768ebf1bac45e471f8dd62042388c15312a61d7a306c3d9003606e430682130f3247c453f86bb04ed1ba622e86b5a8e613d233dc5cd11d20a32317c2290e3d160e42085828c4f27cc4fd89bd153627da30ad039061e3d72306c9eb13f626f495e89f68af712f409b4005891a00142bd86f50daa16be280800d08ba08543fd457b897a117422985bd026e00142bbcd1d1b4e142e2c084f50ff64b1c2c3881b14b512360208430800b010400242c793ea27dc2a189fc800b10c41bd857707b20034020837712e600148f3873b103610bc098864f0cae375c52d40058aee25cc25e845d13020ddc02083ef25920f6424b800d0b7a10bc22984a9058e29fc0e38005084a05bc49b88b6858f38440a183a906a60f3495882c7146a142c246805315e50b1e02082c68aef12f409d455d8c1a13d2272c75d22cd137e830860f20e51326137828a841334fc34e420787ba1c42044c207041100960128088894f030495c42a18c4e0a82246c5890aed10ae1ec8a16858718bc161424b84962372124c2491279107e006806712c9104e1ff841287eb16dc272439d8af6185212ac249135908260fc8208842b157426f41d58eae288a0cdc35312bd061601988f0827704ec1ec801900822a5c00684eb0b020614327865712c225d450b83f50c420754273418580321ad209dc01900820dec0fa4139971a2e042a38ab6815312a409d401984aa0064054871c8193136c4bf40a980320954a048914803302a412a899f0152006412a800d02720f6406441398182003409c837507ba032606080c909ea160416589168273003427a858102a223f4215806b051102a600c80a904aa10c4073ca0d09e902a612a8019225e07ac05483d9045e07a410a819b027102a612a8019262e061400c893104aa07ac898912f262e119c2c0815301ce02a409c40e7873a039c5d2866723a64abc0c38436873b2b2c438909f23a504ee20f81fe827323f421840198032095400684970976118409c84f50b0213ac09d8ba51f4e12341b4889b249a32842c384bb092e13241b4801b085e0f9425386e90ec60e72253d35522cd12369068587052104ee09d83691136129a09cc13906d22b2c27585ff01ba2e9439984db0372193c32b867b0b9906e649f8a648273483456581b915761bbc09c401988c212ec12a800d030a0dd42d7801b23a609ac16482cd0c5644bc2468ba50b0213ac6478dd70cae0062246c48d094e) (ReplayFast.packedGroup 6 0x11d430591f888eb03040e881dd038a077c0068301008e4d1c1658475085d07560ea87550eba18dc27f414d904e20a489f814c8bc3077c3a34523999641a20c2c03303090c0615980ad060202b415585e107be0f64603852323a61812291cc07191602b4155837304ba03bc2fc835327de22fc29145f98bf21816682830b1a2117e615983730bf235146988ce9133a50541438c0e8bf30acc185837319de35cc6a5899d282a0a1c60a45e18eca33122e9d16b28950bb638482ed2551037e06f81208587028c16145c981ce10c2206c7131cb90f461ea83d116890ed601b840c83630ab44c740d58bae03540d84305937a0d5c4f541858d0a17440c285a3287902e604887ed0f4246ac90280b9076a0c1205fc0bf0385035e4d9831d01ad135e26b836306c229ca2c2d29323d5126e254846e80eb01d40ea863e83cb0c7424d40a79852029c0f241afa0a23a0c0d790428ac3066442a44cf85160102245d1f70e7d0b0e31982c30425110ea03934106090d0e256935c81cf12fc002845d068617940738326868712fc00285e5064e117402084bb0cae194c229846124ca109c41d85b30bca01fc1a186fd003e038c22143438dfa474c145827f191e0d0a221c8fd0276435c465433f8b6e16cc60f4327852207d20d9c1eb0366023a0b0c7470c661cfa06dc06701b5023e0478a36821b097484f408f811e2a741938abb067e0db436b810d27160582086c32715760cfc4a48ab708862ae408689d1093e052c28b8cbb15662abc9c182d701b24f04948433f92922adc2218ab9021a274424f814b15560cfc55782d7091623542c2895a867f2a741938abb12922adc2218ab9021a274424f8225011e0dbc3a48ab30a2e49ec43c880902c24f4c0fe82cd04ba0d5c9eb416192922adc1128443157204344e8849f24f621ec45487a910ea471c440832702962af43b68911121a2aa419f866102c232da193c949156e110c55c810d13a2127c54e8f391102208c2678aaf0ac20c9c0f98aaa864f252455b8a9d08862ae408689d1093e3ce44408823099e2abc43d87a910ea471c28d8225064a255c554833f064e19848f588d1019e32dc038944b0cca042a2c2c5170a824f0432e8ab28887023c98e42eb882232120a5ca9d12922adc0a5851b0a2e2aec6d38ab28297252455b814b155e110c17585c900ce2dda221c14b155e252455b808f0b0a2aec2b08443132607cc3458aab13a2255c19f458582962abc23ec36f0df9110e047814b155e252455b899315723ce443d87a910ea471c2b08725044a07cc3458aab13a20d944ab8aa9064e47ac0e580711c46410a0a5c47d08862aec1b08949156e08942b48de710f2174c559814b03762aaa0a5c08f0dc216140a545d38ad221e46f3822502be19ca221c3611b4e2acc23e8443155615ee36b836d0ded11f681682ea8887252455b877b0ad2379c33181ed90f220240f6432795520cfc93442eb93a225241938ab685d301040fa408f946e2524047416182c24bca047c08f1ce62aea047cab70036146c0478ab90cd219ac2218ab10af62aa2047c10d13a2127c175808e821b40b454e408f946e088455886751552033c3348ab90036196c488890d0af2146c79c8aad196e21d443d8607238e1ea48f588d106620434048861f005a014405c808f0f3a44fc3be819104ce0ba445d42eb85d6146c51b42eb803608a42e9922901a2196c1758875108e4b2c23e45d38f5221ec79c8a368887019c33484428b5f021c80b41618ba2127c112857907ae033c46891eb0662043402885f10c3e00b40488611111644fc3be8191270e05843e5457b80ce27443b9884505d632f4557887500da471c54e8dad0ac24d3a193c49f1572019c2218497064d15861b48a370d7a2aaa2aec4cb23190476020811c82430104090453d8a36089445081808a4b011c02192508a470f641ee8a788533187c14c452185a622bc34344ed87e21be213ac15309d9041e13a8aa3165a2c7426c810684eb09d42a48545164613645934275953e2a9c26c82748a2b10cc48144e5a31a143c27293fe8a170a1402044e39c96386a26fc55109b2184c2cc87552379137615f84d488431084400910e89b738740bc8ef689671dcc25941b389b6396c0d944db9e3e3a7c0da90ec89671ddc5c742f18c3a0bc223fc4e708fd126e4298f8282d71cec0b5447789c62d9a13cc14b04f1111e22f8524884b1cc483d44218bde17e47fb44018c3e2d1a1f7c58f0c621cfa1d1cd9f0c210e864638be285ef024c76742f585ee0be400982f486f3250c54e431b8e7e0c6c3a343298bbe174c2ec910c85fb100488242f18bb2309a163c557088e11b213ccb5507622aba12fc5d304bd09de712830f1c0d097e37586c082734f0409c42478f6a217496786c51a41085e2b0862e818f158406382211429081e57d854915e9041e2a385491649036e25e80050d3d031e2b0862f14f503163b6859480bf2bcc57a854315f5006613c8476800b017c6d380050032081c09d80c500be0a140638429048e106c16d90731f8241c42f886eb09bd031e0028019050e0314103813b07522d2402f84f7010a01fc1428639001a125c213845d02d204c427a80291c22161c04581ad08a61854083825f141646ec4be8813104e457c10b91bb1052453c4168867104e45843af823b0a3a088413b40c58036))))) (q (q (q (ReplayFast.packedGroup 6 0x456c5e6414b8a3608940dd410d93de1aec4fe851b044a06ec40e887919aa15a424b810d0caa124200cc9eb137a1b9400d85890736125c21184970d9226f41af814b13fa125c4de851b233e35f411789f9011e1a342a4801882971cd40a58d7d1269108e34e810d8b1227e48e982db021a23ca1d5c83d19990e7e211839f08d60eac2be85790dd614744318804887306b4a3e44238afe15e425d84a916dd027604e88d085cf0b9c3809188880f1044977432b8bb60cac3e343ed9c4e32746fd43df833a0efc0f341458aaa051461843dd8996281a1edc6510c9624ca1a7c087097e2f72169c2d300ba47241a743d98036459c8e9422793120c3c11343af8dda3bda1d6c1490311008e011889c82d7008c0b5412f804604ba1d1c02313350e4e011892a8187008c0614171804605c208bc023022d0dce011890a867f008c3e7430180461d9a17fc0230c450af60118620856b008c23942138046084a107c023041d0ace2f2800505210aae10c9276850f146441c41938a92064a12bc6d50f7d08e6474828e80b7016c77b421185020cfc12b41899e3208e40c48f23042237c41438f2105563c7434182b31cb20ad41418ee901fe0af2159c2b3056b327476242b3842237c415a828685570acc72c82111be20a1c15582b5850647d2159cf2103123c8c7748685042237c42138f1b0bde3c7c2ed87c108150aae7628ee91e4208446f881891e461a1447b84271e350a1e77481891e463c843428ed50bb60a1c7708dcd1116456489f858c850f3c847748ed50be2062479186850bb6373446f8dcf1116223c72c8001227e46ac635940b055a098630b87588473021c6f88f19042306247918ee9030a3c820c4cf19193a3b142f28189145a37c20c4c1891dd2084478e810300363c84346869d13f1062678c8c9d1d8a0624108cf19041a3ba478484611cb200e41088df101f618347904211884e3c8478d8f1f0bde1e7a106c5af000900de01b85dd088504661eb858a822b17c42e940bf85aa033c1984065812618744da40238046019468580bf186e0c0418c8c68817f008c159803905fe0dcc0328d0b0be20f741ec8a750dca3672046c6eb076901960328239004610e2032c02306e60bfc2f882b307ba0f6460693fb0569008e3b282ff00ca02b41808c71011a502434c823905560dcc159875b07ba1d841ec802301de0dd43728393181e0c445ff408d80ca1d6c3b2876107b20234011869908c21812046c06700ca322c17f837304ba0f7c1ec80bf041a0a3c6758115055e355c3468b3c80cb0464108808707be019461787650d320f648e94065811a01941b9825d07be0f641a9828b017d0236046811919d50236032837304ba0abc08c828b042230f464c808d0b4201646a841198eb61d841ec83ad0eca019c30a4065823208440438064841b0f641ee83a280cb101c08c8211041a1d8430284c700ca1bec130421186e6097425c411985fe0acc11c81190422302c0c280051a0508461b982af075e084211cc28728290846159837304ba0f7c1ec8211017e31041438c1501f608e21d7c3db07be0f6429442ff8eb60f6c3b2876107be0f6417f8d271a02322c9908699075b0fb401142ff85fe35cc1b982ff1a4e0abc3ad83db07be0f6459983af166a1d0c2ba83ac875f0bfc1b983db07be0f641578b3516662d041d78d72880f0f643b0875b00450fb6043811885ff0bfc0568d27080e0fb465c4407880e455c1878d44880f101c65c83211905101e17f80ad1a4e0fb61ee83d90422357c1d1d3ef14e908463ad83db0eca08443b083d92142345c1e38daf0d32008a17fcd2706e60f6c1ef82ab18aa35146458d01055e0bfc599439380a200cc2ea85f107450d3e3bc83ec8583006c34c42bf80a217ec37591630f090af693889e484f71bac7e3423992360dca08fc0fd005a1e6c3d280730012101a088c4991e71027691587f280bb198415e405b9dd6173c9458ef30b92179477c86eb013a017477286a704be1c1c183821b1dea016c72a844723e9016e39285c90bca3be477986eb1dd60fe42d98c690816209c4149159229e236c7688907050237fc13d9255055a330c76e82bf0582016c35583ce80bb17242f28ef91de63bac37594930c1e20b42f7805d1dd902762e785e51df23ba439886c1061619b42d286a51dca3bc444d8791064a0274768405d93560c942e485e51df23bcc37585cf00ba3b741548ee90cda1cc437186c11da2169404ec5d3214237b202ec9ab064a17242f28ef91de61bac77585cf00ba3ba433687310dc61b0408f8ed10b4a3bbc2e984271bd9017647185b7072626ac43385c90bca3be477986eb1dd616ec634837d05de468472a91f509e2254402484f70a12141c211851d0a3e0d3c0148589086208d404d809d02220da402e82388b933bcc3758eeb1d7e179c6228829229e289476885c9120e3afc18b850b1dcd047e2f28ef7023e3be21d6c3ad011d0fd62e283f48587084416144158bb61f7a044c2050111085e1e08744818f031c2c482168827105420942a58ba20a921f2c3e505210c261ef830887eb172c1fa439d8eda0e7202ac3a900a9185600286988c270f543b486c90ea5184634d83748c1b1754306417d8de205f490c460d865650c2302c7650d3910960f5808e8807100c39984248bf30a1c90642cb8602011c165842e88eb) (ReplayFast.packedGroup 6 0x59e31c8087092e3b9c34f8cc682433c2c3418ed30be2048446f8e5682433b4c2f88f0b0d063b9c6ad8db9111e0ab415791ab1dbe0984a05411d9e164d8c088cc9d1d85042678a84271e1a17bc7858f170212395c77386851ab6223c8d5841508aa3c3a084cf150bde102c414914f1ab63b9a070cee7030a3c5202bc22f07bd000e1af80031486015c0708af5046e0fdc8f691a306a60ea4574815d021229fc1e0808f15f608640a481810f66470c00e8af30aa21662084c0e115ea159c1af80e106e22bd2070c05706be000c1bd86790036038457484172346128425285c71bea276c0fe822f05c20ea41ca9167093e023c57582930711038602b835f0006290c00d83250342042457886d50426038453f8717022103861928a4303420384579822506f61ddc02b8aeb023a008c047837902921514419411d95e6162457d805f27962392084c01b06f60d7c02b8a43044a0574367810910160c940d08781066e2bac1708a7f090e0442070c35f0006290c112805700820dec00d80e115e2057c0fa835306d62ba4367810910161e0419b8aeb05c229fc26883c10223023c1968afa82131ddc2c4867910fa217c66d85950a0a276c24b82eb149d03866d3800280af0d7c02b92ab15e9015e001801b0b12390436a8d1d0425000e1c28af915ea000c28d8a4280070dec33c80e11bea0d7c00d800315d639ec57d871700ad03d653f808e80af121c1e0821305ba0fcc1a3837680070dec07089db070a2bd457c892106be006c1e981110dfe1d3c38487050e1a1c2c57d8af3004610ac047818d1a1e052c57880030c72163a001caf319b621ec3d48875108e220424f8229123e248c3b88e330c12181c49487d115de1e4c06892c31862059c07a884300ae000c049807702110446088811d07a60dec07089db070a2bd466d8875101e19e424f8af90ee237d4071867d0cfe197c3a88aef060e0e2c93f411d86fa0de41d9839a82230dec0708af90d86276c1c28af519b60d7c00d811100464c22088c37d10ee470c047837903822bec2158a4312ba2bca070c2e901c24d2c1af40e194860e1457c835f0466044407084b50241044657a837b15de044425f851b07520d4c08e80ad10ee470c43c87b512de1aec047839b80462bea1c2d2ab06bd0dee57b801b26390dc68f6930507990d7e24684bf113e12f444f869f000a10ec0fa427387b609ca1aac31d12010d46376907c869b0d341a9926503310d361a984bd0d610d261aa8a52867308641b29300857b13ac15e87fa821b04344f541ff80ce003425681fe85eb27ec4f5810d13ed00c60188ad2813f027c93342f3a25a1912173cc9d1ec50b1e89c8cda85730e7c1734119873e0462151c39f0c2508e61cf88a484370e7c3e441f7873e22ea0f5c39f22c9070e1cf8d2281e70e7c07941af873e07da0b5c39f0f1d059e1cf87ca829b0e7c3a940e3873e2212053c0a7135e3d52053c03f00763baa03dc0c91a5d008e2ba80e30caa008c05380e302d6108c011834f014e479c8e9807b028d038e03d8023014e0d3c8f3874718420f0c34c91d301c646a40a340e3804613ca03dc023014e01ec1a791e7029a038c3a38c2109160f0c34c82f523a629d410d40e3814e053403d80e302ce1cec9b09363001e08e413f828e82cf008c2f2825b03d5053601180a7029a059c0b5d21307864e840f54167804605342f2807b28124d8463b80130b6246a48ce834d06921b6c314816a829b008c03d874724660f0c0a6825b0b6e0124211919d069a13140b380a109e605ae5dc84e6829b31dc4ca834c8047029c03d834f23ce06b40a691d300461d1c245835f078605ac1518199035d05ae8f38023069e01ec24580a7029a474c2b0411784961312011c16b28e6029c1639321022e01ec071834f001a129c0a88023052105ae0a6807b069e070a08bc2c70cae193c0539321069e479c0a691d300f6038c006815328e605ac15c846108a60a2c96d86fd235204ec19c81c703a61cec08b416b869e15b416d40a78aea01ec071816b184219bc4ba82c705e64e241c2826b014e51cc14542f380f605ac7c3816b00f6006c8f3872514ea05c68259043071a413a0b5c57502e205ac1798be90e7d0bce0b8865502d50b1e38b85c082e315d403d80e3271609ac9198961078625020b5c16b058e0f0c2b981dd0aea0d3c006846d241e254c8b3416b858e0f0c2ba80e3128209bc41a80e3058e0f0c4a0826d069e003432b816b12a605c2163c07b0aea0d3c3a381c392c21be409d414d8caa120c34c407b80f63972076c8c51ddd03262f8814c80f70e6c0e186f507362ff40e381d3078615d461081c306be038c1a7800d23ce15b41ba846d08de483c03d85e70d320294021828500460bcc0a884eb23a6109c163844901922b2c35087fa80f70dd4025933722de16dc2758bfb00f60d441639474814b029419f828c814b48fc504820f014a03b20e1c4c11091038e174834f000a15cc5fe81e11842038c8f3837106f634742e340e397fa15cc0f0923323ce038c37c8b8681c7479c1a7857306be0f0c0f08443035a30846ee844510aa070c236927f01c60fba222d167038606ba221c1e112d5108e8d485b087370d3c002435f83ba17820a5c44509fd04364de851b044a05741af810d029621e45cf85410d7627f48f3808f029206043d888070ec6)) (q (ReplayFast.packedGroup 6 0xc10f876d092e164c43a8869140e132c43d88a9108e063c381852f123e248c57784351b8e463425e8ae915ee0f5461887ef0d22300c2fa86cb0d9218f4a0f40cd82ca1b3c27b83d50e062bd410f806715ee39043f78591073a149c57788790cb60334257885d080e124a06fcaf500ce2bdc52180df15ce0f5c33081c519762be20e2c2250a360adc1ce88750d8e1b244348af115d2157450340218182077c0ee81d1038a0cfc01041df8182077c0e281d1056a0774010c02102a101d603a8ba483bf077c23a828d018201040ee80210595077e0ee81df038a4f8a137c311063e42420cdd3c303360682124c02904da23fa123d40924e108ce1db808e84630da407a41ff86aa449a052c5af014906d605681b4803b0ef400e41ef8cd207fa05fc49f017d075618988ec807f1b641fa4031807e00c206fc23301bd0226023808883a715bc20641c98a32091a009c01303a906f61af8464832b139428641118b060d1c0884185860e0c64760418190f221dc3da91c3030207c40de4173899a104a0b0c6d50669054e23a818882131bac85d40978792008c1e340178baa074a002d473012e04dc8e9800300360084002857112a6005c8b382cd0aee13542da9211010241fc11880a2800b51cc00380050281025e00191d3021209ac04b41098036001c47f813312cd025e327865728e6008c8e980030036001c01087cd12ce09bc1b9837520fd01f635f83170391005668e8e9c800f010c80b80970086012c0018291000e184406d91d2800f010c001804b051a0a440a980970036011c015801500221b941b68109000e140413986f523a6180403e81ef0aca4c1c0b080e70491001e001828d04ba0a441a9808f01b20f3c0b98c9d000e12dc4de417380060a447c78dfd1f0606140028f90800f327425b8e2f21be27bc4f589fd02e6001c43585ed03290426001804300960a441b6828d04ba0d4c0a9808f012e00540a18109053e03641e784fc853f09cc37a82510d860aac0ae88c884eb01f48e94109814a04242dc40978006012c02182910a4a025c00282c0812f025c95580a2812f4aac001836906de14940258043001e095424b849d012d09561cb80f525ca043416a8a5104171af459841efa2ce07f446941ed862e07320c9c43f0ff505b61f88212824b0c6c1e740c7a08e2de4800406587fa0192062c5af0a61028e001807d06d20dbc1a980a3018a031c07acb89024a2e3a063c1b90b5e1aec4fd8b8b16a2298c11480c710f221d43da880901ea2e945be9331142503d6407815d07aa2e2c2d789fb045233d45b98fa701a22e140b588e5031e03d45ad40c797161dac2ca93d9174a3e9c5c240c58b5e0b6c84f84971262000a03ec5af000601f424b82db1262427a03ec5af014a031c489835303de064c03e80c505ae379c4368e510a2e20842a080a316f621f416293d919c22e0c13a808e818b16bc001829f0a6202941b68251018e244c1a98b67018a369c5b040c58eee057436785170f124b2c73f407d832616bc001829f0a6202941b68251018e244c1a983a904aa2d9c3bb80a3058a03646f4844b00fa2d8428b866303da031203ec003003601f462c844d04ae10445af8b6301a2197c40a407d86da07bc105816d059a0544140807c84ab16bc1dc8254832716bc4f78193076e0ee404782c380460b120c9c5af13de0294489835303de379c72885170a8227cc05182c50326150c04789f504eb067c26c827507d10a7e2d786bb04ab028c162425185c227aa0d9c49719f20b6a052cda114c1028e00d829f05920b34051820b03fa081484f82c30b5e000c00282cf06da0c244cb85330ade483c540917d270613845d288ff11fa0294025825104aa06ca184c023065a000a167c01b053e0b2401185af00060cb416185af00360a7c1648005213e07bc2998a81042a0dd214fc5af000a0b0c001801b05020a14135826f00460dd437a88490daa0f1c167829f0bce0c22167d27f059e10ba16ec78d09e90b0e0f78003041a0b0c13782810bce268a161c01b041a0b7416482cd12b20b0a196c35d013e0a32191c9fb137a27e44fb838313d50bfe2b7848a85d7021c21842e38eea1dc45b342e1968a0b5c5a742618292057436482e326ae0aaa0dac1430a8206d4212424f90ae226211bc00320b1076e11d84f712a103b611b80ed046e3bbc8389061007a10c402290730dd623041888829206e453c0ed82110f0a3f0211bc2370861019601685d100c908de21b8da320e6412483085d503b63bbc04384751d1200e42078829229e23d47e0820f850637720edc3192091074e611936d1181071e46a8a568343076c0e381db05160684714824f1459071e0d08e29050612020d0d0cf03424344825818521610686036843100da42c42308e95094618320b3c6a304850136026859a8243071c0e9820e823b00fc247403b807a00ec191411184260e5417f41098cd64c72070cee701c2395c7858109023a37bc07d860d1e2904267858f170bb6038472b8039081e20a4415914f23563c543428dbe81c33c2c0908f17021203846f741098222042478841218222118478841119e16044478a868d1dcd04460b38def02223c5c7738003193a3b0c14181211e29059e08880e11e2d04460b38e57281204420b3cf15034204740b38f16834337bc07e860c82cf059c6f781851dcd) (q (ReplayFast.packedGroup 6 0x39434e85bd010a009421489a90156141c27840ab83f607e42d7800d08ae118c22e82130a1e0a840798399015503962d7800d08ba006c21488d701ca194c0db871881eb117422b856f004a28443f3875d0036042c10040eb8082467c03f81fd08521bec7c389a4804b08342b8856f09d2117422b85af05d22a5c03f8025085203ac10485bd280103ae2ce918d28e6133c9ff925d28e604dc040818481cb1eec076402585d201fc02185af001a10741f980eb22d2106ca398209099e4ffc01285b501ca328415340e581ca328408b40e58eba03d48cf4025826e309407289cd004a0f3207ac06b03f607f40ca940281e711ec0b04015802a083427640cd8d0a03ba044c1211035003e108800f1169021e0438b910d760332043c0cd14c20d940798b67010e2e0c2b780cd14c203d45c4808916f61dcc28b815f0236125c493868f1535046e3b98517044a072443c8c510046023a079c0f517120334530822501122dec077836719aa211440e84970391021e07a8b89019a1dcc0448b7b14c2145c0af841f23ce023c0a483650672198c3d8849701e6216c6908411010e10b2066cb8f14c203d45c4811b02d20d5c5a786d7019905a6530808916f6145c0d0411b823602245bd8a6101ea2e2428b80ef16ce05a424b836112b505a60b6816903be2d9a0b6c16901ea2e245b3808916f6298428b80ef245e05b45c1854303a105b60b4843115ee157c03488fc82d303d45c4841f011e05a42a48545172208545c1416996ce02245bd8a610a2e03bc0e2922e81eb12ec97c8b910ace16742cb808f08ee2d9c2a98b830ede03bc530821907d6208440b87c3031e151c50381bf0996050c27740f392520b6a044c08914c1015e2b88056811303cc07a849701120b6c20d8ca715ee05860b4891681eb03d457b414b978a4eca07ac0f31712369c5c780ef108a2d9c11880f31712369c5c781e71b4e0aaa044c34f011103ce2b38089811e02245c880f316ce11dc07a8b4f06b605b45c48161029505b62a481cc82c303bc6728821102e1f0c2a38a071212101207ac0891722023c07780f316ce3394410881702de05845c7825701e905860448b91011e03bc0798b6719ca208443e82b706ce2e2426f918d05a22e0a079c0f302c2046c5c74161811212220a5c4df170503ce1fb80f281eb46341ee8b8281e72e24047808917220b7c0a58b8e819b0d4c37d4089a5f2023c0a4808901ea03cc0b08b89019a05b433340cd866a2e0c066816da7aa2bda066c5450966033441941619712052437086d5169e2e3c333815d04c214f40e78b5881e74be4044808f01e60ea41d88b590e2e22e207ac35706ca2bdc5a7857b171d03ce5c4814901e6125c07a8b8300a612cc0a5c6d50df2046e1b78af681e703cc08d40f582c213648c680f4823703bc07640f393f22e2420f81b305b62cf449480cf17062c4c2a2818f04362d3a044d2f91712023c0a48b6706c208cc0e685410a8a2e0c38a84d302c213641e38b8f0a7651740c481ab03f20814044843f0602125c08d82da81df1cb453080ef16ce0d840f640ef81e603bc932808e81e703bc04780231722000c1a981ed16ce200c6fb40ef81de16bc4fc40ef94c2162407786670a2e369c5bd40ef81de15242a28b91170603cc5b3822d03d903ce0778545170615245c887150006006c20f80f306de05b417f40f381de15145c1841f0a922e4400d842b0e2a343c0a58b7b02be05240dd8541171e0d94079876316b106ee0778545170615245c8801b07520a7c2ac8b6681df000c0f883a9053e2d9c077827307e503be0f8829f16ce03bc10f81ad00062e3c36f8879056a0da40dd8b4e856b0ea41f942ab86ca2e3a14fc3e303d907c60778003053e05740af8b4f16f607c423c8cbb23a507c614f81f101de06b45c786df10ee470c9bf429f81de06b414f8b8f0dbe21e43da8338853f000c37e827386a60dbc0e68b66845b006c20f871506c62e3c0b6858e83db16240e683e103da023c2a28b83045a028c2a48b91083e08540d085890ccd08b61f082278b5e474a0f6c0231722150c5c18589083e08b48e980a314c2079c5c781a123ee145c6408b7a83cf162455281a0839b07340f38b7b0a2e29820f3c1e70b12235424b85af26ba0b6a0f3c003205a079a0e6cedb039a38e20f3c58907c2474c0d98e510466077e1dc81d180462e420e6cedb004608ca0e2c23316cd061616d8173839a07b47994165844e0c5c0c2410b8bca0e8a074c22f033e0dfc01081e681bf155c29a40db91a24dcc15d40b18aae02c2066c3a9269502c62b78af3011e2bd410f854115f6059405892c110d221d472085908163023c57d80cd15ea10cc0588497093e0f1457b80e901b6010425c40b18866033457a876d043e000c2a0859310f61ea4058810b2722033c57793e515cd02c62a08af5043e1db42c9887510d2281c43d88a9108e10cc066816515e2247c00180ad016202bc06f84bd09522bdc5778c310d2210d431e817281bf150457a821f0eda164c43b88b108d218e41de937c819b05945788af5043e000c2a089db1486033428b8ae90b2222044118ce515da12fc06f416595ea15040b281c505d6276a0e2c1c5019e03445738cf515dd071657a81c519c2478c1e2834315ed07160c78af5043e21d44408869140e132c8c68ae90386290a0b2c5410952) (ReplayFast.packedGroup 6 0x45648b0805b203201d4188908680b7048c66882ad036500fe2d784750052038412d85b70b6a5024123804920a2410c01e803f07ee432c02d80cb014247844139161018e11c40b8872513be0f3422f80c1009a03b202dc0e103c60efc1888995205d00fe014904307f216bc23a940920a2413c0708329009200fc70a88c30622209c4168829205e228c8a780752002187c02d81e313be413486682590c0e1adc121405ba81200a482880490b5e11d404b837d007e410c0708e15062240bc03a90010c3e0ca44618829229e20b4451882722c245648fa828f04ba00f41fc904f079e032c05087250116031c15290cd05361a04373860702ce1fe201fc5af08ea00a40709043007a5024828904f23ea0a0c7dd807301da117c4ef838d034100a612d85b723ea16bc0248e4308ea00a4141803f0046032c305835d0236016c4ff82fb176e11fa02dc05b0b5e00fc12d85b708ea057c0b6405b8b5e012401f80230196026c1ae825b0b6e502423a824707b2057c18c83071e0a0334783403fa3ea00a4141825b0b6a091c02485af007e1bf402d90cb02c6152c35d839680b700a401f86fd003647d41418247009216bc49691d314ea01d497488fe807f096c2d784750632016a014c25b0b6e16cc8fa94090b5e012423a8247015e03fc01483cf01960d741e684f508be03b40608557007d030665d81a4807f0fdc0c2803f0d060c647758ded075e319c47388f914622fc45f68bf70bd617b4080839c807f0c6477c4029818209142d7804923ea0a3c72181d7067e00a493282450b5e01248fa80af051e390c04b894b04d623ac1778027007e0e9a07fc28f01fe49948e980a504d60d5c170848481ff006c07780ad079e032c27d808f07ee3224972854b04fe152465d839706ca06aa057c25b0b6e16cc8fa94090b5e012401180cb015e008c27d828f08be30849198c8904fe049405bc15f098502be2d780230142502429c4093a16e04348214065847e0192039c6831b9d00160cb8005214e01cc71b8005214e083487a80af012501ce6d1807281273a8405b90de800b001418c8188800b001407f809321ea38dc2d784751d4202be82c80fb0656437a049c0ff000a38dc2d784751d42416405790df08a64394049884f0f4a20c40f540ff846e001492c40b782a602ba002c005032e0c1ca3e9090800b437c2d7800508ea079a002c353010a437c2d78ea1016e3e3c2f19059241a351c3ed882f0816001487a40b7808241642fc808506a61bf448c80c4815f437c0f380b721ea02bca048ea0815f02bc872905921ce437c05b90f5003e16bc056803901fe024c23380b50ade1e744879161203a2de4238894905b502be82c80b721ea02bc2d7845b08ae3a84878801f036a06ec0c440b7a0b2019c31c83a101dd02be0578da3086102be86f8189231e20c42ef90e700e638dc05787a50632429c05b811f029235c2039c18900e602be1908f8e80e7040c0398189062a3e3a039c18900e643ac86f81890622424409f86b306a600f4877891902f6076a039c0af00e638dc18c8103a142429a057c5df21bd01ce86f8319214e01cc05b80af01f6416205bd0df0346439c1889091001e3f842289058815f463c41887a5029202da039c12b21be0c64853918f104e20c43cd87af005e0ffc0a7826f001e3f8411f80510efa01cc05781a321ce040c82c41eb8bbe46ea0cbcf8f193a437a0a9c46121ea176c25f8197235a054a0f3cc9d1f1d068e25f8ea108ea06242ef918f105646ac0cbc45f08aa118487890e5288e43d20a9cc45231e054c7c7411196e6146c52c4085897a019a03ac2a9227901a600681a3258e13ea033c01f0d3d003e140800e80c304f4100807d0266044201fc98d0791007e00f84bd0a25007e25e8dbb0c9a194c033800d041a21440f381eb05220a2c04280610c06173401f8271003e07bc14a403f8c9a194c033800d0c0617349ff866b00d2180c26e8c89007e065a034c025041a019c37e894903da0d340d0866b097a019c0068075174a007c03483430ae221bc30c41ed801a083453a81a1194201d20f5c1e7097a019c47041e7841a0ba4326865300ce0034428820d0516180c2e680250dfa079c0cc81a083cf25244928ba483bf00f4724415b877a014a0acc15902b61e2a0e8c45f2561073e5338149157d06968fb81a4839b05e45e788630a3d07265c6851b17250716869904d0d0a43520dfc77905c62da20ddc3f3000906e62fb872b0e4e07aa0dbc20d0df9069e0d39103041a42b40db83191e4906de10690ad28e60c5c7ca41b3810e474c2a583f70a864b920d5ca51186a26f20d3c63901da440434f80cc832b0dbc1b481b8831f240c95b91e2830b0c6477b416f819e0b544c3416d86320c1c77241699d0a3ab43428eae8157000c1b780aa8033021c97283970032127c16a8a5103e62cc20b0c0211199057e011868b0c163a4208dc715034d013650f8511009a05241b280e081430284432403b80763b1a08bcdf3061a3882086c68901dd042e114867681eb0dbc3a440f3821a27ea075c2790e2e036205dc3bd075902ae00180a301de023c1b492e50646127c12a4025841a467c05582e9017608bc2c380250b0102ae17480bb015613d2072c365034102ee218845d09ea350c05d40ab8082467c0fe919f0ade11742ce845701d601fc0fd83f301ea)))) (q (q (ReplayFast.packedGroup 6 0x6240758740807b050400381d4801302140118009007a000c00d8075241a44940ea82271bd204cc003844b037501d6004803d004600e48f6856b1bd100e60428003010e028c00a81b510060da4079849f0345002604280230012054c0c491ed01464832004c13d001e176418e81ff1cc215c400781ad1eaa4b6c236840b0072225c62b8a9511361e444138f430012168c1928f37227e263c1568268807b15c4201403b810a00ea017d2f90ade13ac0a88e5d026a1dfc017403b81560052017c01f0ade11bc610802f007a0af40118079007601d203cc1350046109c8fc832680eb04c438e807c807b15bc106849b041a15bc299802319420fba017c0690b1d00b60288836804f09ec7e140178086093401087cd0e1d003e83482e7001e009c70f820f20f23f240138e1f001e05b474690690072368c00b9050804f009c00781d706a241448b78fc9001e075c0b68e8d20fa41a44d880d52605009e00781d702da3a34016804b20fa34b483489b11996209c416882922b2228c8a7802720a21d346ce93f50b3e3f242d185a50bda17ac837806b007a40fc125802f01164034360876b00ea03f43f882390e0a0a6a03ac439016500f6013830720a100be00781d7004e414402580750626416a013c1d720fa41a46658829229e003c3c2916f1f91003e83e8079136200f483483f901363be470f802f249e209c89f83211ec6036c81f800f1f9208fc0288e492896514c06a93e1064a0ab40678e8d02ea03c401381f70efa025480640db86223be203cc03d1c3e01e47b180db047901e604d80f9050201e48fa8e8c80f300f470f89b120d23be4a18807900120a7207cc9b1007a41a470f93031f9103c6095812920ea226c81f409ba0f200f470f8ef920a200bc04d8fc919921e6c41880f0813703e483790511df241a401e8e1f0c0601ac0bb802f20fa1bc404d823a81f341f477c803d1c3e414401789b102f900f683c90691df200f402080f920a20c547b182831f92005e00b907c81f3428417340f1a31e41a206dc7db105e148a06ac5f101e203e407e802d00a208fc69689b120d20fe46ce88c31b9e25c43b88827227e512c132815d25e6229c4568809035e2f34096945481733d8c3988f52812711540e8406780423284081400180de024c821806900ce42d403490b70d0a3ddc61c90b5084e42ac0d085ef285a035444588951122223c070915f0fba228c8d5887f0002106427c90af09d242cc397864104bd024e03780b926c6019e0d38067012502e625e90b500d242dc066904281230c84070406f9c4e01bc0348e2c80df02446f08e1500de0d042d188e71c5502461f682471c56033470a406f8d0a38aa030c661019e0f5c114927b00c2072c65b80e710ea22040378071238e47ac468861f0122036c0c880b902fd036e0e1816b289605643f240b9819e06340c580da80ef187c048802d00ee186c3c9879722b21f4405c82ed0531057e33c81be82a301a45f3413b8d960ae209bc2190301048e1e784bb074103de042822681cf127c1638330815315bc3b140699292007a030c49f10c2336a012c94d0dde1ab200fc0610c9e08342b78657004a01a40db81e3003e13ac054828b0bfa18041c9813a8153140c03e402580d201840f1801f041a006c2b78025044e132449c84ea80d301840db801f02761cf435a406180d2018401281b703c6007c10680c5044e06cc9c4927f034a048c35e80a480d3007c03080ef036e078c1068c25121e05ec03f813b00d2059401280e702e60f3c054815e80d3007c09b8391119e523c4ab82f880c301a403040a98ae24e940a84069836e007c23080ed0326011c07b84630b02116c00f8461026e10a420d80a90ff61d5c034419388c613d2030c1e300c203b401281b7003e04dc07b84290836064c2b883cf0275064e0c9846680c3007c10680e708ba221c27a947300c20a2a0f1c20d05d104763f0811d20ee22247e1411d89b6183c2f88e0902f23b4201dc0070d5100c608e80310075076e63180cd0955075e1739068838b16bc17a40698b5e01a2079c5af01e501362d7804c803316bc00c40ab8b5e02aa00ac5af04e90036006801481ef16bc07b41bb801a09220dac5af25c906ce2d78912835716bc1cb41a58b5e09420d1c5af04a9065e0068928831316bc16241878b5e24b204fc5af013d06162d787bc82f716bc1594171801a224a0b6c5af08e9004e006801282cf16bc18241638b5e14aa0a8c00d02a102a600680a882bf16bc0c3413b8b5e04ea0a9c5af0a95053e2d7860a825f16bc09740c3801a030a0a5c5af10c904fe2d7835c824716bc16d411f8b5e383a08dc5af1c2104362d7939e820716bc1c74101801a0fa207fc5af13b503a62d789fc819716bc4fb40c78b5e26f2060c5af13f502de2d789e8815f16bc4f9400d8b5e0032050c55b01d1026e27b8a5a812f0fe463f40738b46153a02dcf3910f61ea40a540498b5e11d401490a105b900fe7e4872f1f8900a612d85b70b6a16cca0485af08ea091c01480e1007e03bc863845f08aa07140398097216e430401e8409104e45648b080492032048c02d82ad055e008c9198ea31fae13ec05b827e8093091c02485af21960b0c1ae4097819a42d417890be80e71c942d79409005200fc12380ef218e117c0248455038a11d4070872f216e430401e8409104e) (ReplayFast.packedGroup 6 0x1bc42d54039807200ea02dc7c503c20efc1a54059a1323a3c1da8fcc80af09340f2401b80360162029c63b040500862a18c86803b022c57a801d011e01dc117808701fe127c04a80210a86000c3b5801d1486022c08f801f00a6017c0cf80df1a322bbc12980d100ae2be473c851b00b6039c038809280af000c0458da71385008607f8003003a022c00f8087093e023c010857109ea03140ee849b15dd008604a8a4300ee0074047802115d61c141e9808723c621d4423887910ba21f43b580570a6e026c57c8af11a421b1c20880e30232197c027849515dd015e04a8a4300ee00740478021010e478c43a880f15d22bac00e808f012a01dc05088e515e50086117808723c621d4423819d0042015c0f48143025e07d41a9949b15e2026c574815d0a7a369c57c409b810e323c589841118622bba04ac05315f500760298afb01fe06b4045801f00a6290c0438af50162081c0e0808723c621dc8e1849f00062bac00e8af3018a1e1c577408ba55601de4a48a4300a601dc0018af515da0d845768223010e2b34410887d01fe08ac8f185170a82041c2754077810e01dc57a849f01fd01de7318087037a2bd404a8e4080a7014c97c8af480a7008c02080870eee4be45218151075203fc058808f093e05240298af3001a02fc57c874b15e1014606787790a42302437885d10c0e346c1698d8100a201da03eccdb10fa042203cc47d0665013e02792ab00f101d60d0817900dd013e03a8b3514a2013c573836f167603d437d86d71672145c0d08357166101e603a8b34809f2cec05e8bb3009e02ea03ac07500fa05440348b41077201e203ec3a900ea01a403cc589010e0f8407b80b701de02b407684a9166d01d64a48b3a809f013c26b80bd167d013e027810d016e2cfc3b980bd14ce146c79c86bd10f221d45ca87b5108e008c55f81cf0672198c0ab8b9d0dc2022c9228b9b0b86323a027c04f00462b0c1f0816314e601e43bd810d016e4be400f8149076e014c0568baf032e2e9a027c023016e0434027807d07c2026c97c801f1472135c1db810b11aa035c1f385410a8a02b43aa875d0dba1b645368a691a1e030c220922d2589013e3bd851b1e720d9c11588810046208c0278074821b02dc24f808681af4be46f38e5107ce0cd406b85451586146c51c40d7975e146c53640bf803e48cc19a40bb81762d0205ec58915ce294428d836503420da4077820a81771aec59f40ada53a33ec38d88210a8202b4426851508d902a607b800e813f4be42b392bb079d0256011858915da000c07f82e9093e0d4c46a810100bd024e114865f1ac202f41d582f6810b161466d404d8306295a024c41b095210b2014c6bb0d721c1a010c0a90052000c010804112c647d4218845f012604e42ff402981760efc0a78049005247dc312804d074e32ec368404d813e04fc19340298176046c02480bb077e4aac014816509e2251c131889b0a7e2c4c026404981760dbc1b483bf0092046c1068095010a051a04ac049029e0e442c1801b001e10f422f84590ac603b420080a70b5a025435d8a94817702ec010c02100ad02ee1f9814f119a02ec22591ed029600ec06b40bba3da0da40d4814f119a0dbc1a980a9015a023c05f81c5027202ec0e48087029202ec09b91e3171902fe1f080ad14a2043406380cf010e0b543308589093e08a405f8c35003e1e9c3d48541042e471c43d8a6505764f64670829314ba2914047410d94be4aac52b4101833e156c99581fb1a320402085c3630455037e25480de82130b5433087f711a2097406cc28b00320a3a062c0d10eee063c94c810a80df011403740979b4e12c202cc2cd01ed01160368001193a01b400080450032025c2138f791efe17bc02c88e6812f00647bd806d0002011400c8f510d1204347bf40598d0a3d42022c06d000200640348c9d1f0100960b883a6803301a485086fd012e066c90b8283065e021c34480cd0ce2109c00c80f7014a066415681a102120a1c7ea4019a1420cbc14186fd008a0fdc00c819b010e0cbc3448671019a1bf402c802508be05b427a4019803626dc5d288ff176e006202cc08708420bf48878ff717ae0164413913f04ca099c15683250031025e90b80690246428437e802f17260fdc5c580950182298c1108283065201140368097001e006c06c83f311fe0ea42c08bc70aae2e1204bc6b9018a0304531822112d2021c31d87270e5e05bc8f18b3f10ea427c4ab8b7306b22d44068865f12ee00041ea838701c617d404b4123a1421bf40558123012a03b4043815f16d202ac060806d09522dcc0cc8ae2824701a42b38123056215940924123810e0eec09141038206069a086c9990b46239a081cac720ce00f6346803c81fb0c8479340f9849e502a079c40b081e00cc6ef40f1850209f203bc819101e20843d5887319fe01dc6ae40ef810e02dc24f8b3a810b02140ed404d810a013200cc085003100560428014819b021406640eb810a03ba043c085010d036e04281b281b302140d540a5810a029206ac0850311031604284b2816702140c340ab810a0312051c08511b1026e04291a4812b0214086408b810a2e8203ec08514e101e60428bb480eb0214560403d8d06003a004c009011e0ef401e813d010a023c1de8087005e036407491ed171a127c0ca8944807b021401e803b23da)) (q (ReplayFast.packedGroup 6 0x1ca41514009810e127c11480390ed601645d281110a363e9c32f80d10011000600f8039001e2b2c5d28127010e2b2c31e876b0a36011c0a180011f4e15c45c2815b011d001e002808700060dbc00f8039001e004424f80ed04521dac39280cf0cc2004c00c8079095210bc003851b16e610443978c868027021c002866107ae000c1b7801f0072003c1b480110c7618f41a9876b0e4a2b2c03c851b002e25a44b68b5129260574413813b00261b343e84011800a000c1b780108027021c1ea876b0cc2027409d8c9480070014043801f0dfa004c011835900de005407d800300ce013a001c3590006049a00ac087034201bc008849f04521dac00f800f01da18f482184a911860444414865f01a2453c35d872f209e510c6434013810e001437e8011093e08a4392807d02122e9443e807919c24f6428d808f02022e12008c6bb1715002e28d80e4801300845c24007810e336c43a884710f221740428241093e01841fd896d186234844a7804912a9001600e8007000a005400482851fbd002600a8a8500350016003802b01b2004402681a10dfa02ac02e86bb0009001e004800b00320a04003801300ce00bc106800f0bb210bc208843106a600b4013802920ce387483b8c2b0d76146c25d8b8c8053083400785d90dd600a2016c08701822da40a2937080530834007808720c63f0c27180c901e5004e005800905020064106800f005a00240058019050200a437580128053083400785d1010e418c7e18ef300f6138a003c00b003210c424b842f00120a04106800f010e1b941b683d1006a019c0179337009628742ec85b3000e419c70e8fc707f200cc11f805300ae17cc0dc40078dca00dc68e8e73001e176404380071f7e05a470c903300821e1418586a705ca222c3578065227e334c82f81b128a5001e372800f01e620a4415914f2356482c2d185f10c8e00fc00384e900622d340144037810e418c7e181d909c500d6005800905020064106800f006a00b68338e1d1dee3f1c83b85db005900d637280138026002c00c80090502010c2188497041a003c1a98045071a1cbc02d40138012002c14090631f86077c779400b90222b2c004820d001e005c01d801707f2002402f8375064a083400788110ba2021c01e8acb0c92011c009873705e600dc0bc800b00aa031c52b88ef043a0142009c087041a00f40768285084e004c01a86f280bf0024372820d001e20442e88acb002e011c01dc02f071a00042d3803a808f005c4088649014e2304414914f241617a42f880470025011600c82810239002602f806f008a410c37e904f034201a41978b6914c60e041dc823513be0024820405f8dfa0662026c04d06c20d2202ec0ab014a146c06d405b8976071c52f4053a926015c029882680b3418c70d90771f861aec0ec4057952a16a4459404fa2163a62023c0171596142c3f4873714b613dc0e640439c323efc83382bf1dd5001e37583d7071a46ec30787270e5620c441585a30bda17ac2f8814d0f4a46ac3218e091ce21fd401980068083386408a8fbe80030004929403b800202e201bc611009d00c63c1804e80570ab407b402991fe013a012d09f009d008e4ab804e802f00047aa401380023cda008c26b009d000e03a80e0800300040018012800f001c02e4005a5f20352000c24d00020a440088c9d000a0c3c84c4011800a0934008946f0105004600b820d00020044011877f026a1e34275402387c2175c0028001049a339c009887f085e1f5c1f287ff055a1ff416c8685021e03ec13b401780260934000828d085e180c03580f70072025c91f4013800a017a008c20d00220934000803110fe1f548a787db105e001466586970c5a1a140398d5a802332740028001022d00260f0852c800f033c06980b4800b007400b820d00220014000824d0d260a3413680132512019c22580090496001c06e4011803a005c000824d051a0cec2174005800a008c44d8029004a00140119289072202040998155002200ac023800700d2003c93f82ad049a2c0c89587d322b217141d28c9d089e401442c8296805307842754025800a008c0148025003900a604085bf251209fc1a2806301110096000824d0519008e00e80050002093401d802304d60a2419e80990241008e00080050076077467381e1004606b4034824d004a0da4581912b0fb2228c05480f7291e17fc64e8029200a00dc742403b804a0da401783ce804b09340008290802f00041268326800b093400287ad0072158c04f4005862e0242000c005000209342a64005807604cc01d816100d200041268009193a438482980cd0009004e64e805680033274034801700b6000412685e7008201fc2858043022601640ee81850efe074c2c0845908be158c00981030146347401283ca80b3016418786eb21310166187805880bf09343874001993a005c036806f0606016c02f80692136425400081852022187c84c86f10d0a03e2000c01700da01bc181805f00d2000202fcc9d2065016e00b806900b6327431680cd1019016e00b824d0209005e00b803b0086017c28587cd00b6078405987eb09d5017e036831700dd00ee64e801700d200ec075401780da093402f8c9d15960c5c037850b002e3efc408808d1d09017e12687ac807703f434283211e51000603680010606426c84a8e8f2132) (q (ReplayFast.packedGroup 2 0x3a43a480af130627840b34001803a0004001802f14c9000e0438005000e127c0008003005e0652001c00700060004005802f1725001e000802f1719000e23e800480030014043801f0ed6000c01c836f06d2003c0088229093e001c000801901e2009421784110012298c5298a590cbe03446188c871096) (ReplayFast.packedGroup 1 0x4a4800101fe001400080c70196000c06081c506d2002a001c01d001a0014401808f0002031c0a4836f0196)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33801 : (runProg 6 (evenMask 217) (s33801,get4 s33801 0) p33801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [20, 33] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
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
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h20 h22 h26 h58 h76 h86 h88 h90 h100 h102 h106 h108 h116 h122 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33801 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3550,(R Z7399 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z746 79),Z4807,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5960,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),Z6757,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z179,Z3764,Z7571,Z179⟩,⟨Z998,(R Z5011 u76 76),Z998,Z998⟩,⟨Z2004,Z6156,Z2004,Z2004⟩,⟨Z2870,(R Z6946 u88 88),Z2870,Z2870⟩⟩,⟨⟨Z371,(R Z4102 u76 76),(R (R Z7751 u98 98) u116 116),Z371⟩,⟨(R u26 Z1289 26),(R Z5218 u20 20),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2211,(R Z6338 u116 116),Z2211,Z2211⟩,⟨(R u63 Z3125 63),Z7100,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z588,Z4458,Z588,Z588⟩,⟨Z1464,(R (R Z5408 u22 22) u86 86),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6542 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3319,Z7236,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,(R Z7446 u98 98),(R u65 Z29 65)⟩,⟨(R u15 Z763 15),Z4882,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1799 100),(R Z6012 u108 108),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2717 49),(R Z6808 u98 98),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3817,(R (R Z7624 u108 108) u116 116),(R u65 Z227 65)⟩,⟨Z1065,(R Z5068 u20 20),Z1065,Z1065⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6194 u98 98),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2912,(R Z6989 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R Z404 u88 88),(R (R (R Z4190 u20 20) u22 22) u86 86),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u58 (R u26 Z1308 26) 58),(R Z5301 u20 20),(R u58 (R u26 Z1308 26) 58),(R u58 (R u26 Z1308 26) 58)⟩,⟨Z2295,(R Z6380 u88 88),Z2295,Z2295⟩,⟨(R u127 Z3166 127),(R Z7125 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4642,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1495,Z5461,Z1495,Z1495⟩,⟨(R u49 Z2510 49),Z6580,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3375,Z7263,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,(R Z7501 u88 88),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4920 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1900 102),Z6058,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2775 u22 22),(R Z6846 u98 98),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u102 Z282 102),Z3866,Z7665,(R u102 Z282 102)⟩,⟨Z1168,Z5099,Z1168,Z1168⟩,⟨(R u102 Z2070 102),Z6228,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u58 (R Z2986 u42 42) 58),Z7040,(R u58 (R Z2986 u42 42) 58),(R u58 (R Z2986 u42 42) 58)⟩⟩,⟨⟨Z455,(R (R Z4266 u22 22) u86 86),Z455,Z455⟩,⟨Z1375,(R (R Z5326 u22 22) u86 86),Z1375,Z1375⟩,⟨Z2348,(R Z6432 u108 108),Z2348,Z2348⟩,⟨(R (R Z3225 u122 122) u128 128),Z7186,(R (R Z3225 u122 122) u128 128),(R (R Z3225 u122 122) u128 128)⟩⟩,⟨⟨Z695,(R Z4738 u76 76),Z695,Z695⟩,⟨Z1530,Z5661,Z1530,Z1530⟩,⟨(R u113 Z2532 113),(R Z6664 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3455,(R Z7313 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3724,(R (R Z7524 u88 88) u98 98),(R u65 Z118 65)⟩,⟨Z936,(R (R (R Z4949 u22 22) u76 76) u86 86),Z936,Z936⟩,⟨(R u102 Z1966 102),Z6106,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u63 Z2815 63),(R Z6903 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z3987 u22 22) u86 86),(R Z7695 u98 98),(R u79 Z335 79)⟩,⟨Z1235,Z5188,Z1235,Z1235⟩,⟨(R u106 Z2116 106),(R Z6284 u116 116),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3063 127),Z7071,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4299 u22 22) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1406 26),(R (R Z5367 u22 22) u86 86),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2384,(R Z6484 u116 116),Z2384,Z2384⟩,⟨(R u127 Z3259 127),(R (R Z7212 u88 88) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z716,(R Z4776 u20 20),Z716,Z716⟩,⟨Z1606,Z5853,Z1606,Z1606⟩,⟨(R u58 (R u49 Z2550 49) 58),Z6719,(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3500,(R Z7350 u116 116),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R Z7404 u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z750 79),Z4812,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5968,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2658,(R Z6765 u88 88),Z2658,Z2658⟩⟩,⟨⟨(R Z188 u76 76),Z3773,(R Z7578 u98 98),(R Z188 u76 76)⟩,⟨(R Z1017 u88 88),(R Z5044 u76 76),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2013,Z6164,Z2013,Z2013⟩,⟨Z2875,(R Z6952 u88 88),Z2875,Z2875⟩⟩,⟨⟨Z375,(R Z4116 u76 76),(R (R Z7763 u98 98) u116 116),Z375⟩,⟨(R u26 Z1294 26),(R Z5241 u20 20),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2230,(R Z6353 u88 88),Z2230,Z2230⟩,⟨(R u63 Z3137 63),Z7107,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z618,Z4498,Z618,Z618⟩,⟨Z1468,(R (R Z5412 u22 22) u86 86),Z1468,Z1468⟩,⟨Z2454,(R (R Z6551 u98 98) u108 108),Z2454,Z2454⟩,⟨Z3324,Z7241,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R Z7471 u116 116),(R u65 Z34 65)⟩,⟨(R u15 Z767 15),Z4896,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u108 108) u116 116),Z6032,(R (R (R u100 (R Z1865 u98 98) 100) u108 108) u116 116),(R (R (R u100 (R Z1865 u98 98) 100) u108 108) u116 116)⟩,⟨(R u113 Z2732 113),(R Z6824 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3829,Z7641,(R u65 Z239 65)⟩,⟨(R Z1074 u86 86),(R (R Z5073 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6202,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u49 Z2930 49),(R (R Z6996 u98 98) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4202 u20 20),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1349,(R Z5307 u20 20),Z1349,Z1349⟩,⟨Z2313,(R (R Z6391 u88 88) u116 116),Z2313,Z2313⟩,⟨Z3185,(R Z7135 u98 98),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z660 79),Z4685,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1500,Z5495,Z1500,Z1500⟩,⟨(R u49 Z2518 49),Z6608,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3395,(R Z7273 u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3683,(R Z7505 u88 88),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4931 u20 20) u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1907 102),Z6068,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6867,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z291 102),Z3874,(R Z7673 u108 108),(R u102 Z291 102)⟩,⟨(R Z1177 u88 88),Z5135,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u100 Z2075 100),Z6242,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u63 Z3025 63),Z7046,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4271 u22 22) u86 86),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1388,(R (R Z5346 u22 22) u86 86),Z1388,Z1388⟩,⟨Z2364,Z6444,Z2364,Z2364⟩,⟨(R u63 Z3232 63),Z7195,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z704,(R Z4747 u76 76),Z704,Z704⟩,⟨(R (R Z1548 u86 86) u90 90),Z5740,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2537 113),(R (R Z6678 u108 108) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3462,(R Z7318 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R (R Z7529 u88 88) u98 98),(R u65 Z129 65)⟩,⟨Z943,(R Z4958 u76 76),Z943,Z943⟩,⟨(R u102 (R Z1973 u98 98) 102),(R Z6114 u88 88),(R u102 (R Z1973 u98 98) 102),(R u102 (R Z1973 u98 98) 102)⟩,⟨(R u127 Z2840 127),(R Z6912 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4034,Z7716,(R u79 Z344 79)⟩,⟨Z1247,(R (R (R Z5195 u20 20) u22 22) u86 86),Z1247,Z1247⟩,⟨(R u106 Z2169 106),Z6298,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u58 Z3082 58),(R Z7084 u88 88),(R u58 Z3082 58),(R u58 Z3082 58)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4305 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1425,(R (R Z5371 u22 22) u86 86),Z1425,Z1425⟩,⟨(R u102 Z2388 102),Z6500,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3265 63),(R Z7217 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z721,(R (R Z4784 u22 22) u86 86),Z721,Z721⟩,⟨Z1629,Z5860,Z1629,Z1629⟩,⟨Z2594,Z6729,Z2594,Z2594⟩,⟨Z3517,(R (R Z7357 u98 98) u108 108),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R Z7413 u98 98),(R u65 Z20 65)⟩,⟨(R u79 Z754 79),Z4847,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1765,Z5980,Z1765,Z1765⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6790 u116 116),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z200 1),Z3797,(R Z7585 u116 116),(R u1 Z200 1)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z5050 u76 76),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2027,(R Z6178 u88 88),Z2027,Z2027⟩,⟨Z2883,(R Z6968 u116 116),Z2883,Z2883⟩⟩,⟨⟨Z383,(R (R Z4127 u22 22) u86 86),(R (R Z7809 u108 108) u116 116),Z383⟩,⟨(R u58 (R u26 Z1298 26) 58),(R Z5262 u20 20),(R u58 (R u26 Z1298 26) 58),(R u58 (R u26 Z1298 26) 58)⟩,⟨(R Z2240 u108 108),(R Z6358 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3151 127),Z7111,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4530,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1478,(R (R Z5416 u22 22) u86 86),Z1478,Z1478⟩,⟨Z2477,(R (R Z6557 u98 98) u116 116),Z2477,Z2477⟩,⟨Z3328,Z7246,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R Z7490 u88 88),(R u1 Z38 1)⟩,⟨(R u79 Z788 79),Z4901,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u108 108) u116 116),Z6040,(R (R (R u100 (R Z1870 u98 98) 100) u108 108) u116 116),(R (R (R u100 (R Z1870 u98 98) 100) u108 108) u116 116)⟩,⟨(R u113 Z2743 113),Z6831,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z258,Z3847,(R (R Z7647 u98 98) u108 108),Z258⟩,⟨Z1132,(R (R Z5080 u22 22) u86 86),Z1132,Z1132⟩,⟨(R u100 Z2061 100),(R Z6214 u108 108),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u113 Z2956 113),(R Z7004 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4230 u20 20),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1361,(R (R Z5314 u22 22) u86 86),Z1361,Z1361⟩,⟨Z2326,Z6402,Z2326,Z2326⟩,⟨(R u58 Z3195 58),(R Z7163 u108 108),(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨Z680,Z4714,Z680,Z680⟩,⟨(R u26 Z1506 26),Z5503,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2524 49),Z6624,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3432,(R (R Z7284 u108 108) u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,(R Z7510 u88 88),(R u1 Z91 1)⟩,⟨Z906,(R (R (R Z4937 u22 22) u76 76) u86 86),Z906,Z906⟩,⟨(R u102 Z1952 102),(R Z6084 u108 108),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2790,Z6879,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z309 15),Z3881,(R Z7680 u108 108),(R u15 Z309 15)⟩,⟨Z1190,Z5146,Z1190,Z1190⟩,⟨(R Z2104 u42 42),Z6250,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3045 127),(R Z7054 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4284 u22 22) u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1393,(R (R Z5350 u22 22) u86 86),Z1393,Z1393⟩,⟨(R u106 Z2375 106),Z6458,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3241 63),(R Z7203 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z708,(R (R Z4752 u22 22) u86 86),Z708,Z708⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5752,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6683 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3467,Z7330,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z152,Z3746,(R (R Z7547 u88 88) u108 108),Z152⟩,⟨Z951,(R Z4963 u76 76),Z951,Z951⟩,⟨Z1977,(R Z6130 u98 98),Z1977,Z1977⟩,⟨(R u127 Z2849 127),(R Z6918 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z354,(R (R (R Z4058 u22 22) u76 76) u86 86),(R Z7727 u116 116),Z354⟩,⟨Z1274,(R (R (R Z5202 u20 20) u22 22) u86 86),Z1274,Z1274⟩,⟨(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122),Z6308,(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122)⟩,⟨Z3091,(R Z7089 u88 88),Z3091,Z3091⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4309 u22 22) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5394 u22 22) u86 86),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6520,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3269 63),(R Z7224 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4791 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1653 u88 88),Z5869,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2598 49),Z6737,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,Z7375,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,Z7432,(R u65 Z24 65)⟩,⟨(R u15 Z759 15),Z4857,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1789 u36 36),(R Z5990 u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2701 49),(R (R Z6796 u88 88) u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3811,(R (R Z7594 u98 98) u116 116),(R u1 Z213 1)⟩,⟨(R Z1048 u22 22),(R Z5054 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2038,Z6186,Z2038,Z2038⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),Z6980,(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R Z400 u88 88),Z4178,(R (R Z7846 u108 108) u116 116),(R Z400 u88 88)⟩,⟨(R u58 (R u26 Z1304 26) 58),(R Z5288 u20 20),(R u58 (R u26 Z1304 26) 58),(R u58 (R u26 Z1304 26) 58)⟩,⟨Z2252,(R (R Z6364 u88 88) u98 98),Z2252,Z2252⟩,⟨(R u127 Z3162 127),(R Z7118 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4630,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1482,Z5441,Z1482,Z1482⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6562 u98 98),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3357,(R (R Z7252 u98 98) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R (R Z7496 u88 88) u108 108),(R u1 Z42 1)⟩,⟨(R Z810 u76 76),(R Z4906 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1893 u38 38),(R Z6048 u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2753,Z6837,Z2753,Z2753⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3860,(R Z7655 u108 108),(R (R Z272 u22 22) u38 38)⟩,⟨Z1142,(R (R Z5085 u22 22) u86 86),Z1142,Z1142⟩,⟨Z2066,(R Z6222 u116 116),Z2066,Z2066⟩,⟨(R u58 (R u26 Z2972 26) 58),(R (R Z7028 u108 108) u116 116),(R u58 (R u26 Z2972 26) 58),(R u58 (R u26 Z2972 26) 58)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4254 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1366,(R (R Z5321 u22 22) u86 86),Z1366,Z1366⟩,⟨Z2343,(R Z6412 u98 98),Z2343,Z2343⟩,⟨Z3211,Z7175,Z3211,Z3211⟩⟩,⟨⟨Z691,(R Z4733 u76 76),Z691,Z691⟩,⟨(R u26 Z1513 26),Z5605,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2528 113),(R Z6644 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3437,(R Z7297 u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,(R (R Z7519 u88 88) u116 116),(R u1 Z104 1)⟩,⟨(R Z914 u90 90),(R (R (R Z4944 u22 22) u76 76) u86 86),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u102 Z1959 102),Z6094,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2801 u86 86),Z6890,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z320 15),Z3885,(R Z7689 u98 98),(R u15 Z320 15)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5170,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u106 Z2110 106),Z6272,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3056 127),(R Z7063 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4294 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u26 Z1398 26),(R (R Z5360 u22 22) u86 86),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u106 Z2380 106),Z6472,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3255 127),(R Z7207 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z712,Z4766,Z712,Z712⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5833,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6696,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3493,(R Z7343 u98 98),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3760,(R (R Z7559 u88 88) u108 108),(R (R Z167 u20 20) u36 36)⟩,⟨Z964,(R Z4989 u76 76),Z964,Z964⟩,⟨Z1998,Z6144,Z1998,Z1998⟩,⟨Z2859,(R Z6929 u116 116),Z2859,Z2859⟩⟩,⟨⟨Z364,(R Z4078 u76 76),(R (R Z7743 u98 98) u108 108),Z364⟩,⟨(R Z1283 u90 90),(R (R (R Z5206 u20 20) u22 22) u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2191,Z6316,Z2191,Z2191⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7093 u88 88),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z580,Z4426,Z580,Z580⟩,⟨(R Z1445 u76 76),(R (R Z5404 u22 22) u86 86),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6534 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3273 63),Z7229,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4796 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5882,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6750 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3543,(R Z7390 u108 108),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3551,(R Z7400 u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z747 79),Z4809,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5962,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6759 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3765,(R Z7573 u108 108),(R u100 Z180 100)⟩,⟨Z999,(R Z5032 u76 76),Z999,Z999⟩,⟨Z2006,(R Z6158 u116 116),Z2006,Z2006⟩,⟨Z2871,(R Z6947 u88 88),Z2871,Z2871⟩⟩,⟨⟨Z372,(R Z4106 u76 76),(R Z7752 u98 98),Z372⟩,⟨(R u26 Z1290 26),(R Z5219 u20 20),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2212,Z6342,Z2212,Z2212⟩,⟨(R u63 Z3127 63),(R Z7102 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z589,Z4462,Z589,Z589⟩,⟨Z1465,(R (R Z5409 u22 22) u86 86),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6543 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,(R Z7238 u98 98),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,(R (R Z7448 u98 98) u108 108),(R u65 Z30 65)⟩,⟨(R u15 Z764 15),Z4890,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1800 100),(R Z6018 u116 116),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2719 49),(R Z6815 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R Z7630 u116 116),(R u65 Z232 65)⟩,⟨(R Z1070 u86 86),(R Z5069 u20 20),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6196 u98 98),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u58 (R u49 Z2917 49) 58),Z6990,(R u58 (R u49 Z2917 49) 58),(R u58 (R u49 Z2917 49) 58)⟩⟩,⟨⟨(R Z405 u88 88),(R (R (R Z4191 u20 20) u22 22) u86 86),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u26 Z1309 26),(R Z5302 u20 20),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2300,(R (R Z6383 u88 88) u108 108),Z2300,Z2300⟩,⟨Z3175,Z7126,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z657 79),Z4646,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1496,Z5462,Z1496,Z1496⟩,⟨(R u49 Z2514 49),(R Z6584 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3378,Z7265,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3668,(R (R Z7502 u88 88) u98 98),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R (R Z4921 u20 20) u22 22) u76 76) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1901 102),Z6060,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6860 u116 116),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z284,Z3868,(R Z7668 u108 108),Z284⟩,⟨Z1171,Z5100,Z1171,Z1171⟩,⟨(R u102 Z2071 102),Z6236,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3018,Z7041,Z3018,Z3018⟩⟩,⟨⟨Z459,(R (R Z4268 u22 22) u86 86),Z459,Z459⟩,⟨Z1376,(R (R Z5340 u22 22) u86 86),Z1376,Z1376⟩,⟨Z2351,Z6436,Z2351,Z2351⟩,⟨(R (R Z3226 u122 122) u128 128),(R Z7188 u88 88),(R (R Z3226 u122 122) u128 128),(R (R Z3226 u122 122) u128 128)⟩⟩,⟨⟨Z697,(R Z4740 u76 76),Z697,Z697⟩,⟨Z1536,Z5662,Z1536,Z1536⟩,⟨(R u113 Z2533 113),Z6668,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3456,(R (R Z7315 u88 88) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3726,(R (R (R Z7526 u88 88) u98 98) u108 108),(R u65 Z126 65)⟩,⟨(R Z939 u20 20),(R (R (R Z4950 u22 22) u76 76) u86 86),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u102 Z1970 102),Z6108,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2826 63),Z6906,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z3988 u22 22) u86 86),Z7703,(R u79 Z340 79)⟩,⟨(R u26 Z1236 26),Z5190,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2121,Z6286,Z2121,Z2121⟩,⟨Z3068,(R Z7077 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4300 u22 22) u86 86),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u26 Z1407 26),(R (R Z5368 u22 22) u86 86),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6488,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u127 Z3260 127),(R Z7213 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z717,(R Z4780 u20 20),Z717,Z717⟩,⟨Z1617,Z5855,Z1617,Z1617⟩,⟨(R u49 Z2551 49),Z6720,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3501,Z7351,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3578,(R (R Z7406 u88 88) u108 108),(R u1 Z9 1)⟩,⟨(R u79 Z751 79),Z4827,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5970,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2668 u36 36),Z6768,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z194,Z3793,Z7581,Z194⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z5046 u76 76),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2016,Z6170,Z2016,Z2016⟩,⟨Z2877,(R (R Z6954 u88 88) u108 108),Z2877,Z2877⟩⟩,⟨⟨Z377,(R Z4118 u76 76),(R Z7764 u98 98),Z377⟩,⟨(R u58 (R u26 Z1295 26) 58),(R Z5244 u20 20),(R u58 (R u26 Z1295 26) 58),(R u58 (R u26 Z1295 26) 58)⟩,⟨(R Z2236 u108 108),(R Z6354 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3139 63),(R Z7108 u98 98),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4502,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1469,(R (R Z5413 u22 22) u86 86),Z1469,Z1469⟩,⟨Z2465,(R (R Z6552 u98 98) u108 108),Z2465,Z2465⟩,⟨Z3325,(R Z7243 u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3635,Z7472,Z35⟩,⟨(R u15 Z768 15),Z4898,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),Z6034,(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,⟨(R u113 Z2733 113),(R Z6826 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z244,Z3830,(R Z7643 u98 98),Z244⟩,⟨Z1075,(R (R Z5075 u22 22) u86 86),Z1075,Z1075⟩,⟨(R u102 Z2058 102),Z6206,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u113 Z2952 113),(R Z6997 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4206 u20 20),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1350,(R Z5308 u20 20),Z1350,Z1350⟩,⟨Z2315,(R (R Z6392 u88 88) u116 116),Z2315,Z2315⟩,⟨(R u58 Z3188 58),(R Z7149 u116 116),(R u58 Z3188 58),(R u58 Z3188 58)⟩⟩,⟨⟨Z669,Z4686,Z669,Z669⟩,⟨(R u26 Z1501 26),Z5496,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2519 49),(R Z6610 u108 108),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3397,Z7274,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3684,(R (R Z7507 u88 88) u108 108),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4933 u20 20) u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1911,Z6072,Z1911,Z1911⟩,⟨Z2781,(R (R Z6875 u108 108) u116 116),Z2781,Z2781⟩⟩,⟨⟨(R Z294 u86 86),Z3875,(R Z7675 u116 116),(R Z294 u86 86)⟩,⟨(R Z1179 u88 88),Z5136,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2083,Z6244,Z2083,Z2083⟩,⟨(R u63 Z3031 63),(R Z7048 u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4272 u22 22) u86 86),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1389,(R (R Z5347 u22 22) u86 86),Z1389,Z1389⟩,⟨(R (R Z2369 u38 38) u42 42),Z6450,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3233 63),(R Z7199 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z705,(R Z4748 u76 76),Z705,Z705⟩,⟨(R Z1549 u90 90),Z5747,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2538 113),(R (R Z6679 u108 108) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3463,Z7321,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R (R Z7534 u88 88) u108 108),(R u65 Z130 65)⟩,⟨Z948,(R Z4960 u76 76),Z948,Z948⟩,⟨(R u102 Z1974 102),(R Z6116 u88 88),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u127 Z2841 127),Z6913,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4038,(R Z7720 u116 116),(R u79 Z346 79)⟩,⟨Z1248,(R (R (R Z5196 u20 20) u22 22) u86 86),Z1248,Z1248⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122),Z6302,(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122)⟩,⟨(R u58 Z3085 58),(R (R Z7085 u88 88) u98 98),(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4306 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1427,(R (R Z5372 u22 22) u86 86),Z1427,Z1427⟩,⟨(R u102 Z2389 102),Z6504,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3266 63),Z7220,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z722,(R (R Z4786 u22 22) u86 86),Z722,Z722⟩,⟨Z1630,Z5864,Z1630,Z1630⟩,⟨(R u49 Z2595 49),Z6731,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3519,(R (R Z7359 u98 98) u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,Z7416,(R u65 Z21 65)⟩,⟨(R u79 Z755 79),Z4853,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1782,Z5982,Z1782,Z1782⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6793 u88 88),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z201 1),Z3799,(R Z7590 u98 98),(R u1 Z201 1)⟩,⟨Z1023,(R Z5051 u76 76),Z1023,Z1023⟩,⟨Z2028,(R Z6180 u88 88),Z2028,Z2028⟩,⟨Z2884,Z6969,Z2884,Z2884⟩⟩,⟨⟨Z390,(R (R Z4128 u22 22) u86 86),Z7821,Z390⟩,⟨(R u58 (R u26 Z1301 26) 58),(R Z5264 u20 20),(R u58 (R u26 Z1301 26) 58),(R u58 (R u26 Z1301 26) 58)⟩,⟨Z2241,(R Z6359 u88 88),Z2241,Z2241⟩,⟨(R u127 Z3152 127),(R Z7113 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4538,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1479,(R (R Z5417 u22 22) u86 86),Z1479,Z1479⟩,⟨Z2478,(R (R Z6558 u98 98) u116 116),Z2478,Z2478⟩,⟨Z3351,(R Z7249 u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,(R (R Z7491 u88 88) u98 98),(R u1 Z39 1)⟩,⟨(R u79 Z792 79),Z4902,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1871,Z6042,Z1871,Z1871⟩,⟨(R u113 Z2744 113),Z6832,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3848,(R Z7648 u98 98),(R Z269 u38 38)⟩,⟨Z1135,(R (R Z5082 u22 22) u86 86),Z1135,Z1135⟩,⟨(R u100 Z2062 100),(R Z6215 u108 108),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u113 Z2958 113),(R Z7019 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4238 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,(R (R Z5315 u22 22) u86 86),Z1362,Z1362⟩,⟨Z2327,Z6404,Z2327,Z2327⟩,⟨(R u58 Z3196 58),(R (R Z7164 u108 108) u116 116),(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨Z688,Z4721,Z688,Z688⟩,⟨(R u26 Z1507 26),Z5504,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2525 113),Z6632,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3433,(R Z7287 u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3691,(R (R Z7512 u88 88) u98 98),(R u1 Z92 1)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R (R Z4939 u22 22) u76 76) u86 86),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u102 Z1953 102),Z6088,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u102 Z2791 102),(R Z6881 u116 116),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u15 Z314 15),Z3882,(R Z7682 u116 116),(R u15 Z314 15)⟩,⟨Z1191,Z5147,Z1191,Z1191⟩,⟨(R Z2105 u42 42),(R Z6256 u98 98),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3049 127),Z7056,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4290 u22 22) u86 86),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1394,(R (R Z5351 u22 22) u86 86),Z1394,Z1394⟩,⟨(R u102 Z2376 102),Z6460,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3247 63),(R Z7204 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z709,Z4760,Z709,Z709⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5824,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u58 (R u49 Z2543 49) 58),(R Z6684 u108 108),(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3488,(R Z7338 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3756,(R (R Z7549 u88 88) u116 116),(R Z163 u36 36)⟩,⟨Z952,(R Z4964 u76 76),Z952,Z952⟩,⟨Z1978,(R Z6132 u98 98),Z1978,Z1978⟩,⟨(R u127 Z2850 127),Z6921,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z356,(R (R (R Z4060 u22 22) u76 76) u86 86),Z7728,Z356⟩,⟨Z1277,(R (R (R Z5203 u20 20) u22 22) u86 86),Z1277,Z1277⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u122 122),(R Z6309 u98 98),(R (R u106 (R Z2187 u98 98) 106) u122 122),(R (R u106 (R Z2187 u98 98) 106) u122 122)⟩,⟨Z3096,(R (R Z7090 u88 88) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z574,(R (R Z4310 u22 22) u86 86),Z574,Z574⟩,⟨(R Z1442 u90 90),(R (R Z5395 u22 22) u86 86),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u106 Z2393 106),(R Z6522 u116 116),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3270 63),Z7225,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4793 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5870,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2607 49),(R Z6738 u98 98),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3539,(R Z7380 u116 116),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,Z7440,(R u65 Z25 65)⟩,⟨(R u15 Z760 15),Z4858,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1796 100),(R Z5992 u98 98),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2705 49),(R (R Z6801 u88 88) u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3813,(R Z7595 u98 98),(R u65 Z221 65)⟩,⟨Z1049,(R Z5056 u76 76),Z1049,Z1049⟩,⟨Z2039,Z6188,Z2039,Z2039⟩,⟨(R (R Z2909 u88 88) u128 128),(R Z6982 u98 98),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨Z401,Z4181,Z401,Z401⟩,⟨(R u26 Z1305 26),(R Z5289 u20 20),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2261,(R Z6368 u88 88),Z2261,Z2261⟩,⟨(R u127 Z3163 127),Z7119,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4634,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1490,Z5456,Z1490,Z1490⟩,⟨(R Z2504 u128 128),(R Z6564 u98 98),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3359,(R Z7253 u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,(R Z7497 u88 88),(R u1 Z43 1)⟩,⟨Z811,(R Z4916 u76 76),Z811,Z811⟩,⟨(R Z1894 u38 38),Z6052,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2755,(R (R Z6843 u98 98) u108 108),Z2755,Z2755⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3861,(R Z7657 u116 116),(R (R Z273 u22 22) u38 38)⟩,⟨Z1153,(R (R Z5086 u22 22) u86 86),Z1153,Z1153⟩,⟨(R u102 (R u100 Z2067 100) 102),(R Z6223 u116 116),(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨(R u58 (R u26 Z2978 26) 58),(R Z7031 u116 116),(R u58 (R u26 Z2978 26) 58),(R u58 (R u26 Z2978 26) 58)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4256 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1369,(R (R Z5323 u22 22) u86 86),Z1369,Z1369⟩,⟨Z2344,Z6416,Z2344,Z2344⟩,⟨Z3212,Z7177,Z3212,Z3212⟩⟩,⟨⟨Z692,(R (R Z4734 u20 20) u76 76),Z692,Z692⟩,⟨Z1516,Z5606,Z1516,Z1516⟩,⟨(R u113 Z2529 113),(R Z6654 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3451,(R Z7308 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R Z7520 u88 88),(R u65 Z115 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R (R Z4946 u22 22) u76 76) u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u102 Z1960 102),Z6096,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2806,(R Z6896 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z328 79),Z3886,(R Z7690 u98 98),(R u79 Z328 79)⟩,⟨(R (R Z1204 u20 20) u22 22),Z5181,(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R u106 Z2112 106),(R Z6276 u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3057 127),Z7066,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4296 u22 22) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1400,(R (R Z5361 u22 22) u86 86),Z1400,Z1400⟩,⟨(R u106 Z2381 106),(R Z6474 u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3256 127),(R Z7208 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z713,(R (R (R Z4768 u20 20) u22 22) u86 86),Z713,Z713⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5834,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6703 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3495,Z7345,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z173,Z3761,(R Z7562 u88 88),Z173⟩,⟨Z966,(R Z5008 u76 76),Z966,Z966⟩,⟨Z2001,Z6148,Z2001,Z2001⟩,⟨Z2860,Z6930,Z2860,Z2860⟩⟩,⟨⟨Z365,(R Z4090 u76 76),(R (R Z7745 u98 98) u116 116),Z365⟩,⟨(R Z1285 u90 90),(R (R (R Z5207 u20 20) u22 22) u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2192,Z6324,Z2192,Z2192⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),Z7095,(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z581,Z4438,Z581,Z581⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5405 u22 22) u86 86),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6536 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),Z7231,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4797 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5942 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),Z6752,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3545,Z7393,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,(R (R Z7401 u88 88) u98 98),(R u1 Z6 1)⟩,⟨(R u79 Z748 79),Z4810,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5964,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2645 u116 116),Z6760,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u100 Z183 100),Z3767,(R Z7575 u116 116),(R u100 Z183 100)⟩,⟨Z1004,(R Z5033 u76 76),Z1004,Z1004⟩,⟨Z2007,(R Z6159 u116 116),Z2007,Z2007⟩,⟨Z2872,(R (R Z6949 u88 88) u98 98),Z2872,Z2872⟩⟩,⟨⟨Z373,(R Z4110 u76 76),(R (R (R Z7760 u98 98) u108 108) u116 116),Z373⟩,⟨(R u26 Z1291 26),(R Z5220 u20 20),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2214,(R Z6350 u88 88),Z2214,Z2214⟩,⟨(R u63 Z3128 63),(R Z7104 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z590,Z4470,Z590,Z590⟩,⟨Z1466,(R (R Z5410 u22 22) u86 86),Z1466,Z1466⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6544 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3322,Z7239,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R (R Z7450 u98 98) u116 116),(R u65 Z31 65)⟩,⟨(R u15 Z765 15),Z4891,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1817,(R Z6020 u116 116),Z1817,Z1817⟩,⟨(R u113 Z2727 113),Z6816,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3826,(R Z7638 u108 108),(R u65 Z233 65)⟩,⟨(R Z1071 u86 86),(R Z5071 u20 20),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6198,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u58 (R u49 Z2920 49) 58),(R Z6993 u98 98),(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨Z406,(R (R (R Z4192 u20 20) u22 22) u86 86),Z406,Z406⟩,⟨Z1341,(R Z5303 u20 20),Z1341,Z1341⟩,⟨Z2303,(R Z6388 u88 88),Z2303,Z2303⟩,⟨Z3177,(R Z7130 u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z658 79),Z4678,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1497,Z5463,Z1497,Z1497⟩,⟨(R u49 Z2515 49),Z6588,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3380,(R Z7269 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,(R Z7503 u88 88),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4922 u20 20) u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1905 102),(R Z6062 u98 98),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6861,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z286 102),Z3869,(R Z7670 u116 116),(R u102 Z286 102)⟩,⟨Z1174,Z5125,Z1174,Z1174⟩,⟨(R u102 Z2072 102),(R Z6238 u88 88),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u63 Z3019 63),Z7042,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4269 u22 22) u86 86),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1381,(R (R Z5341 u22 22) u86 86),Z1381,Z1381⟩,⟨Z2352,(R Z6438 u116 116),Z2352,Z2352⟩,⟨(R Z3227 u128 128),Z7191,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨Z702,(R Z4743 u76 76),Z702,Z702⟩,⟨Z1542,Z5700,Z1542,Z1542⟩,⟨(R u113 Z2534 113),(R Z6674 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,(R Z7316 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3727,(R (R Z7527 u88 88) u98 98),(R u65 Z127 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4951 u22 22) u76 76) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 (R Z1971 u98 98) 102),Z6112,(R u102 (R Z1971 u98 98) 102),(R u102 (R Z1971 u98 98) 102)⟩,⟨(R u127 Z2834 127),(R Z6907 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4006,(R Z7709 u116 116),(R u79 Z341 79)⟩,⟨(R u26 Z1238 26),Z5192,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2125,Z6288,Z2125,Z2125⟩,⟨Z3071,(R Z7082 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4302 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1410 26),(R (R Z5369 u22 22) u86 86),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u106 Z2386 106),(R Z6494 u98 98),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3261 127),Z7215,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z719,(R Z4781 u20 20),Z719,Z719⟩,⟨Z1624,Z5857,Z1624,Z1624⟩,⟨(R u113 Z2574 113),(R Z6721 u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3505,(R Z7354 u98 98),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,(R Z7409 u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z752 79),Z4835,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5974 u88 88),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2669 u20 20),(R Z6776 u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u1 Z195 1),Z3794,(R Z7583 u108 108),(R u1 Z195 1)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z5047 u76 76),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2024,Z6172,Z2024,Z2024⟩,⟨Z2878,(R Z6957 u88 88),Z2878,Z2878⟩⟩,⟨⟨Z378,(R (R Z4125 u22 22) u86 86),(R (R Z7766 u98 98) u116 116),Z378⟩,⟨(R u26 Z1296 26),(R Z5245 u20 20),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2237 u108 108),(R Z6355 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3140 63),Z7109,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4506,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1470,(R (R Z5414 u22 22) u86 86),Z1470,Z1470⟩,⟨Z2471,(R Z6554 u98 98),Z2471,Z2471⟩,⟨Z3326,Z7244,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,(R Z7486 u116 116),(R u1 Z36 1)⟩,⟨(R u79 Z786 79),Z4899,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u116 116),Z6036,(R (R u100 (R Z1867 u98 98) 100) u116 116),(R (R u100 (R Z1867 u98 98) 100) u116 116)⟩,⟨(R u113 Z2738 113),Z6827,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z247,Z3831,(R Z7645 u98 98),Z247⟩,⟨Z1129,(R (R Z5076 u22 22) u86 86),Z1129,Z1129⟩,⟨(R u102 Z2059 102),Z6208,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2953 113),(R (R Z6998 u98 98) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4210 u20 20),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1355,(R Z5309 u20 20),Z1355,Z1355⟩,⟨Z2318,(R Z6393 u88 88),Z2318,Z2318⟩,⟨Z3192,(R Z7155 u116 116),Z3192,Z3192⟩⟩,⟨⟨Z671,Z4694,Z671,Z671⟩,⟨Z1503,Z5497,Z1503,Z1503⟩,⟨(R u49 Z2521 49),(R Z6612 u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3399,(R Z7275 u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z88,Z3686,(R Z7508 u88 88),Z88⟩,⟨Z864,(R (R Z4934 u20 20) u76 76),Z864,Z864⟩,⟨Z1912,Z6080,Z1912,Z1912⟩,⟨(R u102 Z2782 102),(R Z6876 u108 108),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z300,Z3878,(R Z7678 u108 108),Z300⟩,⟨(R Z1180 u88 88),Z5137,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2095,Z6246,Z2095,Z2095⟩,⟨(R u63 Z3036 63),(R Z7050 u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u26 Z476 26),(R (R Z4282 u22 22) u86 86),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1390,(R (R Z5348 u22 22) u86 86),Z1390,Z1390⟩,⟨(R (R Z2370 u38 38) u42 42),Z6452,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3234 63),Z7200,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z706,(R Z4749 u76 76),Z706,Z706⟩,⟨(R (R Z1551 u86 86) u90 90),Z5750,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2540 113),(R (R Z6680 u108 108) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3464,(R Z7322 u98 98),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z141,Z3739,(R (R Z7536 u88 88) u116 116),Z141⟩,⟨Z949,(R Z4961 u76 76),Z949,Z949⟩,⟨(R u102 (R Z1975 u98 98) 102),Z6120,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u127 Z2846 127),(R Z6914 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z349,(R (R Z4054 u20 20) u76 76),(R Z7723 u108 108),Z349⟩,⟨Z1254,(R (R (R Z5197 u20 20) u22 22) u86 86),Z1254,Z1254⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z6304,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u58 Z3086 58),(R Z7086 u88 88),(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4307 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1429,(R (R Z5391 u22 22) u86 86),Z1429,Z1429⟩,⟨Z2390,Z6512,Z2390,Z2390⟩,⟨(R u63 Z3267 63),(R Z7222 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z723,(R (R Z4787 u22 22) u86 86),Z723,Z723⟩,⟨Z1631,Z5866,Z1631,Z1631⟩,⟨(R u49 Z2596 49),(R Z6734 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3521,(R Z7360 u98 98),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R Z7429 u108 108),(R u65 Z22 65)⟩,⟨(R u79 Z757 79),Z4855,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1783,Z5986,Z1783,Z1783⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6794 u88 88),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z211 1),Z3800,(R (R Z7592 u98 98) u108 108),(R u1 Z211 1)⟩,⟨Z1038,(R Z5052 u76 76),Z1038,Z1038⟩,⟨Z2029,Z6182,Z2029,Z2029⟩,⟨Z2888,(R Z6977 u108 108),Z2888,Z2888⟩⟩,⟨⟨Z392,Z4158,(R (R Z7824 u108 108) u116 116),Z392⟩,⟨(R u26 Z1302 26),(R Z5265 u20 20),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2248,(R (R Z6362 u88 88) u98 98),Z2248,Z2248⟩,⟨(R u127 Z3153 127),(R Z7115 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4542,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1480,Z5432,Z1480,Z1480⟩,⟨Z2479,(R (R Z6559 u98 98) u116 116),Z2479,Z2479⟩,⟨Z3352,(R Z7250 u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,(R Z7493 u88 88),(R u1 Z40 1)⟩,⟨(R u79 Z793 79),(R (R Z4904 u20 20) u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1885,Z6044,Z1885,Z1885⟩,⟨(R u113 Z2745 113),Z6835,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3854,(R (R Z7649 u98 98) u116 116),(R (R Z270 u22 22) u38 38)⟩,⟨Z1136,(R (R Z5083 u22 22) u86 86),Z1136,Z1136⟩,⟨(R u100 Z2063 100),(R Z6216 u108 108),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R Z2961 u122 122),Z7020,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4242 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1363,(R (R Z5316 u22 22) u86 86),Z1363,Z1363⟩,⟨Z2339,Z6408,Z2339,Z2339⟩,⟨Z3197,(R Z7170 u116 116),Z3197,Z3197⟩⟩,⟨⟨Z689,Z4723,Z689,Z689⟩,⟨Z1510,Z5506,Z1510,Z1510⟩,⟨(R u113 Z2526 113),(R Z6635 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3434,Z7288,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3694,(R Z7515 u88 88),(R u1 Z101 1)⟩,⟨(R (R Z912 u86 86) u90 90),(R (R (R Z4940 u22 22) u76 76) u86 86),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u102 Z1954 102),(R Z6090 u116 116),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u102 Z2793 102),(R Z6887 u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z315 15),Z3883,Z7683,(R u15 Z315 15)⟩,⟨Z1192,Z5168,Z1192,Z1192⟩,⟨(R Z2107 u42 42),Z6260,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3050 127),Z7057,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4291 u22 22) u86 86),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1395 26),(R (R Z5352 u22 22) u86 86),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2377,Z6464,Z2377,Z2377⟩,⟨(R u127 Z3253 127),(R (R Z7205 u88 88) u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z710,Z4764,Z710,Z710⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5826,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6691 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3489,(R Z7340 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3758,(R Z7555 u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨Z960,(R Z4980 u76 76),Z960,Z960⟩,⟨Z1980,Z6136,Z1980,Z1980⟩,⟨(R u127 Z2852 127),(R Z6922 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z359,(R Z4070 u76 76),(R Z7730 u116 116),Z359⟩,⟨Z1280,(R (R (R Z5204 u20 20) u22 22) u86 86),Z1280,Z1280⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122),(R Z6310 u98 98),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122)⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R Z7091 u88 88),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z576,(R (R Z4311 u22 22) u86 86),Z576,Z576⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5396 u22 22) u86 86),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u102 Z2394 102),(R Z6524 u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3271 63),Z7227,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4794 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1656 u88 88) u128 128),Z5871,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u49 Z2608 49),(R Z6745 u116 116),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3540,Z7381,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,(R Z7441 u116 116),(R u65 Z26 65)⟩,⟨(R u15 Z761 15),Z4880,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1797 100),Z5994,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2706 49),(R (R Z6803 u88 88) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3814,(R Z7615 u116 116),(R u65 Z225 65)⟩,⟨Z1063,(R (R (R Z5057 u20 20) u22 22) u86 86),Z1063,Z1063⟩,⟨Z2040,Z6190,Z2040,Z2040⟩,⟨(R (R (R Z2910 u88 88) u116 116) u128 128),Z6984,(R (R (R Z2910 u88 88) u116 116) u128 128),(R (R (R Z2910 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R Z402 u88 88),Z4183,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u58 (R u26 Z1306 26) 58),(R Z5299 u20 20),(R u58 (R u26 Z1306 26) 58),(R u58 (R u26 Z1306 26) 58)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6372 u88 88),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3164 127),Z7121,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4637,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1491,Z5458,Z1491,Z1491⟩,⟨(R (R Z2505 u108 108) u128 128),Z6572,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3372,(R (R Z7254 u98 98) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,(R (R Z7498 u88 88) u116 116),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4917 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1896 u38 38),Z6054,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2764,(R Z6844 u98 98),Z2764,Z2764⟩⟩,⟨⟨Z275,Z3863,(R Z7662 u108 108),Z275⟩,⟨Z1154,(R (R Z5087 u22 22) u86 86),Z1154,Z1154⟩,⟨(R u102 (R u100 Z2068 100) 102),(R Z6224 u116 116),(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨(R u58 (R u26 Z2980 26) 58),(R Z7034 u116 116),(R u58 (R u26 Z2980 26) 58),(R u58 (R u26 Z2980 26) 58)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4262 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1370,(R (R Z5324 u22 22) u86 86),Z1370,Z1370⟩,⟨Z2345,Z6428,Z2345,Z2345⟩,⟨Z3223,(R Z7178 u98 98),Z3223,Z3223⟩⟩,⟨⟨Z693,(R (R (R Z4735 u22 22) u76 76) u86 86),Z693,Z693⟩,⟨(R u26 Z1519 26),Z5650,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2530 113),(R Z6656 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3452,(R Z7309 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R (R Z7522 u88 88) u98 98),(R u65 Z116 65)⟩,⟨Z917,(R (R (R Z4947 u22 22) u76 76) u86 86),Z917,Z917⟩,⟨(R u102 Z1964 102),Z6102,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u63 Z2811 63),(R Z6898 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z3911 u22 22) u86 86),(R (R Z7692 u98 98) u108 108),(R u79 Z331 79)⟩,⟨(R (R Z1205 u20 20) u22 22),Z5185,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u106 Z2113 106),Z6280,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3061 127),(R Z7068 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4297 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1401,(R (R Z5362 u22 22) u86 86),Z1401,Z1401⟩,⟨(R u102 Z2382 102),(R Z6476 u108 108),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3257 127),(R (R Z7210 u88 88) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z714,(R Z4769 u20 20),Z714,Z714⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5835,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2548 49),(R Z6704 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3496,Z7346,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3762,(R (R Z7564 u88 88) u116 116),(R u100 Z174 100)⟩,⟨Z967,(R Z5009 u76 76),Z967,Z967⟩,⟨Z2002,(R Z6150 u108 108),Z2002,Z2002⟩,⟨Z2863,(R Z6936 u98 98),Z2863,Z2863⟩⟩,⟨⟨Z366,(R Z4098 u76 76),(R Z7746 u98 98),Z366⟩,⟨(R Z1286 u90 90),(R Z5211 u20 20),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2193,(R Z6330 u108 108),Z2193,Z2193⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),Z7096,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z585,Z4446,Z585,Z585⟩,⟨Z1447,(R (R Z5406 u22 22) u86 86),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6538 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,(R Z7233 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4798 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5954,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),Z6753,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3546,(R Z7395 u116 116),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R Z7403 u88 88),(R u1 Z7 1)⟩,⟨(R u79 Z749 79),Z4811,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5966,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2652,Z6762,Z2652,Z2652⟩⟩,⟨⟨(R u100 Z186 100),Z3769,Z7576,(R u100 Z186 100)⟩,⟨Z1010,(R Z5034 u76 76),Z1010,Z1010⟩,⟨Z2009,(R Z6160 u116 116),Z2009,Z2009⟩,⟨Z2874,(R Z6951 u88 88),Z2874,Z2874⟩⟩,⟨⟨Z374,(R Z4114 u76 76),(R (R Z7761 u98 98) u108 108),Z374⟩,⟨(R u58 (R u26 Z1292 26) 58),(R Z5236 u20 20),(R u58 (R u26 Z1292 26) 58),(R u58 (R u26 Z1292 26) 58)⟩,⟨Z2229,(R Z6352 u88 88),Z2229,Z2229⟩,⟨(R u63 Z3136 63),Z7105,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z591,Z4482,Z591,Z591⟩,⟨Z1467,(R (R Z5411 u22 22) u86 86),Z1467,Z1467⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6548 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3323,Z7240,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R Z7451 u98 98),(R u65 Z32 65)⟩,⟨(R u15 Z766 15),Z4892,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1851 100),Z6030,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2731 113),(R Z6819 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3828,(R Z7640 u116 116),(R u65 Z237 65)⟩,⟨(R Z1072 u86 86),(R Z5072 u20 20),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6200,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u58 (R u49 Z2921 49) 58),(R Z6994 u98 98),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4194 u20 20),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1343,(R Z5306 u20 20),Z1343,Z1343⟩,⟨Z2305,(R (R Z6390 u88 88) u116 116),Z2305,Z2305⟩,⟨(R u58 Z3182 58),(R (R Z7134 u98 98) u116 116),(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩,⟨⟨(R u79 Z659 79),Z4682,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1499,Z5486,Z1499,Z1499⟩,⟨(R u49 Z2516 49),Z6596,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3392,Z7270,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,(R Z7504 u88 88),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4926 u20 20) u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1906 102),(R Z6064 u98 98),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6866 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z288 102),Z3873,Z7671,(R u102 Z288 102)⟩,⟨(R Z1176 u88 88),Z5127,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u100 Z2073 100),(R Z6240 u88 88),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u63 Z3024 63),(R Z7043 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z4270 u22 22) u86 86),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1382,(R (R Z5344 u22 22) u86 86),Z1382,Z1382⟩,⟨Z2358,(R Z6440 u116 116),Z2358,Z2358⟩,⟨(R (R Z3229 u122 122) u128 128),(R Z7192 u98 98),(R (R Z3229 u122 122) u128 128),(R (R Z3229 u122 122) u128 128)⟩⟩,⟨⟨Z703,(R Z4745 u76 76),Z703,Z703⟩,⟨(R (R Z1547 u86 86) u90 90),Z5705,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2536 113),(R Z6676 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3460,(R (R Z7317 u88 88) u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3729,(R (R (R Z7528 u88 88) u98 98) u116 116),(R u65 Z128 65)⟩,⟨(R Z941 u20 20),(R Z4955 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 (R Z1972 u98 98) 102),(R Z6113 u88 88),(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨(R u127 Z2837 127),Z6910,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4018,(R Z7715 u116 116),(R u79 Z343 79)⟩,⟨(R u26 Z1239 26),(R (R (R Z5193 u20 20) u22 22) u86 86),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2135,(R Z6296 u88 88),Z2135,Z2135⟩,⟨(R u58 Z3073 58),(R Z7083 u88 88),(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4304 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1413,(R (R Z5370 u22 22) u86 86),Z1413,Z1413⟩,⟨(R u106 Z2387 106),(R Z6496 u98 98),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R (R u127 Z3263 127) u128 128),Z7216,(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨Z720,(R Z4783 u20 20),Z720,Z720⟩,⟨Z1627,Z5859,Z1627,Z1627⟩,⟨(R (R (R Z2593 u98 98) u116 116) u122 122),(R Z6728 u116 116),(R (R (R Z2593 u98 98) u116 116) u122 122),(R (R (R Z2593 u98 98) u116 116) u122 122)⟩,⟨Z3506,(R Z7355 u98 98),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,Z7412,(R u65 Z19 65)⟩,⟨(R u79 Z753 79),Z4836,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5978,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6777,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z199 1),Z3795,Z7584,(R u1 Z199 1)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5049 u76 76),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2025,Z6176,Z2025,Z2025⟩,⟨Z2880,(R Z6961 u98 98),Z2880,Z2880⟩⟩,⟨⟨Z380,(R (R Z4126 u22 22) u86 86),(R (R Z7788 u108 108) u116 116),Z380⟩,⟨(R u58 (R u26 Z1297 26) 58),(R Z5255 u20 20),(R u58 (R u26 Z1297 26) 58),(R u58 (R u26 Z1297 26) 58)⟩,⟨(R Z2238 u108 108),(R Z6356 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3149,Z7110,Z3149,Z3149⟩⟩,⟨⟨(R u15 Z622 15),Z4522,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1471,(R (R Z5415 u22 22) u86 86),Z1471,Z1471⟩,⟨Z2476,(R Z6556 u98 98),Z2476,Z2476⟩,⟨Z3327,(R Z7245 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,(R Z7489 u88 88),(R u1 Z37 1)⟩,⟨(R u79 Z787 79),Z4900,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116),Z6038,(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116),(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116)⟩,⟨(R u113 Z2739 113),(R Z6829 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z249,Z3832,(R Z7646 u98 98),Z249⟩,⟨Z1130,(R (R Z5077 u22 22) u86 86),Z1130,Z1130⟩,⟨(R u102 Z2060 102),Z6212,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u113 Z2955 113),(R Z6999 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4222 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,(R Z5310 u20 20),Z1356,Z1356⟩,⟨Z2319,(R Z6396 u88 88),Z2319,Z2319⟩,⟨(R u58 Z3194 58),Z7156,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨Z676,Z4710,Z676,Z676⟩,⟨Z1504,Z5501,Z1504,Z1504⟩,⟨(R u49 Z2522 49),(R Z6620 u116 116),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3420,Z7276,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3688,(R (R Z7509 u88 88) u116 116),(R u1 Z89 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4935 u20 20) u76 76),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1923,(R Z6082 u108 108),Z1923,Z1923⟩,⟨(R u102 Z2787 102),(R Z6878 u116 116),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3880,(R (R Z7679 u108 108) u116 116),(R u15 Z308 15)⟩,⟨Z1181,Z5145,Z1181,Z1181⟩,⟨Z2096,Z6248,Z2096,Z2096⟩,⟨(R u63 Z3037 63),Z7051,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4283 u22 22) u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1392,(R (R Z5349 u22 22) u86 86),Z1392,Z1392⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6456 u98 98),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3238 63),(R Z7202 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z707,(R Z4751 u20 20),Z707,Z707⟩,⟨(R (R Z1552 u86 86) u90 90),Z5751,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2541,(R Z6682 u108 108),Z2541,Z2541⟩,⟨Z3465,Z7325,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z146,Z3745,(R Z7537 u88 88),Z146⟩,⟨Z950,(R Z4962 u76 76),Z950,Z950⟩,⟨(R u102 (R Z1976 u98 98) 102),Z6128,(R u102 (R Z1976 u98 98) 102),(R u102 (R Z1976 u98 98) 102)⟩,⟨(R u127 Z2847 127),Z6915,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z353,(R (R (R Z4057 u22 22) u76 76) u86 86),(R (R Z7724 u108 108) u116 116),Z353⟩,⟨Z1273,(R (R (R Z5200 u20 20) u22 22) u86 86),Z1273,Z1273⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),Z6306,(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨(R u58 Z3087 58),(R Z7088 u88 88),(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4308 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1438,(R (R Z5393 u22 22) u86 86),Z1438,Z1438⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6514 u108 108),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3268 63),Z7223,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4788 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1644,Z5868,Z1644,Z1644⟩,⟨(R u49 Z2597 49),Z6736,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3524,(R Z7365 u108 108),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R Z7431 u116 116),(R u65 Z23 65)⟩,⟨Z758,Z4856,Z758,Z758⟩,⟨(R Z1788 u36 36),Z5988,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,(R Z6795 u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z212 1),Z3810,(R Z7593 u98 98),(R u1 Z212 1)⟩,⟨(R Z1046 u22 22),(R Z5053 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2030,Z6184,Z2030,Z2030⟩,⟨(R (R Z2906 u116 116) u128 128),(R Z6979 u116 116),(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨Z394,Z4174,(R Z7825 u108 108),Z394⟩,⟨(R u58 (R u26 Z1303 26) 58),(R Z5266 u20 20),(R u58 (R u26 Z1303 26) 58),(R u58 (R u26 Z1303 26) 58)⟩,⟨Z2249,(R (R Z6363 u88 88) u98 98),Z2249,Z2249⟩,⟨(R u127 Z3154 127),Z7116,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4546,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1481,Z5440,Z1481,Z1481⟩,⟨(R (R Z2501 u108 108) u128 128),(R (R Z6560 u98 98) u116 116),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3353,(R Z7251 u98 98),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,(R Z7494 u88 88),(R u1 Z41 1)⟩,⟨(R u79 Z794 79),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1886,(R Z6046 u88 88),Z1886,Z1886⟩,⟨Z2750,(R Z6836 u116 116),Z2750,Z2750⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3858,(R Z7650 u98 98),(R (R Z271 u22 22) u38 38)⟩,⟨Z1141,(R (R Z5084 u22 22) u86 86),Z1141,Z1141⟩,⟨Z2065,Z6220,Z2065,Z2065⟩,⟨(R u58 (R u26 Z2969 26) 58),(R Z7027 u108 108),(R u58 (R u26 Z2969 26) 58),(R u58 (R u26 Z2969 26) 58)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4246 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1364,(R (R Z5319 u22 22) u86 86),Z1364,Z1364⟩,⟨Z2342,(R Z6410 u98 98),Z2342,Z2342⟩,⟨Z3201,(R Z7174 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z690,Z4731,Z690,Z690⟩,⟨(R u26 Z1512 26),Z5507,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2527 113),(R Z6643 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3436,(R Z7290 u116 116),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3697,(R Z7518 u88 88),(R u1 Z103 1)⟩,⟨(R Z913 u86 86),(R (R (R Z4941 u22 22) u76 76) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u102 Z1958 102),(R Z6092 u116 116),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2796 102),Z6889,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3884,(R Z7685 u116 116),(R u15 Z318 15)⟩,⟨Z1202,Z5169,Z1202,Z1202⟩,⟨(R Z2108 u42 42),Z6264,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3051 127),(R Z7058 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z512,(R (R Z4292 u22 22) u86 86),Z512,Z512⟩,⟨(R u26 Z1397 26),(R (R Z5359 u22 22) u86 86),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6466,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3254 127),(R Z7206 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z711,Z4765,Z711,Z711⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5828,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2545 49),(R Z6692 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3491,Z7341,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3759,(R (R (R Z7558 u88 88) u108 108) u116 116),(R (R Z165 u20 20) u36 36)⟩,⟨Z961,(R Z4988 u76 76),Z961,Z961⟩,⟨Z1993,Z6140,Z1993,Z1993⟩,⟨Z2855,(R Z6927 u108 108),Z2855,Z2855⟩⟩,⟨⟨Z363,(R Z4074 u76 76),(R Z7741 u98 98),Z363⟩,⟨(R Z1282 u90 90),(R (R (R Z5205 u20 20) u22 22) u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2189,(R Z6312 u98 98),Z2189,Z2189⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z7092 u88 88) u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z579,(R (R Z4312 u22 22) u86 86),Z579,Z579⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5403 u22 22) u86 86),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2401,Z6528,Z2401,Z2401⟩,⟨(R u63 Z3272 63),(R Z7228 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4795 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1657 u88 88) u128 128),Z5872,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u49 Z2609 49),Z6746,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3542,(R (R Z7389 u108 108) u116 116),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,(R Z7445 u98 98),(R u65 Z28 65)⟩,⟨(R u15 Z762 15),Z4881,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1798 100),Z5996,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2707 49),(R Z6804 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3816,(R Z7623 u108 108),(R u65 Z226 65)⟩,⟨Z1064,(R Z5067 u20 20),Z1064,Z1064⟩,⟨Z2050,Z6192,Z2050,Z2050⟩,⟨(R (R (R Z2911 u88 88) u116 116) u128 128),(R Z6987 u108 108),(R (R (R Z2911 u88 88) u116 116) u128 128),(R (R (R Z2911 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R Z403 u88 88),(R (R (R Z4189 u20 20) u22 22) u86 86),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u58 (R u26 Z1307 26) 58),(R Z5300 u20 20),(R u58 (R u26 Z1307 26) 58),(R u58 (R u26 Z1307 26) 58)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6376 u88 88),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3165 127),(R Z7123 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4638,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1494,Z5460,Z1494,Z1494⟩,⟨(R u49 Z2509 49),Z6576,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3373,(R Z7255 u98 98),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,(R Z7499 u88 88),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4919 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1899 102),Z6056,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2774 u38 38),(R (R Z6845 u98 98) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 Z277 102),Z3864,(R Z7664 u116 116),(R u102 Z277 102)⟩,⟨Z1167,Z5091,Z1167,Z1167⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6226,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R u58 (R u26 Z2983 26) 58),(R Z7039 u88 88),(R u58 (R u26 Z2983 26) 58),(R u58 (R u26 Z2983 26) 58)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4264 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1371,(R (R Z5325 u22 22) u86 86),Z1371,Z1371⟩,⟨Z2347,(R Z6430 u108 108),Z2347,Z2347⟩,⟨(R (R Z3224 u122 122) u128 128),Z7181,(R (R Z3224 u122 122) u128 128),(R (R Z3224 u122 122) u128 128)⟩⟩,⟨⟨Z694,(R Z4736 u76 76),Z694,Z694⟩,⟨Z1529,Z5660,Z1529,Z1529⟩,⟨(R u113 Z2531 113),(R Z6663 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3454,(R (R Z7310 u88 88) u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,(R (R Z7523 u88 88) u98 98),(R u65 Z117 65)⟩,⟨Z935,(R (R (R Z4948 u22 22) u76 76) u86 86),Z935,Z935⟩,⟨(R u102 Z1965 102),Z6104,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u63 Z2814 63),Z6901,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z3986 u22 22) u86 86),(R (R Z7694 u98 98) u116 116),(R u79 Z334 79)⟩,⟨(R (R Z1208 u20 20) u22 22),Z5187,(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨(R u106 Z2115 106),(R Z6282 u116 116),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3062 127),Z7070,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4298 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1404,(R (R Z5365 u22 22) u86 86),Z1404,Z1404⟩,⟨(R u102 Z2383 102),(R Z6482 u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3258 127),(R Z7211 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z715,(R Z4773 u20 20),Z715,Z715⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5836,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u58 (R u49 Z2549 49) 58),(R Z6717 u88 88),(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3498,Z7349,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3763,Z7567,(R u100 Z177 100)⟩,⟨Z969,(R Z5010 u76 76),Z969,Z969⟩,⟨Z2003,(R Z6152 u108 108),Z2003,Z2003⟩,⟨Z2866,(R Z6941 u108 108),Z2866,Z2866⟩⟩,⟨⟨Z369,(R Z4100 u76 76),(R (R Z7749 u98 98) u108 108),Z369⟩,⟨Z1287,(R Z5216 u20 20),Z1287,Z1287⟩,⟨Z2197,(R Z6332 u108 108),Z2197,Z2197⟩,⟨Z3124,(R Z7097 u98 98),Z3124,Z3124⟩⟩,⟨⟨Z586,Z4454,Z586,Z586⟩,⟨Z1452,(R (R Z5407 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6540 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,(R Z7235 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z745 79),Z4800,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5958,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6754 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3547,(R Z7398 u88 88),Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33801 ok33801)
