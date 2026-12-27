import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s28437 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3228003) (lf 155653) (lf 155653)) (node (lf 100616656707719) (lf 85767007666204) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523155985) (lf 1044912086343999500) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040911023) (lf 120960238452816) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 1008913531129298998) (lf 13624369291) (lf 13624369291)) (node (lf 102816619585683) (lf 8043735271623384268840) (lf 102816619585683) (lf 102816619585683)) (node (lf 134154714497172) (lf 6789068426640514777096) (lf 134154714497172) (lf 134154714497172)) (node (lf 8121131065) (lf 8560226102284798001212) (lf 8121131065) (lf 8121131065))) (node (node (lf 1220629) (lf 837748699420852240) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 927843783054671924) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057749) (lf 8707691942095406694412) (lf 68725987057749) (lf 68725987057749)) (lf 9335178535360133824700)) (node (node (lf 121506572230805) (lf 138546787024920) (lf 121506572230805) (lf 121506572230805)) (node (lf 663621) (lf 1117009263874179148) (lf 663621) (lf 663621)) (node (lf 15906709733) (lf 1044916484390289428) (lf 15906709733) (lf 15906709733)) (lf 3440927))) (node (node (node (lf 1409392645) (lf 3408249) (lf 1409392645) (lf 1409392645)) (node (lf 11342766217) (lf 9297996768450533867548) (lf 11342766217) (lf 11342766217)) (node (lf 123709085573265) (lf 13556768842) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443662547) (lf 7674692309255023198258) (lf 16443662547) (lf 16443662547))) (node (node (lf 702640716170477700) (lf 981902379597906006) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325524332597) (lf 1134999473396514856) (lf 64325524332597) (lf 64325524332597)) (node (lf 712789) (lf 127552476479496) (lf 712789) (lf 712789)) (node (lf 2056315) (lf 1062964968028782660) (lf 2056315) (lf 2056315))) (node (node (lf 116558232961156) (lf 7896161305839299887120) (lf 116558232961156) (lf 116558232961156)) (node (lf 8389107765) (lf 1008919572671742004) (lf 8389107765) (lf 8389107765)) (node (lf 121510733455517) (lf 8560181039900245147660) (lf 121510733455517) (lf 121510733455517)) (lf 2056431)) (node (node (lf 8117414155484147122316) (lf 123151745384472) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 99740291233316286277107722) (lf 8265096221399022469198) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577781927) (lf 11409063978) (lf 16577781927) (lf 16577781927)) (lf 3375413))) (node (node (node (lf 11208351879) (lf 3506559) (lf 11208351879) (lf 11208351879)) (node (lf 12550758539) (lf 9298113862040845713436) (lf 12550758539) (lf 12550758539)) (node (lf 8929206034056162730178) (lf 127558314950724) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 112434676543674628493180980) (lf 936849882932084792) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1187857) (lf 79169937670160) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 9150422825756193669166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794649) (lf 909801896486141960) (lf 794649) (lf 794649)) (node (lf 2072701) (lf 9003002015344788996178) (lf 2072701) (lf 2072701))) (node (node (lf 3825410069) (lf 1008892084880637976) (lf 3825410069) (lf 3825410069)) (node (lf 175930450870304) (lf 1117015860944044084) (lf 175930450870304) (lf 175930450870304)) (node (lf 1843423) (lf 93468420816916) (lf 1843423) (lf 1843423)) (lf 1056881)) (node (node (lf 1564827) (lf 1008923970718318616) (lf 1564827) (lf 1564827)) (node (lf 42336231399437) (lf 9298167936022699835476) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355080077480) (lf 12348588088) (lf 136355080077480) (lf 136355080077480)) (lf 3522881))) (node (node (node (lf 756683911430455428) (lf 119859854393368) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129754989936780) (lf 1008898681950601256) (lf 129754989936780) (lf 129754989936780)) (node (lf 6241820741) (lf 1062964968028889170) (lf 6241820741) (lf 6241820741)) (node (lf 8121147447) (lf 8707854095871248138296) (lf 8121147447) (lf 8121147447))) (node (node (lf 936836693155233932) (lf 756683905725431824) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 3825541145) (lf 981880383795314734) (lf 3825541145) (lf 3825541145)) (node (lf 8191345281055680184474) (lf 7453151215494289850380) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 139105067180221)) (node (node (lf 14698111115) (lf 95662612267032) (lf 14698111115) (lf 14698111115)) (node (lf 118211393151111) (lf 7896161328929044070458) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892581) (lf 6936804515414115024916) (lf 1892581) (lf 1892581)) (lf 3326221)) (node (node (lf 10805813393) (lf 7895963154052764991516) (lf 10805813393) (lf 10805813393)) (node (lf 100949364644900102929432590) (lf 12818907144) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930661) (lf 134153036005436) (lf 68727060930661) (lf 68727060930661)) (lf 3162451)))) (node (node (node (node (lf 1138821) (lf 3342701) (lf 1138821) (lf 1138821)) (node (lf 819750800968704134) (lf 1008892084880834588) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 53331750412305) (lf 909808494965243924) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695761) (lf 120960372670546) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15944059559947) (lf 1116999922454822970) (lf 15944059559947) (lf 15944059559947)) (node (lf 102266796662930) (lf 9298113868637915480104) (lf 102266796662930) (lf 102266796662930)) (node (lf 5839151175) (lf 8117233999950018412552) (lf 5839151175) (lf 5839151175)) (node (lf 136905775554745) (lf 909835981346619460) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 46731190542357) (lf 79172353818640) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150620029098) (lf 102262098051124) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057693) (lf 7674692288364302270476) (lf 68725987057693) (lf 68725987057693)) (lf 1056863)) (node (node (lf 103914654638229) (lf 981884780365135896) (lf 103914654638229) (lf 103914654638229)) (node (lf 565257) (lf 117655261069388) (lf 565257) (lf 565257)) (node (lf 1941733) (lf 8707773011286746021908) (lf 1941733) (lf 1941733)) (lf 3424553))) (node (node (node (lf 10000343173) (lf 3539321) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402121) (lf 981870486714155036) (lf 128104447402121) (lf 128104447402121)) (node (lf 123159329751184) (lf 15570821224) (lf 123159329751184) (lf 123159329751184)) (node (lf 16846315731) (lf 9002920932959310135346) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154255887) (lf 1135024766928781398) (lf 3154255887) (lf 3154255887)) (node (lf 11363716799950966136882) (lf 954858784151732270) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120967255) (lf 828737102790721544) (lf 8120967255) (lf 8120967255)) (node (lf 8389615675) (lf 1062977062656868420) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691192343) (lf 9298113855443775946768) (lf 3691192343) (lf 3691192343)) (node (lf 12685107357) (lf 981901273039798324) (lf 12685107357) (lf 12685107357)) (node (lf 139103322218653) (lf 8117477196528920117260) (lf 139103322218653) (lf 139103322218653)) (lf 1958111)) (node (node (lf 778273) (lf 954876376337989656) (lf 778273) (lf 778273)) (node (lf 129206509461643) (lf 8265105228598277226574) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584161895) (lf 127554758180906) (lf 7584161895) (lf 7584161895)) (lf 3408183))) (node (node (node (lf 13356032135) (lf 107214061027352) (lf 13356032135) (lf 13356032135)) (node (lf 129205167022219) (lf 1008892085954936860) (lf 129205167022219) (lf 129205167022219)) (node (lf 8929206034056095482002) (lf 945864779774967878) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664576213) (lf 1062950674377506872) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10035389081661512728588) (lf 981863889643962384) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1515577) (lf 1008901980485681198) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 1098953083654275080) (lf 51133398278219) (lf 51133398278219)) (lf 68727329366077)) (node (node (lf 3959660571) (lf 92362466721816) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 954863182198439990) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 9932668948) (lf 1843297) (lf 1843297)) (lf 17249018081)) (node (node (lf 1564815) (lf 1008926169741606936) (lf 1564815) (lf 1564815)) (node (lf 51132727140421) (lf 9150566962934502342742) (lf 51132727140421) (lf 51132727140421)) (node (lf 7181262891) (lf 120958627840056) (lf 7181262891) (lf 7181262891)) (lf 3260741))) (node (node (node (lf 92368641532036) (lf 138551552344088) (lf 92368641532036) (lf 92368641532036)) (node (lf 1360147563759845390) (lf 8043600163634562908200) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 5704818709) (lf 1099005860212703327) (lf 5704818709) (lf 5704818709)) (node (lf 16712130791) (lf 909830483788464188) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 8264898028930557345808) (lf 5570207763) (lf 5570207763)) (node (lf 12416630952) (lf 9298167915131978907694) (lf 12416630952) (lf 12416630952)) (node (lf 1810525) (lf 103363488743436) (lf 1810525) (lf 1810525)) (lf 141304224719037)) (node (node (lf 33537050976269) (lf 1116988373152940056) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035941177349128326) (lf 9298113878533520130106) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925351) (lf 8560117993903508357140) (lf 1925351) (lf 1925351)) (lf 3522833)) (node (node (lf 352291) (lf 9150341751067296202780) (lf 352291) (lf 352291)) (node (lf 131405666967751) (lf 74773166587912) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484331) (lf 14093533252) (lf 16980484331) (lf 16980484331)) (lf 3490139)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652230) (lf 819740899189112860) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436448785) (lf 91265841004582) (lf 5436448785) (lf 5436448785)) (node (lf 13577380161132323242064) (lf 129757942218856) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9887797112474035109892) (lf 136352529055820) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1089973376620322962) (lf 8265123222106065813544) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 135804116164759) (lf 93467615510536) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641238713) (lf 945866977925742660) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 83418980840616371656237074) (lf 7822257235954015617040) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1548349) (lf 116553870311476) (lf 1548349) (lf 1548349)) (node (lf 68725718491165) (lf 909804095509397516) (lf 68725718491165) (lf 68725718491165)) (lf 974959)) (node (node (lf 103914386137229) (lf 1135007169977434136) (lf 103914386137229) (lf 103914386137229)) (node (lf 7047094281) (lf 1135026961187029068) (lf 7047094281) (lf 7047094281)) (node (lf 6912794663) (lf 9002956945263654748180) (lf 6912794663) (lf 6912794663)) (lf 3309867))) (node (node (node (lf 1220741) (lf 3391869) (lf 1220741) (lf 1220741)) (node (lf 128105521160329) (lf 1134992876326453276) (lf 128105521160329) (lf 128105521160329)) (node (lf 102158438020455122562727954) (lf 103360468910140) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2007157) (lf 7674692312553558081592) (lf 2007157) (lf 2007157))) (node (node (lf 9731956871) (lf 1135030264486920288) (lf 9731956871) (lf 9731956871)) (node (lf 11437512781245968597014) (lf 1135002771930906670) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 8120885273) (lf 8117396129536604045320) (lf 8120885273) (lf 8120885273)) (node (lf 16980599003) (lf 8707800062571324244042) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642899) (lf 756690501989793816) (lf 14429642899) (lf 14429642899)) (node (lf 138551150198940) (lf 1135023662652096564) (lf 138551150198940) (lf 138551150198940)) (node (lf 9298167940976811344028) (lf 8560226075896518934540) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8658067577)) (node (node (lf 778255) (lf 1135020364117164056) (lf 778255) (lf 778255)) (node (lf 1053955576127045770) (lf 8265105231896812109908) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8121032745) (lf 103366038880306) (lf 8121032745) (lf 8121032745)) (lf 3391803))) (node (node (node (lf 1140924423) (lf 107214597963800) (lf 1140924423) (lf 1140924423)) (node (lf 1941675) (lf 7822203205952626606120) (lf 1941675) (lf 1941675)) (node (lf 7852433491) (lf 1044957722384859206) (lf 7852433491) (lf 7852433491)) (node (lf 139104664461525) (lf 7674755362948341383224) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 114908697059469) (lf 1134986279256260624) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825655849) (lf 7822347324439237607470) (lf 3825655849) (lf 3825655849)) (node (lf 138003542139091) (lf 8560199052099731406856) (lf 138003542139091) (lf 138003542139091)) (lf 114852675792889672658419772)) (node (node (lf 6107389979) (lf 963862685005709336) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 1116992771199696950) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942032) (lf 120956211920916) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3219847)) (node (node (lf 270365) (lf 1117015860944044056) (lf 270365) (lf 270365)) (node (lf 51132727140365) (lf 1117010363386036310) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906726059) (lf 12617023548) (lf 15906726059) (lf 15906726059)) (lf 3162443))) (node (node (node (lf 5033517067) (lf 1008913529384468508) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664260774) (lf 954855485617045544) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045589) (lf 630578719186059272) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880247) (lf 1044938474622844988) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013707411) (lf 6862972500923845558288) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 837769590141796404) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555816989) (lf 120955675049996) (lf 53332555816989) (lf 53332555816989)) (lf 139104664527069)) (node (node (lf 85835946946058649289785356) (lf 5100699672) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 581701) (lf 963883575726948428) (lf 581701) (lf 581701)) (node (lf 1925315) (lf 7748479269057321205780) (lf 1925315) (lf 1925315)) (lf 3490073)) (node (node (lf 15302197380) (lf 783712102170083356) (lf 15302197380) (lf 15302197380)) (node (lf 8781650092566125297862) (lf 990866691188293640) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211051) (lf 16375513156) (lf 7584211051) (lf 7584211051)) (lf 3293533)))) (node (node (node (node (lf 1597587) (lf 3178869) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 7896044218846057807900) (lf 57727112241161) (lf 57727112241161)) (node (lf 7584096337) (lf 12617244732) (lf 7584096337) (lf 7584096337)) (node (lf 7852679219) (lf 828760192534904882) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321394720901) (lf 1008922871206674467) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538661834773) (lf 1008898683024703528) (lf 33538661834773) (lf 33538661834773)) (node (lf 1108007568553951382) (lf 9127362568) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315284664) (lf 1098989367538040900) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117108525670533) (lf 79172354015248) (lf 117108525670533) (lf 117108525670533)) (node (lf 33539064504349) (lf 136347495530548) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890978005) (lf 1044912086343778316) (lf 123709890978005) (lf 123709890978005)) (lf 2105591)) (node (node (lf 6936696433977169445004) (lf 113254932774936) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 58829979639883) (lf 136347495825484) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638257831) (lf 101166210285606) (lf 15638257831) (lf 15638257831)) (lf 3506479))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 8043735265026314502172) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605361361107) (lf 115455096930372) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727329300533) (lf 8707709980683172020280) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13892706443) (lf 783705503086870544) (lf 13892706443) (lf 13892706443)) (node (lf 101717107859607) (lf 7822257252446690033710) (lf 101717107859607) (lf 101717107859607)) (node (lf 991317) (lf 7305757404690416893960) (lf 991317) (lf 991317)) (node (lf 16846250203) (lf 8707908148962381332554) (lf 16846250203) (lf 16846250203))) (node (node (lf 963870385950048390) (lf 837755296490422296) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8657543225) (lf 1117010363385823284) (lf 8657543225) (lf 8657543225)) (node (lf 794719) (lf 9002956940865608237068) (lf 794719) (lf 794719)) (lf 8658034801)) (node (node (lf 1319055) (lf 116555749425176) (lf 1319055) (lf 1319055)) (node (lf 59928820162635) (lf 981901274516242516) (lf 59928820162635) (lf 59928820162635)) (node (lf 1117020816129425576) (lf 120958225186866) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3408193))) (node (node (node (lf 2751602697) (lf 13086851096) (lf 2751602697) (lf 2751602697)) (node (lf 1548429) (lf 819747494782468136) (lf 1548429) (lf 1548429)) (node (lf 51132995624981) (lf 1044946171204460618) (lf 51132995624981) (lf 51132995624981)) (node (lf 1117027414004498644) (lf 8560226100085774745656) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 114909770817677) (lf 702640711807500304) (lf 114909770817677) (lf 114909770817677)) (node (lf 3825639465) (lf 9150539919346505515054) (lf 3825639465) (lf 3825639465)) (node (lf 138003542139035) (lf 8707908112678497615880) (lf 138003542139035) (lf 138003542139035)) (lf 139105067245805)) (node (node (lf 14698127515) (lf 1116985074618007576) (lf 14698127515) (lf 14698127515)) (node (lf 1630279) (lf 8265105215404137693238) (lf 1630279) (lf 1630279)) (node (lf 1153045214564843680) (lf 6789203541226405904404) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3178765)) (node (node (lf 6509830169) (lf 1135043453861691416) (lf 6509830169) (lf 6509830169)) (node (lf 59928551661581) (lf 1117015860944175200) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250155) (lf 115461338054716) (lf 16846250155) (lf 16846250155)) (lf 3342667))) (node (node (node (lf 13624254603) (lf 116553870237748) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 1116985074618302504) (lf 1466419) (lf 1466419)) (node (lf 134704470319253) (lf 8559919828922833928200) (lf 134704470319253) (lf 134704470319253)) (node (lf 9150697582724241866934) (lf 7674755365147364638780) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013756563) (lf 783705507516235792) (lf 12013756563) (lf 12013756563)) (node (lf 11585104750433446215706) (lf 100063074762804) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 68725718605901) (lf 828739301813977100) (lf 68725718605901) (lf 68725718605901)) (lf 9445872513900345131228)) (node (node (lf 85837127663780156267462668) (lf 119852807651352) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7047094343) (lf 963886874261880908) (lf 7047094343) (lf 7047094343)) (node (lf 7047258181) (lf 909808493555908628) (lf 7047258181) (lf 7047258181)) (lf 3473693)) (node (node (lf 88859811120682653817520134) (lf 783712104586002460) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712209) (lf 1062924286098661384) (lf 1712209) (lf 1712209)) (node (lf 7449731119) (lf 120959835799626) (lf 7449731119) (lf 7449731119)) (lf 3473761))))) (node (node (node (node (node (lf 155659) (lf 3342691) (lf 155659) (lf 155659)) (node (lf 127005875314855) (lf 927827290380206108) (lf 127005875314855) (lf 127005875314855)) (node (lf 6510223439) (lf 9932890132) (lf 6510223439) (lf 6510223439)) (node (lf 16040714415) (lf 127557308317776) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 1116999922186387510) (lf 13624500363) (lf 13624500363)) (node (lf 133603213631667) (lf 8265096200508301541416) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098999269653364884) (lf 6936642379230459625480) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121032761) (lf 8707800054874742849596) (lf 8121032761) (lf 8121032761))) (node (node (lf 29138736029715) (lf 79169937899536) (lf 29138736029715) (lf 29138736029715)) (node (lf 138001260109995) (lf 954865381221548084) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555767837) (lf 846753700323491852) (lf 53332555767837) (lf 53332555767837)) (lf 9445872510601273245884)) (node (node (lf 103914386186381) (lf 100060658843672) (lf 103914386186381) (lf 103914386186381)) (node (lf 7047094341) (lf 1135023662652096588) (lf 7047094341) (lf 7047094341)) (node (lf 16443580645) (lf 1062930883168206868) (lf 16443580645) (lf 16443580645)) (lf 3473695))) (node (node (node (lf 4630618117) (lf 3424633) (lf 4630618117) (lf 4630618117)) (node (lf 15637749927) (lf 927827290380402716) (lf 15637749927) (lf 15637749927)) (node (lf 15034097870) (lf 13959422032) (lf 15034097870) (lf 15034097870)) (node (lf 16443662515) (lf 7748479285549995622450) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 1008923977362178134) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 9298275998224501112872) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120885333) (lf 129751499767816) (lf 8120885333) (lf 8120885333)) (node (lf 8389615731) (lf 1098993765584617540) (lf 8389615731) (lf 8389615731))) (node (node (lf 954848892909928580) (lf 8265096187314162008080) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8389107741) (lf 113257214492724) (lf 8389107741) (lf 8389107741)) (node (lf 139103053766813) (lf 8707754992490189996044) (lf 139103053766813) (lf 139103053766813)) (lf 2056383)) (node (node (lf 8117414157133615890572) (lf 7516815384) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 99740291233317385788735498) (lf 954876378217087054) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15503777959) (lf 111062083518506) (lf 15503777959) (lf 15503777959)) (lf 3391797))) (node (node (node (lf 13355835527) (lf 107212047581200) (lf 13355835527) (lf 13355835527)) (node (lf 15772115115) (lf 8265105201110486532124) (lf 15772115115) (lf 15772115115)) (node (lf 8043744303020015894674) (lf 129749620613188) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 112434676557187076642734132) (lf 945857082321043512) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10035172900632860393480) (lf 927820693310210064) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651925142) (lf 9297996778346138517550) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967193) (lf 936823494653018120) (lf 8120967193) (lf 8120967193)) (node (lf 68727732084845) (lf 9003074072938827055186) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3825410057) (lf 85769423388696) (lf 3825410057) (lf 3825410057)) (node (lf 175930450837536) (lf 136347495825460) (lf 175930450837536) (lf 175930450837536)) (node (lf 1827035) (lf 97866467393556) (lf 1827035) (lf 1827035)) (lf 1056865)) (node (node (lf 1826971) (lf 117655261069336) (lf 1826971) (lf 1826971)) (node (lf 59929625469003) (lf 1117009263874408532) (lf 59929625469003) (lf 59929625469003)) (node (lf 1925227) (lf 108863999754296) (lf 1925227) (lf 1925227)) (lf 3547567))) (node (node (node (lf 79174032212100) (lf 123158389325848) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433647) (lf 92366493351976) (lf 1433647) (lf 1433647)) (node (lf 7852499029) (lf 1044956066809110620) (lf 7852499029) (lf 7852499029)) (node (lf 7986896951) (lf 9003002001051137835064) (lf 7986896951) (lf 7986896951))) (node (node (lf 936836693155233928) (lf 756683907336044560) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 8120639529) (lf 9150566940944269787182) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956933029675162) (lf 7674512144379207122956) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139105067049149)) (node (node (lf 14698373275) (lf 954858784151683096) (lf 14698373275) (lf 14698373275)) (node (lf 127008023044231) (lf 8265096210403906191418) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925349) (lf 828743699860488212) (lf 1925349) (lf 1925349)) (lf 3375377)) (node (node (lf 15100813469) (lf 8043537106642709839900) (lf 15100813469) (lf 15100813469)) (node (lf 114912858300615) (lf 9127583752) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930637) (lf 13288128580) (lf 68727060930637) (lf 68727060930637)) (lf 3277139)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 1035927981531660455) (lf 85769423585308) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 62127843434513) (lf 990873288258060308) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225898279995991999184976) (lf 134154512400466) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 42332338626571) (lf 116553870311459) (lf 42332338626571) (lf 42332338626571)) (node (lf 133053390700723) (lf 963862686750916648) (lf 133053390700723) (lf 133053390700723)) (node (lf 7986667591) (lf 8559955857719852957704) (lf 7986667591) (lf 7986667591)) (node (lf 136905775456441) (lf 936857579513495620) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 29138736029701) (lf 1116971880478572560) (lf 29138736029701) (lf 29138736029701)) (node (lf 9224227824150620029082) (lf 1116994970222805044) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556749) (lf 7748479264659274694668) (lf 68725718556749) (lf 68725718556749)) (lf 1007735)) (node (node (lf 121506840682645) (lf 1008906378532012056) (lf 121506840682645) (lf 121506840682645)) (node (lf 7046995977) (lf 1117010363385823308) (lf 7046995977) (lf 7046995977)) (node (lf 2007269) (lf 8707800032884510294036) (lf 2007269) (lf 2007269)) (lf 3162411))) (node (node (node (lf 1122437) (lf 3187075) (lf 1122437) (lf 1122437)) (node (lf 12416524425) (lf 1008892084881031196) (lf 12416524425) (lf 12416524425)) (node (lf 15034097808) (lf 15570108511) (lf 15034097808) (lf 15034097808)) (node (lf 16846315699) (lf 9002947954557074407474) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301739535) (lf 1008926176385433690) (lf 5301739535) (lf 5301739535)) (node (lf 93091568025198314593337364) (lf 1008901980485484590) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510272537) (lf 7305739390291907379208) (lf 6510272537) (lf 6510272537)) (node (lf 8255135803) (lf 1099008059235991620) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691175955) (lf 1008885488885170192) (lf 3691175955) (lf 3691175955)) (node (lf 16980091067) (lf 1008922871206674484) (lf 16980091067) (lf 16980091067)) (node (lf 139103053717661) (lf 8560199054298754662412) (lf 139103053717661) (lf 139103053717661)) (lf 1958079)) (node (node (lf 221207) (lf 981897974504865816) (lf 221207) (lf 221207)) (node (lf 129207314768011) (lf 8265123242996786741326) (lf 129207314768011) (lf 129207314768011)) (node (lf 8121098345) (lf 134151828045866) (lf 8121098345) (lf 8121098345)) (lf 3424567))) (node (node (node (lf 7305658333200028598407) (lf 3489947672) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053944579064422538) (lf 9150593952646429409308) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1744981) (lf 990900776048754758) (lf 1744981) (lf 1744981)) (node (lf 139104933028069) (lf 1098979471933341752) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10035389081661512728584) (lf 1008885487810838544) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 3825655861) (lf 95665028431918) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608357357961242) (lf 7674737322161552801800) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 68727329235005)) (node (node (lf 6107144219) (lf 819747494782369816) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 981884780365316150) (lf 680003) (lf 680003)) (node (lf 106390194929471084095471648) (lf 111060607123476) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 141304157634784)) (node (node (lf 8191210140627507527822) (lf 1117012562409111576) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59928820162629) (lf 1008923971792142422) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 127555697705016) (lf 16040960235) (lf 16040960235)) (lf 3342661))) (node (node (node (lf 1138699) (lf 85767007526940) (lf 1138699) (lf 1138699)) (node (lf 131403384971431) (lf 9297978760649094119464) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852433429) (lf 5460866824533992112136) (lf 7852433429) (lf 7852433429)) (node (lf 16712130775) (lf 936852081955340348) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570453523) (lf 756683909751963664) (lf 5570453523) (lf 5570453523)) (node (lf 16644513974) (lf 1116988373153480750) (lf 16644513974) (lf 16644513974)) (node (lf 53332555817045) (lf 9395798028) (lf 53332555817045) (lf 53332555817045)) (lf 141304224653533)) (node (node (lf 51129237020685) (lf 1135002771930857496) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035945575395639430) (lf 8265105217603160948794) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990887) (lf 9002839851673342902292) (lf 1990887) (lf 1990887)) (lf 3277077)) (node (node (lf 417827) (lf 9297915703657241051164) (lf 417827) (lf 417827)) (node (lf 114912858267791) (lf 891817738707189768) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484325) (lf 14764703812) (lf 16980484325) (lf 16980484325)) (lf 3178845)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 7822239228152575868956) (lf 1384489) (lf 1384489)) (node (lf 62128917192781) (lf 11409285162) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577380161132323209296) (lf 134155988795496) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 86321394720907) (lf 1008919579315667022) (lf 86321394720907) (lf 86321394720907)) (node (lf 33538930286643) (lf 981877085260431400) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804116066455) (lf 97865662087176) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956185273) (lf 990902974870536260) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 83418980840614172431630340) (lf 954842291477512208) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4094124085) (lf 117653516156980) (lf 4094124085) (lf 4094124085)) (node (lf 105181121531399715726983244) (lf 936825693676273676) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 909407)) (node (node (lf 121506572181645) (lf 102259682131992) (lf 121506572181645) (lf 121506572181645)) (node (lf 860169) (lf 123152819290188) (lf 860169) (lf 860169)) (node (lf 16040927463) (lf 9003001981259928535060) (lf 16040927463) (lf 16040927463)) (lf 3326251))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962468488) (lf 7822347314543632957468) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 120410953392339) (lf 108864469516356) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727329415221) (lf 7748479288848530505784) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11745239183) (lf 1135043458626453624) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957927) (lf 819750794793762862) (lf 101717107957927) (lf 101717107957927)) (node (lf 794709) (lf 8560117987306438590472) (lf 794709) (lf 794709)) (node (lf 16980598971) (lf 8707809069770579001418) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159239) (lf 783712100156669976) (lf 12282159239) (lf 12282159239)) (node (lf 1564859) (lf 981902372551442484) (lf 1564859) (lf 1564859)) (node (lf 1135030266232520860) (lf 8707800028486463782924) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8658067569)) (node (node (lf 10551960966120767406094) (lf 963886874261880856) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1053962173196812426) (lf 963886876006727764) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136904835915945) (lf 11945934898) (lf 136904835915945) (lf 136904835915945)) (lf 3178813))) (node (node (node (lf 1140924421) (lf 107214866432024) (lf 1140924421) (lf 1140924421)) (node (lf 12684976269) (lf 8264925063722461151272) (lf 12684976269) (lf 12684976269)) (node (lf 5704933397) (lf 1062958370959122502) (lf 5704933397) (lf 5704933397)) (node (lf 9298276040563618513108) (lf 8117477220718175928376) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 114908697059465) (lf 6198808649475800924176) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825655833) (lf 8043735274921919152174) (lf 3825655833) (lf 3825655833)) (node (lf 121510733439131) (lf 8707773004689676255240) (lf 121510733439131) (lf 121510733439131)) (lf 114852675792889672658288700)) (node (node (lf 10537361555) (lf 981877083783626776) (lf 10537361555) (lf 10537361555)) (node (lf 5704884293) (lf 1135007169977614390) (lf 5704884293) (lf 5704884293)) (node (lf 1013431976714698912) (lf 127553281785876) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3227907)) (node (node (lf 6509830173) (lf 1135030259721961496) (lf 6509830173) (lf 6509830173)) (node (lf 59928820162573) (lf 1008926170815397978) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 108864268189756) (lf 16040943819) (lf 16040943819)) (lf 3195211))) (node (node (node (lf 9597722763) (lf 1116999920441557020) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260750) (lf 981877083783921704) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 7453115184498247565320) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 1062952873400762428) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 783705505100316688) (lf 14161191059) (lf 14161191059)) (node (lf 33539064422427) (lf 100060658843700) (lf 33539064422427) (lf 33539064422427)) (node (lf 51133398294605) (lf 129751768203276) (lf 51133398294605) (lf 51133398294605)) (lf 139104664527037)) (node (node (lf 85837127537679366701088780) (lf 113254932578328) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7047012421) (lf 981897974504865868) (lf 7047012421) (lf 7047012421)) (node (lf 1990851) (lf 8560136008302017871892) (lf 1990851) (lf 1990851)) (lf 3375389)) (node (node (lf 1368103) (lf 7822203199355556839452) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297806) (lf 1044940126038065160) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211047) (lf 114362497499206) (lf 7584211047) (lf 7584211047)) (lf 3318163)))) (node (node (node (node (lf 873778601320824964) (lf 3277173) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 10920940896786378440712) (lf 8264979100320919928860) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 6510223377) (lf 1564740) (lf 6510223377) (lf 6510223377)) (node (lf 7718199347) (lf 7674674294856513683506) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731940485) (lf 1008922871206674499) (lf 9731940485) (lf 9731940485)) (node (lf 64325524299827) (lf 9150593959243499175976) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553853078) (lf 108860778528776) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1121531563521933496) (lf 1062963868517138500) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 85771907383428) (lf 7822347307946563190800) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723570860085) (lf 138546787221556) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218715) (lf 1062926485121695756) (lf 139103322218715) (lf 139103322218715)) (lf 2105583)) (node (node (lf 8117288054694580748428) (lf 116553870311448) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 99740291233317385855918146) (lf 138546787516492) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911047) (lf 103365233573926) (lf 16040911047) (lf 16040911047)) (lf 3522863))) (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (node (lf 12550791339) (lf 8265096193911231774748) (lf 12550791339) (lf 12550791339)) (node (lf 120410819158163) (lf 120952655151172) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727329169461) (lf 9002857885863061717048) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11745222791) (lf 79168327057424) (lf 11745222791) (lf 11745222791)) (node (lf 100617327796375) (lf 8043618181331607306286) (lf 100617327796375) (lf 100617327796375)) (node (lf 696345) (lf 7674692286165279014920) (lf 696345) (lf 696345)) (node (lf 16846250171) (lf 9003074068540780544074) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759301641) (lf 85767007469592) (lf 31337759301641) (lf 31337759301641)) (node (lf 175925887434784) (lf 119854284357684) (lf 175925887434784) (lf 175925887434784)) (node (lf 778331) (lf 8707854071681992327180) (lf 778331) (lf 778331)) (lf 8658034785)) (node (node (lf 1564833) (lf 1117009263874179096) (lf 1564833) (lf 1564833)) (node (lf 44535388921869) (lf 9298140914424935563348) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108541542568) (lf 127555295051826) (lf 128108541542568) (lf 128108541542568)) (lf 3440961))) (node (node (node (lf 2751668233) (lf 113262784528408) (lf 2751668233) (lf 2751668233)) (node (lf 1941693) (lf 92364077432872) (lf 1941693) (lf 1941693)) (node (lf 64327135158341) (lf 1062960569982378058) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135041812513980628) (lf 8707800052675719594040) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 114909770817673) (lf 7600761199080276983824) (lf 114909770817673) (lf 114909770817673)) (node (lf 3825639449) (lf 9298113871936450363438) (lf 3825639449) (lf 3825639449)) (node (lf 138003407855819) (lf 81373255860236) (lf 138003407855819) (lf 138003407855819)) (lf 139105067245789)) (node (node (lf 12550627475) (lf 1134999473395925016) (lf 12550627475) (lf 12550627475)) (node (lf 5839118407) (lf 981886979388571706) (lf 5839118407) (lf 5839118407)) (node (lf 942181) (lf 6936777493816350752788) (lf 942181) (lf 942181)) (lf 3244301)) (node (node (lf 270353) (lf 756690502795198492) (lf 270353) (lf 270353)) (node (lf 59929625468941) (lf 1135030259722092640) (lf 59929625468941) (lf 59929625468941)) (node (lf 15772246187) (lf 120958896275516) (lf 15772246187) (lf 15772246187)) (lf 3359055))) (node (node (node (lf 11476787339) (lf 117660831105076) (lf 11476787339) (lf 11476787339)) (node (lf 32439284441139) (lf 1134999473396219944) (lf 32439284441139) (lf 32439284441139)) (node (lf 134705007206549) (lf 8707493781512778776584) (lf 134705007206549) (lf 134705007206549)) (node (lf 2039929) (lf 7748542341442337062972) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 9150368766067990708240) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648939) (lf 1116992771199516724) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398229021) (lf 7453313345080875483148) (lf 51133398229021) (lf 51133398229021)) (lf 9445872513900345131196)) (node (node (lf 85837127663781805736230924) (lf 123151745187864) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 860231) (lf 981901273039798348) (lf 860231) (lf 860231)) (node (lf 7852630117) (lf 936830091722784788) (lf 7852630117) (lf 7852630117)) (lf 3490077)) (node (node (lf 100617059377319) (lf 9297942725255005323292) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436465229) (lf 1098953083654496264) (lf 5436465229) (lf 5436465229)) (node (lf 16040943823) (lf 127556905664586) (lf 16040943823) (lf 16040943823)) (lf 3490145))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178861) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 954848888547082268) (lf 127005875364007) (lf 127005875364007)) (node (lf 7583965263) (lf 81370236354580) (lf 7583965263) (lf 7583965263)) (node (lf 1076488969238724782) (lf 129756331606096) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7453250302387237781643) (lf 963877535123947578) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945163411) (lf 954855487496159272) (lf 133602945163411) (lf 133602945163411)) (node (lf 134155184283796) (lf 666607516205088776) (lf 134155184283796) (lf 134155184283796)) (node (lf 113643749955258445950943288) (lf 9002947960054632546364) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 46732801122323) (lf 954842291477315600) (lf 46732801122323) (lf 46732801122323)) (node (lf 138001260109979) (lf 963872580610506804) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725987057741) (lf 7305757406889440149516) (lf 68725987057741) (lf 68725987057741)) (lf 1056887)) (node (node (lf 121506572230797) (lf 954863182198259736) (lf 121506572230797) (lf 121506572230797)) (node (lf 5436383241) (lf 981902372551442508) (lf 5436383241) (lf 5436383241)) (node (lf 1908965) (lf 1098959680724041748) (lf 1908965) (lf 1908965)) (lf 3211559))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335497) (lf 954848888547278876) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027440272) (lf 14093639762) (lf 14027440272) (lf 14027440272)) (node (lf 16577880275) (lf 8117414167024857743410) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140973579) (lf 117660831318102) (lf 1140973579) (lf 1140973579)) (node (lf 64325524299797) (lf 837765192095268910) (lf 64325524299797) (lf 64325524299797)) (node (lf 5839167513) (lf 134149546344456) (lf 5839167513) (lf 5839167513)) (node (lf 8389615723) (lf 1062970465587003460) (lf 8389615723) (lf 8389615723))) (node (node (lf 116558702747780) (lf 954842293356625936) (lf 116558702747780) (lf 116558702747780)) (node (lf 68723570810909) (lf 1117005965339246644) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103322218709) (lf 7674755338759085572108) (lf 139103322218709) (lf 139103322218709)) (lf 2023663)) (node (node (lf 270363) (lf 136347495530520) (lf 270363) (lf 270363)) (node (lf 129207314800843) (lf 9150539936938691559502) (lf 129207314800843) (lf 129207314800843)) (node (lf 9076870068535266164902) (lf 114360618450986) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424565))) (node (node (node (lf 11208417415) (lf 1008913528579162128) (lf 11208417415) (lf 11208417415)) (node (lf 15771984011) (lf 8265123215508996046876) (lf 15771984011) (lf 15771984011)) (node (lf 8929188018558074372242) (lf 134148203995204) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028083) (lf 990893079265837112) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 82209907356971112272592904) (lf 954842291477086224) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9076653869361651826838) (lf 927837185985052718) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 991257) (lf 990866690986770440) (lf 991257) (lf 991257)) (node (lf 68727732019293) (lf 9003074078436385194076) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 84626873552489231146975240) (lf 1116978477548142616) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 565315) (lf 138546787516468) (lf 565315) (lf 565315)) (node (lf 1827031) (lf 101165002326036) (lf 1827031) (lf 1827031)) (lf 17249050873)) (node (node (lf 1237135) (lf 1117010363385823256) (lf 1237135) (lf 1237135)) (node (lf 51132458688525) (lf 1135023662652325972) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315742795) (lf 111063023042616) (lf 7315742795) (lf 7315742795)) (lf 3178821))) (node (node (node (lf 92368171745412) (lf 13087146008) (lf 92368171745412) (lf 92368171745412)) (node (lf 1360147563759878182) (lf 1116985074618105896) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 6241820693) (lf 1062970465587028060) (lf 6241820693) (lf 6241820693)) (node (lf 7986667575) (lf 9003074058645175894072) (lf 7986667575) (lf 7986667575))) (node (node (lf 936836693155217544) (lf 7822176171160722800656) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 8120639513) (lf 1008901981559586862) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029609626) (lf 8707529812508821061644) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 141304224719085)) (node (node (lf 8043618171440365453450) (lf 1008901980485435416) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035945575865442498) (lf 954865383100809274) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990885) (lf 7453313349478921994260) (lf 1990885) (lf 1990885)) (lf 3457297)) (node (node (lf 15100813457) (lf 8264898035527627112476) (lf 15100813457) (lf 15100813457)) (node (lf 131405666967755) (lf 14966390792) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429734148749317144652) (lf 13556596804) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (node (lf 1035923583082487942) (lf 1116978477548339228) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6510223437) (lf 1044916484390510612) (lf 6510223437) (lf 6510223437)) (node (lf 13577380161132323242088) (lf 129757136912476) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 42333143965709) (lf 117660831105100) (lf 42333143965709) (lf 42333143965709)) (node (lf 133053122240658) (lf 9150548923247225389096) (lf 133053122240658) (lf 133053122240658)) (node (lf 135804116164807) (lf 8707529810309797806088) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283625) (lf 1062958370958917700) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 46732801155093) (lf 1134986279256490000) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227824150619963546) (lf 1135009369000722484) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51132995575837) (lf 8707709956493916209164) (lf 51132995575837) (lf 51132995575837)) (lf 1007727)) (node (node (lf 103914654638221) (lf 100063074762776) (lf 103914654638221) (lf 103914654638221)) (node (lf 860241) (lf 1008926169741606988) (lf 860241) (lf 860241)) (node (lf 1892455) (lf 8117513229723985657876) (lf 1892455) (lf 1892455)) (lf 3195179))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 15637881001) (lf 85769423781916) (lf 15637881001) (lf 15637881001)) (node (lf 50033618231379) (lf 97862910771250) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 846777889579302968) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 1117012567442522202) (lf 5301985295) (lf 5301985295)) (node (lf 11363716799950966136852) (lf 95665028235310) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 991319) (lf 7453313342881852227592) (lf 991319) (lf 991319)) (node (lf 16980599027) (lf 8707773038774536716358) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838921751) (lf 9298167898639304491024) (lf 5838921751) (lf 5838921751)) (node (lf 139100906021021) (lf 116555749425204) (lf 139100906021021) (lf 139100906021021)) (node (lf 1135030266232520916) (lf 8707773006888699510796) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 9445859000902036996286)) (node (node (lf 221199) (lf 1008919572671741976) (lf 221199) (lf 221199)) (node (lf 1053962173398212802) (lf 1008919573745631310) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66528037642281) (lf 828755794488393770) (lf 66528037642281) (lf 66528037642281)) (lf 3506487))) (node (node (node (lf 1122313) (lf 4496719896) (lf 1122313) (lf 1122313)) (node (lf 1548459) (lf 9298167905236374257692) (lf 1548459) (lf 1548459)) (node (lf 6241820755) (lf 1044943978019749958) (lf 6241820755) (lf 6241820755)) (node (lf 139104933028053) (lf 8560181064089500958776) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10035389081661512712200) (lf 79172353589264) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 31339772813337) (lf 1116988373153185838) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608357357895706) (lf 8707754990291166740488) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 68726792364093)) (node (node (lf 3959644179) (lf 92364077334552) (lf 3959644179) (lf 3959644179)) (node (lf 1630403) (lf 1008906378532192310) (lf 1630403) (lf 1630403)) (node (lf 141302345474257) (lf 114359142055956) (lf 141302345474257) (lf 141302345474257)) (lf 3162371)) (node (node (lf 2214830105) (lf 1135026961187029016) (lf 2214830105) (lf 2214830105)) (node (lf 44535388872717) (lf 9150593984532266614870) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846266603) (lf 129754720993336) (lf 16846266603) (lf 16846266603)) (lf 3162439))) (node (node (node (lf 2885787659) (lf 85767007789084) (lf 2885787659) (lf 2885787659)) (node (lf 131403384938639) (lf 7822257249148155150376) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672045637) (lf 76974940848136) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130743) (lf 945859281344299068) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 9150341744470226436112) (lf 10134659219) (lf 10134659219)) (node (lf 16644513960) (lf 1135002771931398190) (lf 16644513960) (lf 16644513960)) (node (lf 53332555817037) (lf 111060070252556) (lf 53332555817037) (lf 53332555817037)) (lf 141304224653501)) (node (node (lf 51131384569877) (lf 100059182432280) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486466157489704943750) (lf 9298167921729048674362) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892547) (lf 846758098370002964) (lf 1892547) (lf 1892547)) (lf 3293461)) (node (node (lf 1384581) (lf 783712100559470620) (lf 1384581) (lf 1384581)) (node (lf 131405666967695) (lf 891787499385962504) (lf 131405666967695) (lf 131405666967695)) (node (lf 138554371817700) (lf 15570108484) (lf 138554371817700) (lf 138554371817700)) (lf 3244381)))) (node (node (node (node (lf 1204363) (lf 3506545) (lf 1204363) (lf 1204363)) (node (lf 31338833174537) (lf 837755297698627612) (lf 31338833174537) (lf 31338833174537)) (node (lf 53331750395921) (lf 93464864260138) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577380161132188991568) (lf 134156257230956) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 9731940491) (lf 1117005970372755534) (lf 9731940491) (lf 9731940491)) (node (lf 31339638579221) (lf 9150566937645734903848) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553951430) (lf 101164197019656) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315284712) (lf 1044946171204288580) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 83418980840616371656237060) (lf 981863889644388368) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4094124061) (lf 123151745384500) (lf 4094124061) (lf 4094124061)) (node (lf 105180088500219139439820828) (lf 945832893065232396) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 14093889000144529899614)) (node (node (lf 121508719730837) (lf 954865381221548056) (lf 121508719730837) (lf 121508719730837)) (node (lf 1663051) (lf 1117015860944044108) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 9003056024455457079316) (lf 16577798375) (lf 16577798375)) (lf 3359023))) (node (node (node (lf 4764803079) (lf 3473789) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 8265069172313467502620) (lf 1400875) (lf 1400875)) (node (lf 133605092925651) (lf 108858027065412) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867061) (lf 8117414170323392626744) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892722831) (lf 702640708586242064) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957911) (lf 819750797209681966) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120967253) (lf 8707691939896383438856) (lf 8120967253) (lf 8120967253)) (node (lf 16846315739) (lf 8560280153176907939914) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 85765396856856) (lf 14429642887) (lf 14429642887)) (node (lf 1564855) (lf 1008923970718318644) (lf 1564855) (lf 1564855)) (node (lf 1135028616763703452) (lf 9002947933666353479692) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8658067553)) (node (node (lf 1319067) (lf 981901273039798296) (lf 1319067) (lf 1319067)) (node (lf 8634058124478159274122) (lf 9150548947436481200212) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835899561) (lf 114361155321906) (lf 136904835899561) (lf 136904835899561)) (lf 3350935))) (node (node (node (lf 22541666230281) (lf 5100560408) (lf 22541666230281) (lf 22541666230281)) (node (lf 15906349227) (lf 9150368779262130241576) (lf 15906349227) (lf 15906349227)) (node (lf 51132995625029) (lf 990902975072010314) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982863588) (lf 8707773031077955321912) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 88520417976457) (lf 6420169578360718196752) (lf 88520417976457) (lf 88520417976457)) (node (lf 8120639543) (lf 8265096203806836424750) (lf 8120639543) (lf 8120639543)) (node (lf 138003542139083) (lf 8707800026287440527368) (lf 138003542139083) (lf 138003542139083)) (lf 114852675792889672121417788)) (node (node (lf 10537361547) (lf 1008898681950502936) (lf 10537361547) (lf 10537361547)) (node (lf 5167947781) (lf 954863184077553718) (lf 5167947781) (lf 5167947781)) (node (lf 1153045214564941984) (lf 129752305074196) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3285391)) (node (node (lf 2214797329) (lf 136347495825432) (lf 2214797329) (lf 2214797329)) (node (lf 59929625468997) (lf 9150593986731289870426) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943787) (lf 111063291478076) (lf 16040943787) (lf 16040943787)) (lf 3244363))) (node (node (node (lf 10403029131) (lf 1008913530592428078) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664227982) (lf 1008898681950797864) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007206611) (lf 7674476113383164837896) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781943) (lf 7453376421863937851452) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 7822203192758487072784) (lf 12013723795) (lf 12013723795)) (node (lf 11585104750433446281258) (lf 954863182198259764) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 68725718605909) (lf 134149814779916) (lf 68725718605909) (lf 68725718605909)) (lf 139104664395965)) (node (node (lf 85837127663781805736280084) (lf 116553870114840) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4765294601) (lf 1008919572671742028) (lf 4765294601) (lf 4765294601)) (node (lf 1089999768121016514) (lf 9002857866071852417044) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3391773)) (node (node (lf 30239724216359) (lf 7895990175650529263644) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092566125265038) (lf 1044909887320743944) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211023) (lf 127556637229126) (lf 7584211023) (lf 7584211023)) (lf 3375457)))) (node (node (node (node (lf 872488965) (lf 3309941) (lf 872488965) (lf 872488965)) (node (lf 1333122668064743432) (lf 837755300114546716) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 7583965201) (lf 778308) (lf 7583965201) (lf 7583965201)) (node (lf 16577896691) (lf 9002839868166017318962) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537279629) (lf 1008922877850550356) (lf 10537279629) (lf 10537279629)) (node (lf 64324987412501) (lf 9298167911833444024360) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798001593970114710) (lf 114358336749576) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315186360) (lf 1098992666072973380) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 954848892909928580) (lf 8265069165716397735952) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 68723570860061) (lf 954876376337989684) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890977949) (lf 1098955282677530636) (lf 123709890977949) (lf 123709890977949)) (lf 2105535)) (node (node (lf 8117414157133615939732) (lf 117653516156952) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 99739700883462732043010058) (lf 7896161339924160348238) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911015) (lf 101166478721066) (lf 16040911015) (lf 16040911015)) (lf 3162419))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 11745452171) (lf 954848890426392604) (lf 11745452171) (lf 11745452171)) (node (lf 120410953375891) (lf 127556167467076) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434676557187077582389332) (lf 891813885987291192) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13892706439) (lf 819734300642705424) (lf 13892706439) (lf 13892706439)) (node (lf 135801968418983) (lf 8264979110216524578862) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120868889) (lf 8560136001704948105224) (lf 8120868889) (lf 8120868889)) (node (lf 16846119099) (lf 9003056057440805912656) (lf 16846119099) (lf 16846119099))) (node (node (lf 31337759285257) (lf 954848888546885656) (lf 31337759285257) (lf 31337759285257)) (node (lf 175930450870328) (lf 1117012562409111604) (lf 175930450870328) (lf 175930450870328)) (node (lf 778327) (lf 8707908114877520871436) (lf 778327) (lf 778327)) (lf 1056889)) (node (node (lf 1269911) (lf 1135023662652096536) (lf 1269911) (lf 1269911)) (node (lf 51132458688581) (lf 1008922872280514644) (lf 51132458688581) (lf 51132458688581)) (node (lf 1117020816129425576) (lf 134152364916786) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3473729))) (node (node (node (lf 92918464454791) (lf 116561319460888) (lf 92918464454791) (lf 92918464454791)) (node (lf 1941645) (lf 954855485616848936) (lf 1941645) (lf 1941645)) (node (lf 46734814781461) (lf 1044949469739343952) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982748884) (lf 9002947957855609290808) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 720655664502898824) (lf 7822122127965194256400) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8120639541) (lf 963865985285799982) (lf 8120639541) (lf 8120639541)) (node (lf 120410684874907) (lf 6789068428839538032652) (lf 120410684874907) (lf 120410684874907)) (lf 139105067245757)) (node (node (lf 14698111123) (lf 95661001654296) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821735768159698950) (lf 1008908577555447866) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 942183) (lf 801722102096216084) (lf 942183) (lf 942183)) (lf 3260685)) (node (node (lf 6509830161) (lf 756690504405811228) (lf 6509830161) (lf 6509830161)) (node (lf 1695823) (lf 630578720997998600) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 127555966140476) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490127))) (node (node (node (lf 13624270987) (lf 123158389325876) (lf 13624270987) (lf 13624270987)) (node (lf 32439150206995) (lf 8265069178910537269288) (lf 32439150206995) (lf 32439150206995)) (node (lf 134155184283858) (lf 81372987424776) (lf 134155184283858) (lf 134155184283858)) (node (lf 8121131113) (lf 8117477222917199183932) (lf 8121131113) (lf 8121131113))) (node (node (lf 14161436819) (lf 9297942718657935556624) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648923) (lf 1135007169977434164) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605853) (lf 7674674273965792755724) (lf 68725718605853) (lf 68725718605853)) (lf 9445872513900345000124)) (node (node (lf 86322065875085) (lf 7516618776) (lf 86322065875085) (lf 86322065875085)) (node (lf 581641) (lf 1008922871206674508) (lf 581641) (lf 581641)) (node (lf 7315693637) (lf 945837291111743508) (lf 7315693637) (lf 7315693637)) (lf 3522845)) (node (node (lf 96218610196615) (lf 819740897712701468) (lf 96218610196615) (lf 96218610196615)) (node (lf 53331750412365) (lf 9396019212) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943791) (lf 129755928952906) (lf 16040943791) (lf 16040943791)) (lf 3514795))))) (node (node (node (node (node (lf 1106053) (lf 3244397) (lf 1106053) (lf 1106053)) (node (lf 127005338427527) (lf 963856087936040988) (lf 127005338427527) (lf 127005338427527)) (node (lf 62128917192783) (lf 891794096455729172) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946281) (lf 134154378182736) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1155085) (lf 1008913531397734458) (lf 1155085) (lf 1155085)) (node (lf 133603213598867) (lf 9150539916047970631720) (lf 133603213598867) (lf 133603213598867)) (node (lf 1761367) (lf 7453151213295266594824) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 8707854098070271393852) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 29139004497941) (lf 963849490866274320) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010609527555859234970) (lf 1008908577555300404) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555702301) (lf 7453331359479384997900) (lf 53332555702301) (lf 53332555702301)) (lf 1056879)) (node (node (lf 88521223348365) (lf 963870381587218456) (lf 88521223348365) (lf 88521223348365)) (node (lf 860229) (lf 1008923970718318668) (lf 860229) (lf 860229)) (node (lf 16443613413) (lf 8560181044298291658772) (lf 16443613413) (lf 16443613413)) (lf 3227943))) (node (node (node (lf 9463472261) (lf 3473785) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160359) (lf 963856087936237596) (lf 128105521160359) (lf 128105521160359)) (node (lf 123159329751184) (lf 14764728412) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577880243) (lf 9002857882564526833714) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973575) (lf 1117010368419266646) (lf 1140973575) (lf 1140973575)) (node (lf 11363464596172608782356) (lf 95662612316206) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 794711) (lf 6936804508817045258248) (lf 794711) (lf 794711)) (node (lf 8389615707) (lf 1098999263142838340) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237015) (lf 9150539902853831098384) (lf 1237015) (lf 1237015)) (node (lf 11658900734477227950108) (lf 963886874261880884) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 123709890928797) (lf 7748542315054057996300) (lf 123709890928797) (lf 123709890928797)) (lf 2023615)) (node (node (lf 270351) (lf 138546787221528) (lf 270351) (lf 270351)) (node (lf 120410416439435) (lf 9298113889528636407886) (lf 120410416439435) (lf 120410416439435)) (node (lf 1908841) (lf 120957688315946) (lf 1908841) (lf 1908841)) (lf 3359031))) (node (node (node (lf 13355901063) (lf 107212852920344) (lf 13355901063) (lf 13355901063)) (node (lf 102816082649227) (lf 9298140883638609985564) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206032956583854226) (lf 936857580520210502) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641320661) (lf 1044936275599589432) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10035389073414974177288) (lf 963849490866044944) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653868811560468630) (lf 954858784151928878) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 1062924286098440200) (lf 1794139) (lf 1794139)) (lf 68727329366109)) (node (node (lf 1269787) (lf 1134992876326060056) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 1135043453861691444) (lf 581699) (lf 581699)) (node (lf 1827023) (lf 103364025614356) (lf 1827023) (lf 1827023)) (lf 17249050849)) (node (node (lf 1564823) (lf 1135024762163740696) (lf 1564823) (lf 1564823)) (node (lf 59928551710733) (lf 8265123247394833252438) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742763) (lf 115461069619256) (lf 7315742763) (lf 7315742763)) (lf 3227973))) (node (node (node (lf 92368641532038) (lf 136352529055768) (lf 92368641532038) (lf 92368641532038)) (node (lf 1360147563759878158) (lf 1134999473396023336) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 7852433477) (lf 1062977062656868447) (lf 7852433477) (lf 7852433477)) (node (lf 16712130803) (lf 891816085010546748) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422724115) (lf 8043537100045640073232) (lf 3422724115) (lf 3422724115)) (node (lf 136901614297257) (lf 9150593962542034059310) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956382669815962) (lf 101164465455116) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304224719069)) (node (node (lf 1286173) (lf 95665028186136) (lf 1286173) (lf 1286173)) (node (lf 963883583311200390) (lf 9150539925943575281722) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1876163) (lf 7748461254658811691028) (lf 1876163) (lf 1876163)) (lf 3490065)) (node (node (lf 319523) (lf 756690506821730332) (lf 319523) (lf 319523)) (node (lf 114912858300559) (lf 105012487815176) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429788191944845590604) (lf 13959299140) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3391835)))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 1138823) (lf 1138823)) (node (lf 1035927981128999046) (lf 1134992876326256668) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7583965261) (lf 12819152934) (lf 7583965261) (lf 7583965261)) (node (lf 13577312605488510992464) (lf 134155183489116) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9887797105876965343236) (lf 123158389325900) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 133053390676114) (lf 9298122875837170237480) (lf 133053390676114) (lf 133053390676114)) (node (lf 118211661586583) (lf 9002677715489687502856) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283577) (lf 936859778536783940) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 46732801187861) (lf 7822239221555506102288) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227823600260169882) (lf 113254932774964) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556701) (lf 891789696731480076) (lf 68725718556701) (lf 68725718556701)) (lf 1007711)) (node (node (lf 121506840682637) (lf 1116992771199516696) (lf 121506840682637) (lf 121506840682637)) (node (lf 663561) (lf 119854284357708) (lf 663561) (lf 663561)) (node (lf 7047274535) (lf 8707809040083765051412) (lf 7047274535) (lf 7047274535)) (lf 3244331))) (node (node (node (lf 1155205) (lf 3375485) (lf 1155205) (lf 1155205)) (node (lf 15637749897) (lf 1116978477548535836) (lf 15637749897) (lf 15637749897)) (node (lf 102158438020456222141603906) (lf 101161445654584) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9224480056519836713138) (lf 7453331383668640809016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956875) (lf 1117015865977405536) (lf 9731956875) (lf 9731956875)) (node (lf 11437512781245968695318) (lf 1116988373152989230) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 712729) (lf 7674674271766769500168) (lf 712729) (lf 712729)) (node (lf 16980599019) (lf 8560226109981379395658) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159251) (lf 1134986279256981520) (lf 12282159251) (lf 12282159251)) (node (lf 16980091037) (lf 1117009263874179124) (lf 16980091037) (lf 16980091037)) (node (lf 1008927827197329564) (lf 9002920912068589207564) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 2105473)) (node (node (lf 188431) (lf 113257214492696) (lf 188431) (lf 188431)) (node (lf 981897982089117834) (lf 9150593980134220103758) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584161833) (lf 101167015591986) (lf 7584161833) (lf 7584161833)) (lf 3359035))) (node (node (node (lf 22541129293831) (lf 13086654488) (lf 22541129293831) (lf 22541129293831)) (node (lf 1400973) (lf 783718699239850024) (lf 1400973) (lf 1400973)) (node (lf 5704933445) (lf 1044943972181205062) (lf 5704933445) (lf 5704933445)) (node (lf 136905641205973) (lf 8707755016679445807160) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 79724190736521) (lf 1116971880478343184) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524279136309) (lf 1135002771931103278) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733439179) (lf 8117477194329896861704) (lf 121510733439179) (lf 121510733439179)) (lf 114852675792889672658419804)) (node (node (lf 3959644171) (lf 954855485616750616) (lf 3959644171) (lf 3959644171)) (node (lf 1663171) (lf 100063074943030) (lf 1663171) (lf 1663171)) (node (lf 123709890896033) (lf 115458653700116) (lf 123709890896033) (lf 123709890896033)) (lf 3187075)) (node (node (lf 2214830097) (lf 123152819290136) (lf 2214830097) (lf 2214830097)) (node (lf 59929625501773) (lf 9298167937122211463254) (lf 59929625501773) (lf 59929625501773)) (node (lf 15906726091) (lf 134152767569976) (lf 15906726091) (lf 15906726091)) (lf 3211591))) (node (node (node (lf 5033271307) (lf 963877533110681628) (lf 5033271307) (lf 5033271307)) (node (lf 855780147877691534) (lf 927833887450169384) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995510293) (lf 6789032397843495747592) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880279) (lf 990895278289092668) (lf 16577880279) (lf 16577880279))) (node (node (lf 10403094675) (lf 9297915697060171284496) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 9298276001523035996206) (lf 1531963) (lf 1531963)) (node (lf 68725987057755) (lf 114358605185036) (lf 68725987057755) (lf 68725987057755)) (lf 141304224522429)) (node (node (lf 51131384569869) (lf 102258474123288) (lf 51131384569869) (lf 51131384569869)) (node (lf 5436399685) (lf 954876376337989708) (lf 5436399685) (lf 5436399685)) (node (lf 1990891) (lf 7305757411287486660628) (lf 1990891) (lf 1990891)) (lf 3424537)) (node (node (lf 1876137) (lf 6862972507520915324956) (lf 1876137) (lf 1876137)) (node (lf 131405532717255) (lf 909801897895477256) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 15838576708) (lf 1957999) (lf 1957999)) (lf 3277149)))) (node (node (node (node (lf 1597579) (lf 3539313) (lf 1597579) (lf 1597579)) (node (lf 57728185999399) (lf 7822257242551085383708) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843418129) (lf 11946156082) (lf 62127843418129) (lf 62127843418129)) (node (lf 7852679251) (lf 6936804531906789441586) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537246859) (lf 963886881576763476) (lf 10537246859) (lf 10537246859)) (node (lf 64325255864371) (lf 9298140890235679752232) (lf 64325255864371) (lf 64325255864371)) (node (lf 999917328870719638) (lf 103363220307976) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445854497302812360888) (lf 1062960569982206020) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 117108525670547) (lf 1008885487811264528) (lf 117108525670547) (lf 117108525670547)) (node (lf 8389107771) (lf 7516815412) (lf 8389107771) (lf 8389107771)) (node (lf 105181121531399715726983196) (lf 990868890010025996) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 2105595)) (node (node (lf 121508719730829) (lf 1135009369000722456) (lf 121508719730829) (lf 121508719730829)) (node (lf 50033081294923) (lf 1135030259721961548) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257863) (lf 9003074038853966594068) (lf 15638257863) (lf 15638257863)) (lf 3408175))) (node (node (node (lf 4765048839) (lf 3506557) (lf 4765048839) (lf 4765048839)) (node (lf 10994736874783047434250) (lf 7896161312436369653788) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 118211795902611) (lf 111057050353732) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528305913909) (lf 8560136028093227171896) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11745222795) (lf 756683904919994384) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669491) (lf 837765193303277614) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510256153) (lf 846751501300236296) (lf 6510256153) (lf 6510256153)) (node (lf 16846315707) (lf 8707854105766852788298) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 819740897712504856) (lf 14429905047) (lf 14429905047)) (node (lf 1564847) (lf 117655261069364) (lf 1564847) (lf 1564847)) (node (lf 1135030266232471708) (lf 8707809035685718540300) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 1056893)) (node (node (lf 1319063) (lf 1008922871206674456) (lf 1319063) (lf 1319063)) (node (lf 44535388921925) (lf 8265123246295321624660) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355080093924) (lf 115460666966066) (lf 136355080093924) (lf 136355080093924)) (lf 3375425))) (node (node (node (lf 1677860873) (lf 5100822552) (lf 1677860873) (lf 1677860873)) (node (lf 15906201741) (lf 9297942731852075089960) (lf 15906201741) (lf 15906201741)) (node (lf 64327672045651) (lf 1044946177043005514) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982863572) (lf 8117504242315940200504) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 114908697043081) (lf 702640710196887568) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524279136281) (lf 954858786031042606) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733373595) (lf 8707854069482969071624) (lf 121510733373595) (lf 121510733373595)) (lf 114852675792886373586534460)) (node (node (lf 12550643867) (lf 92366493253656) (lf 12550643867) (lf 12550643867)) (node (lf 97926681115943859833552900) (lf 9150539923744552026166) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9445746397716005126304) (lf 134150351650836) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3293443)) (node (node (lf 270361) (lf 138546787516440) (lf 270361) (lf 270361)) (node (lf 51132458639373) (lf 9298167939321234718810) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846250187) (lf 114361826410556) (lf 16846250187) (lf 16846250187)) (lf 3260747))) (node (node (node (lf 11476770955) (lf 116553870114851) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 92366493548584) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330785941) (lf 8117197971152999383048) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577650871) (lf 8560181066288524214332) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 8264925050528321617936) (lf 14161207443) (lf 14161207443)) (node (lf 11585104750433446281242) (lf 1008906378532012084) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 51133398294557) (lf 6936804511016068513804) (lf 51133398294557) (lf 51133398294557)) (lf 139104127525053)) (node (node (lf 85837127663781805736280076) (lf 117653515960344) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 663623) (lf 113257214492748) (lf 663623) (lf 663623)) (node (lf 7315726437) (lf 891794094777991188) (lf 7315726437) (lf 7315726437)) (lf 3440925)) (node (node (lf 88859811084653856798556166) (lf 8043564128240474112028) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092016033906830) (lf 1044957718224109576) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 114362765934666) (lf 7584210991) (lf 7584210991)) (lf 3408225)))) (node (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 12416524455) (lf 9150422815860589019164) (lf 12416524455) (lf 12416524455)) (node (lf 62128917192721) (lf 1826884) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846332147) (lf 7305757427780161077298) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537246853) (lf 1117009268907638868) (lf 10537246853) (lf 10537246853)) (node (lf 33538930286613) (lf 1116985074618597416) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510272597) (lf 120955406614536) (lf 6510272597) (lf 6510272597)) (node (lf 1153058410180968632) (lf 990907372917112900) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 116558702747794) (lf 927820695592353808) (lf 116558702747794) (lf 116558702747794)) (node (lf 4094074909) (lf 963883575726948404) (lf 4094074909) (lf 4094074909)) (node (lf 139103053766869) (lf 7453376395475658784780) (lf 139103053766869) (lf 139103053766869)) (lf 2056439)) (node (node (lf 8117414157133615939724) (lf 119852807847960) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 99740291179273090748661770) (lf 8043735292514105196622) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781959) (lf 103365502009386) (lf 16577781959) (lf 16577781959)) (lf 3227955))) (node (node (node (lf 13355786375) (lf 3473791) (lf 13355786375) (lf 13355786375)) (node (lf 15772016811) (lf 9150539909450900865052) (lf 15772016811) (lf 15772016811)) (node (lf 133605361344659) (lf 127550328922180) (lf 133605361344659) (lf 133605361344659)) (node (lf 112434676557187077582258228) (lf 909828284765208632) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 13892968591) (lf 837748699420622864) (lf 13892968591) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 837765195719196718) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 991329) (lf 891787497708224520) (lf 991329) (lf 991329)) (node (lf 9298289549712696230074) (lf 9003074071839315427408) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1677893641) (lf 963856087935844376) (lf 1677893641) (lf 1677893641)) (node (lf 1441222253529727008) (lf 123152819290164) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 778319) (lf 9003074034455920082956) (lf 778319) (lf 778319)) (lf 8657969249)) (node (node (lf 1269903) (lf 981902372551442456) (lf 1269903) (lf 1269903)) (node (lf 59928551710789) (lf 9150593983432754987092) (lf 59928551710789) (lf 59928551710789)) (node (lf 136355080093864) (lf 103366441533496) (lf 136355080093864) (lf 136355080093864)) (lf 3506497))) (node (node (node (lf 92918464454789) (lf 117660831105048) (lf 92918464454789) (lf 92918464454789)) (node (lf 15906349197) (lf 963862685005807656) (lf 15906349197) (lf 15906349197)) (node (lf 64327135158293) (lf 1044950569250971730) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 8117513249515194957880) (lf 2023543) (lf 2023543))) (node (node (lf 936828446616682632) (lf 9297861653864642740240) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 66524279119897) (lf 9150548926545760272430) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029675210) (lf 666609715228344332) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 139105067180253)) (node (node (lf 12550627467) (lf 837765192095219736) (lf 12550627467) (lf 12550627467)) (node (lf 127008023109831) (lf 1135009369000869946) (lf 127008023109831) (lf 127008023109831)) (node (lf 106994141370981130044981282) (lf 8560090972305744085012) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293453)) (node (node (lf 794657) (lf 7822176177757792567324) (lf 794657) (lf 794657)) (node (lf 100949364644900102929465358) (lf 666607518017028104) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 129754989428796) (lf 1941613) (lf 1941613)) (lf 3539279))) (node (node (node (lf 11476885643) (lf 136352529055796) (lf 11476885643) (lf 11476885643)) (node (lf 92487031319405306755432466) (lf 9150512894450206359592) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 120960574963860) (lf 6567707497755597504520) (lf 120960574963860) (lf 120960574963860)) (node (lf 66528306077753) (lf 8707773033276978577468) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7748434236364146507923) (lf 819734300642934800) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001394393267) (lf 102259682132020) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555767885) (lf 8117396131735627300876) (lf 53332555767885) (lf 53332555767885)) (lf 9445872513899808129212)) (node (node (lf 103914386186389) (lf 136347495333912) (lf 103914386186389) (lf 103914386186389)) (node (lf 7047012361) (lf 116555749425228) (lf 7047012361) (lf 7047012361)) (node (lf 7852564549) (lf 990873288056537108) (lf 7852564549) (lf 7852564549)) (lf 3359007)) (node (node (lf 127005338443943) (lf 837755296490618908) (lf 127005338443943) (lf 127005338443943)) (node (lf 62127843434573) (lf 76972189843468) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 134153975529546) (lf 16040911055) (lf 16040911055)) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p28437 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x137e2a184de876b0d3c1da43af869e0eba1d6c34f07590fc62a383f087eb151c1fa42c1866a0b02162c33505890b1e19a82c688830d44220430f86660c3a184c33306110c1e199830688930d44224444386a2110a1b5c34d06d512762a2849c8937151424d44998a8a126215fc335057d0b0e19a82c286db0d341b64369869a0da21b2c34d06c90d9e1a6836687630d3c1d843b3869e0eca223c351088d12562a28494892f151424b45558a821552273c54309cd138e2a184e289c3150c27044e58a8613922a9c5410aa515462a085508aaf15042ab4f9d869a3e727dbc58b1e913c1e2a28f069e1b0cd47864fb5811a2c627d9c5830ca91dbe412876e9f6303cc0914faf8b0616e47d6c56b0ca91e2641287888f5720943d54fab84760c1a7d4c05519293e9e0ab81989f4b08241058fa3800e15840f84fa182c2047a7cfc72d04da072a7cec0490b460db27cdc0bb016e006a7ccc5250aa93e5e6a88ddb02d233c238ec15f0e393e56228846b08ce35f2222c35108893e4e0e88315029205d27c8c45f1d3d1df63e1877c885b0544355842d09953e3e35983089f1b12f425a84a31381208e41288229f1716642dc4d2f877e0f64697445d9b263a9c22e8ec09f131c6438f86f8888b18b42224f8786a212027c2c155012e06627c1cdf11aae1174705444581fa11127c0c34f0bb615d2185c33306150186015803d00c11e4e3da87929eff03cc2234f7d9ef600f41074f7b8b4216743964b67947e0c545b34f7986a203cc2224f778d660c2a7bac35108893bee2cc820a8f2b184c77d87949ee702a4134430d86660c327b8c3330d660c327b7c157033d3db639886350da53dae0f0809d01c109d619b82749ecf09c469dc6010bfa15d2694c1e900da08e266ec143027e337268bcd291ece345c1df8d3a9ecf34a47b383bd1a353da610f82c304213d9e1e18d299a5a34a41ea8d109ecb351409f8c9495f7263c7b282d305ca2bea7b2c98f12fe0b544b64f638062046a7b0c71f0e2e1a727afc7330da53d76199861f0c460c3a752c3c507823a927adc0230f0d3b9e199861f0c460c22400c1e900e208e23c7c6570c4211fa3c3c57d06ad1db62c586548ecb1fcc3b6466387aa0f5c63d458f8ad215ac35f42778b463b9a0fcc10f02e904ae39187210e3e081416381c504ed00ce20f81dd0e7e14e42fb80a905de1fd43fc883d10261dfc3ca883b0eca20447ac82690192032c3088613046a163c019806d003a171c2bb82390f221e3c3f9881f0eae20043c380050abe07e4095866303661c540a386a106193d662fb80a904cd3d5e39986a70bc613e436a86111eab20c4419880e9ea71cdc19f4f518a721cfc20f854a8e07027404b87030082006a7a7c57b0d92179a7a6cf310e8a1cb2758c1e51d613d2e34586930e591e76038823681cb20ac3ce40df81ca06e406f4f49806207c27a3c0fd08913d1624f84ab13353d0e1a68043017e0db2142c01b1dda0a141614f4180f20eba79fc15902aa0eba79ec83d0f293cee41987749e631abc35685749d6302cc0714e9b8ba61812747c079076134ce70283bf1bed34966928e9b1e623a3a692cd2507820efc6994d259d620f646924f398b061a442dc4f37835a032279ac6b10a461bfa799c14b09993cc61e383bf1a253cbe2fb861287e7151c05f83f29e5b01e41d94f2b8d6a10e42714f298a460cbc3804cd5998633541ec8c749e4f14e40ef8f230a963c963df87fb8ffa1fea791c1df06853c860168efd00353c7e355815105ed3c760f8803109093c6e32686fc9e3318b407e828c834718742ba86690cb106860d081b503453c5e03f856d0ad2092c0ad801a8d3f00b408d469b8d3e1c6434d4f158d8e11c43204f138bce3c463e38807903e201a787c6c90c813c3633b813705851f463e8882b0f893c2e007800900c53c262bf802508e60d5a783c677026e12623b5c80b0ed50496343868d0e59047e35884e280d30494005811e80cf01a400380668ab315042ac4f01869e3c02782c599044e0ae615c8045041d3c0e77e811a9e03176c04183b09dff15d4302861f0e593bf607780ed03950fce30183f284e70cdc1394ecd8a8e180c1fb470382fa061c04b81cb01da3b32380c7010e2e1c0a766c0a1003605f40c38ecc9def151c1f9478b9dee1e2a77dc83d10191f3641587d08e9f1d3c3e64ef990561e2a3f1c5c71df11f3e1e18dea8eab1d543f147518ea21f3a77cc8050bcd3bde4158804905b1ccc3094785905a1e12137c33704dd1e7e3cf881f0f1d3bd60668ef38ff23bc640987648133078404c819a9ddf04c409a801a9ddb04cc097801a9dd71ac40ac84e29dd302a40654ee78092083a772c7af107a20ba771c0f10519197602e805f0035195e32e85650cad263e16e82cb05b6263a770c4b7096a127c4e24edf889a11847214edd81e23b6e311828c9db306dc0de819e9d0b3a1472283c11ca53a161e283d71c7d38c64d28b9509562e2a715ce2b1caa0f6471f4e2b878e0f047244e2187b239a270dce211c56386c14d8e5c9c570a841498e2a9c43388471882971d093b5e15982ea9dab15ac14182108e3b1c7438b824106193b4e6ef86091bb9247648e8ed1881e10642028b74923b24745c9841b12312476206841107f62472767c0411d9b01140e54ecb805a048a764c44f08c23632763c1df067d) (ReplayFast.packedGroup 6 0x1bec11a82170a4a3b9c53281ef0cb140de05480c8a06b1fe44088ef10fea3cf405485f71e5e3dcc10c80caa0671bfc3588b3ca06308ec817cfff205b1c84186502b8d520be2811c737203b0d0436a855790161ee22a0cb431632103c2ab901d03c615047f1c7470a5215522a0cb430e822c641888b470bc615047f186108a832d0c2a0890b203a155c2fa8b250842185605a8f6a8a83155c197897f00ae155c80e81db06222d0c7eb87bb0f7e1d9c58c8b470bc61ef440887330c2217d459287b910161c3436a84e90a162cbc27c8b3d02b215042fb8aaf066e02fc0f181cb12fe049c3b7861510fe0334043819b020204648118144a053015c065501d9686155c5a08419065e2d1c5a08b190a0a077c80e48398d6620e2813c7411ff920e61ef8395072e2cf428d8838a03706b48034fdb9e7a1d8a78ac51b0aa93ba6355839709992ce611f85dc8aaf406c7ed8b4116721d1c0f28ee90aae3c544bf4ff980be026c06f4ee9a0363f6c5a08b390e8e07947748ff8a04b02cc8124ff99fb62d0480d8421164a2c645068b390e8e07941958b0b12fe3fe42aa502583da408e1648afb03f609bc13a823d0e4a408677682c49ff30524292851b165e2cf408483970d563e4c7fc84cc9fb72d0c20c8fdb1419407e05683e0a03b0c447e6501b9686283459c832b161605240e8831112163f743df877b20361d1c80e8a0d1ed2154280ec4e91f6a05da7b4cfdd0f7e1d9c0e88f6900ae25fa80dcb43141a242c5a0841f1fb73f6c58c50198d7a139a80bd0111681405604d80950035404e27384e5086614da808c4c112fd403e20f8fcc9f9717d47e5500d81560f841bf8612a01702a48035009805a0282803c3411dd60322802c6b702b60a1c18750038bee3ff2800c0b31fff08ec1394b3996722d0a77ac25f1c092ce658c8b470bc61ccc506851116720c447ee8ffd0f721c3477a4ffd9fba3fee7e186109ff31f943b9483982c613923bec77d10713fde0a886ab05f13fd60a884cc9e6f3cdc0bb4ff386a6379a7f8c59904193fbe77583409fdb078c29485569fd705642724fe98b460daa7f3c14b09fa3f9635384cc8c2b18545a18b191fca2d04209874b1fb60cbc5064fe594ca2d0c30a8b190e8e2d1c2f18311167216bc3078fe3902e1f047eb8fe183ae25fa59ccb43081e2c62407c5f516491c1e0b186bd09c918561888b19101e18545068b391fa62d0230aca65168616bc58c840f06221d047ee87b70f7a1ebc4088f2f0c262abc38685ef0bea2c9419580bf1616052417c823504e5183e30a87070c1d203e5328b430b5e2c642078b470e66178c30a88150ff6203c5a0850503be07da407cb1914ca2d0c20785af168e178c3998615101e202c40b87c11fc228340f1873306220ca458586a91dd21b527f0cb4306223f727efc1d303ed3f760e88fd69fb70c447ecc1d30a0e3f327ebc74106813bae3b387be9673077c2068fcd0966129c2768b2f16722cf42a284331dd53f5605982729fa714a47dd4fd18e860d027e7c02b03e13f363a183411e4b3c940fb4fcb81560f7a7e4c8110c253f1e2838b189f8b0f2c675435b8bea0d6c1f04fc38f82205a7e0c1e50aa93efe01588409e2b149478a4fbd83ca15623b8c7710f7d3eee0f185549f7307cc1634fab805601927b4c3f91ed13e86139860316493e7e1fc842116862c942d785f50c253e660fb87fb10293e563ed87629f07180c1394f699f6a03327b3c5f904d13d6e7ca8f829e6732642338ca49e37032c3b486128eab1d543e44f1589762cba77ac80b0da93ba627485549d4b00c4420c58503e120fe0ac8b3c907b00e401d81ca9077107c77a8f509067032430887698ed2205a418c0ab019520ae07e862d051d209640586d680670ccc0194703805a1c0a40fc3371f3d206e7b4820c850b0cd41424813866e3d9a3fec57b1e291fce1998faa8fd315047cc442d8a7610b23e1c3c71d491e761ec8f5a8f0f0d143c3454b8b921e72217c53b1e650e8e3a28f1a847307a411c423783d208da1cfc34907450d760ed8ee883ef14e42a541e783ce07da13fc349073d07ae0f5827e86af0d141ab4347868e0d721a5c34b085d133629d84cc87bf14fc1ef47c18f861f023cdc7c30f351da63e187688ef71ff43bd47dd8ffa1f723dac7fd0fd11d9e3fe87668ee31ff43b847618f6a1d82002c7f300091fc63f987f08ebf1fcc3af4811902620423d2c8250f49202e41988308fcf20cc3f347b190661ec23d1c8330f451e0641e87808eaf20f43ab47e5907a1f923edc83d0fb51ebe41e87ae8f4f20f43d348039016206a3f7c80b0fdd1fb640f87ec8fab207c3ea475b903e1d6a3a6c82b0e991f8641587e08e2b20fc38a478390821c523c0c83b0e29157e401855e83671e0c0d9477f8f0206ca3abc77f036500163ab80048ea71d4c002474d8e9a00123bac1d30a72152c3fb88330eea05240ba88310d521b4c3fa883d0f5e0a7417b44cb8a76132a1f0c53f07c10e761a4839c87430d241d0439b86920e6a218c34b08613b262348ec88a87150c7d04f8f86663e3a08fc543023d018611080609eef0ccc7bb4f7f86a23dfa7a8c1dd1ea13c8e3a18f22900317244004f3f869e3cfa7a0c34f1e813d1e3168f469e5b0d3c7964f09868a3c22747c34f1d1d3cae2a18f2a9dd7148c7754271866e09c21fbc54707ed)) (q (ReplayFast.packedGroup 6 0x16fe2df85610b813cde0e787670ef63cda818cef3019106ce0d980c8a04b10cc24c4ffd9ffa05741444f838c063e0a7fecf191ffa0a2a80bc107039a05d2808c6a70da93ff631584e29fe700a40314fed825e0afa7f1c153022e066a7f0c27b1e3d3f4e13d82f69f9b03c41444fc7826e126a7dacf9b04e93e7e2558bc89f0702fc13a4f6f82ae06726fbc665055d34ce008811a968f1df40bb4b438bee07cc7b94b41841a0b123bac5090ee92cf611e8272965f07ec138826f0e4a07141624b2588663c1a58cc23b0f9702fc7c147618ec21f2a002c0050f212c2e02681f30b4e08ca103c20716852abe35d824306192996199904e941b00a441e801a90ff167c1b542079632103c103483982b214740cf454183be3f3210ac0f10241081e103883903c208542a0887f013a3dac06f81bf015e02c40cc80290036045c5978b19042a3fca4bfcd331bcd20e61038839042a40445a0890b83ca1d1c2ac483f8ac615bc32c4839941a20e45a34529848214a241cc2150a820c8c6eb47f78fce1fda419c341102b05dc3fcc77b0f7d1fd605580c88fe73b9c1ccc58b0cb1081e4858399042a150443f8dd70fea027c58c82071682078c40a8b47062e2c2c3fc8aaf0fe640c428e80bf167a2c947a083971bed1fe610a8815168e1cdc04381db1686095e2f1903c840f1fd458c8097013e021c0ed821510fe1d0c82d8e010a0a13fc2768b4716862cbc59e8159023e3cac21d801b0ff2381481e85eb0bd2095c5578575040e204a3fcce0107aa379a3fac2150fea2d043fc88158e8e3fb23fcc1e3042a15046eb887f168e1cdc18b8b0b02ae41747b78aaf0a4e195c70386c9042a38142a08b430bee18444068f3d1eb208d418685890d7617b23fac21519de15046eb887f0ff22abc7f18b0b062e2d1c5a18b190fea0f5c6f347f5842a38047a885230fea2cf43f286ab02a23ba42668b25072a0fca3fcc21519de076c4bf8b428733283448581db042a15046eb8323062a2d1c5858839010e1fe4557823b1b4a3dc40df816302be09cc59e85ef0bfa180c5a183b5164a1d046fb80ab073220041cb80c910663be43b38805102a179c2bb86128ff3242c5068839010e076c81b8ef10ff220fc5a09039168520fe3a18fc703ed20e610a8a0d1f6a33ba294c2810035085e2c285bc842b3f8410a8217155e02cc80b8b1903ca2d0c2a08529141a0274818905e8f371d1c7e94529842e2abc5a18741042a405c58c8421164a15042948a650b5e3e7c40b87c11fae3e5418a8b471616400411d86011ee216fc0b1815f167a0ebc1cb8dfa8a53085c5578b430e82085480b8421164a17d458c81e50a8214a43cd86111ffa205418a83230ef62c2c5a3903b047613ec7b8816316791e6e3a08b1910fe177c2f18b470e8e1e6c81d8f3b0f7240941a1479b8a8213a427d90328a5302cc3a0854110fe409406e83430f7a204430885df04c208ec1158b0b062a36fa10bcb430e82085480b8b1908422c940f28541015a1e6c10b8a0d013a14a47b78b0b20d220fc5a347df82a6055432e479b815a17d43df87bd0fba20448354217842a405c2108b25015a2d0c3a085f516323f741a18f95062a2d1c58588390fbe1f6c3cd880d042d40ee059854110fe021c81d8b0b200208ec390826f061a07f40ad9014a0570524815426982a6055400d42178c22184c2ef85a7059215041338269046a07cc10b826114ca035c119502b863a40aa835c3e106f6184a834c1e31f41419e15d828c83673bc40d945298bee14742948b3d168e414c2f187db101a1842832c5af00b23c6a831c153022e0672830c7190e3e1bfa820c5e710131d844044fe3a06206e482e4f698e8e1acc37f47f382ae1fcc818819d01e23e6a407ccf119d60ef4676421588563da448581e31686076c10a9061101e3f8a7d0c7470aa9203e3a081db0a82410458c85e3101e40c45858317200e377c05582571f41203e05180bf101e20ca820c54110fe33a482e9040a0c3242c0ed8215168615042158f6903c621fc0438b1920ba417e5858fe3107f1d042a085e30d520c5c80e84e909f220fa82ec1570fe640c40cc80f100623e6a82dc74310fe13a40c2818f03ee3c9c3fc8ef1019240dc05180ab155e2c9419b854703963bb457d4f8b8b0a088c7c5505984463eda82bc3c11bdd4156337872ca0a70e5c828c5f907bd413e35b830b209b189c396504b8bf2099a818c157206108565a18aaf08561d047b481e31216085481e8b190bc63f8a10acf69155e10ac0f18087042a3f8e7f18b46a09341241eb83c51bc941266f583c11bf1411e2ec824a842b2d0c2a087410bee242c0548f690d822c642f18611102a203440b87671e7a1f040658f591ee60d041a18215046a0c5c5328261161607bc0ab90458bda410e35d830ca0830c5c585497f810e1cfc2fb80a90a8241047ac823504c2177c3088815102e1d9c3e0897ea0831e6479e87670f6e25fe0658f23028625fa41fc83f033d40fe358851b0dfd40f605485f710653da680b8b19141a242c7b48b42a077052418a81769f2b0c8c39b83409ed33da40469039155e15040e7831506462c2c5a3823b1ee206fc7ff85ef0c062c9405588391f2a032281cc5410e82073c05485f7201640dc419831506461d8c77887670bbe2c2c5a38f3d0f7a205435987471eb23dcc1a186130dfe) (ReplayFast.packedGroup 6 0x3e345e6503183ba40c2896c0232275420e011912ca0a713c48414ee9815a414a0a8c1511dd10d6e202835aa01f07748074f0f88ea3c3a8b9c13322e53e560e88f949073078c41c479d8e8e1fa21a2c3450f39152e0f4854a9d8f1d0c76350c388f2430a8c8c4cf076543e601890f882473bf40914fc78cee3f1a8c7c5930b2a1cb28c3c521230d463633082aea31716141195189865208ec8245187886646028c2c14108d225d28c1c015001603640c780a0a3030564271517f83c6154a8bec56d0ace16da8bdc04706cd45e60de81b7033545de2e585810ae945d62cd836892571cac3928545026a126c48cc0430395245e48b841b0832103448c4917a2ea24ac2078916a2eb10742088b92a2e708041625171a2e22f0425d89d2a2e312cc26089bca2df078405881ca9f7f08bc7df516da09a0a3a8b5c547016a072a8b4c34d0b463cc242fc85f0ae941fe0e881db03ae22d283ec67b20fa41fa877c67b21dd39f68b483d5077e39f28b4ce6f078639a28b3c945021a28fa770c313062a2822503c313062a281a5e6cee113a23b842528bcca2cb09ec15551638bb6020c29183b2a01b17d405587bf0f7a1d9c3ee8811201a032a8b0c5fb0ae940c6054841f20623d42793c7431e4d457e055840b0bea0f828aec71b0e421be28adc7450d2945663108448a2af188c32a5119a23228ea8aac10714c1454e2c5821f03e145465d18bbd081224928a7c22b00c919fe151867ea17b088485e44c988aa0ef42645121a29e44844bd514f8952130c4bb514d85660a2a41dc1dd1075452e146830e8c7b1b1c31e51498c6e2f128a3c0150245451600a811aa28703c408d4bf797ee0e1c60f5141807a019289fc623227b03c41474c5184563f3a3b0d0d70ec21e1a620c6f10a652fde5fb8c408fab1d4c3ea910497ef2fdc1b88c50a2770f041ab51398ade112289bc6c10ca944d6311828e97ef15142a3838906ce00fc5fb513387fa101c4d151319332104c4d7512f8aae1b42896c3d706ad44ae0788329051d412e056904aa2533f241a151278ec24442892c74106793f267e487bca247155c369512189622cd288fc0f11ec53d1e1a88f46a23b16247e7511b8b9e0eb280dc03f06cd20ce2888417011a073c3998323203620ca88cca4109de28e2824c6bd02c60c3280ec7370d4e40722f2c5c50afa1792407d049101d3fa60248fe883cf00dc0f3476b8b2e0da23aec76b0eb913262648b7aa22f173c1d851159336130c5be51138bb60eca888c06f078e023a887c52d02b214da886c52d0a6e442e0ac84e6a2133c1c146510580de1714882510788420da2882c3c704fd41d633b9074a207158c2b083e306d2440600783b0a1ff09040af8306a1fb133c7bf50e9898a292a872c1d1106543362c3865a8007000c0f54f0f8b0e4332414c7c110511ece07287b29df71cf41a14c4d804e439261ec00b002a02822f2c3571e221792619c5810b6d303e2e385e7063a20025f9c45f0c2e3c3a3c8c55508511d7e3c8875f21ad2fae3108f7497cf303c19a833717ce088c77d4be7981e43a487e8bf317d62fcc87e90e917cd2fae1b9838b17d52fce61e90e9189a43f41ba8bf297cf30cc1bf8be6a1fb088485c477f8f561dfa87dc5690bd943e60ca811ca183133c2204a59a182296233fc67f040d43de2b78654a1eb001c0088120a1e7048c197865aa1e301dc12550738bb6020c1254487890e2e1c839899ca1df121c4ce84c3170d38c62e4827e96a326941698b50890f121c71884a909622682876c5690761272e4e584ed13a143ae18a8540a1d30cd419b90e78b46012410850e580c6438e00780a0a1c3133c79650df807e0daa1d0c0710b920e8286ec5cf0bd9436e311828aa1b30c5458650d780da024286ac015024134a62e38d28a1a7160c32c50d183263b2a867c6f10cad433631086f10cb527fe4ff8317141d432e2cb836aa1931a0410350c788f243160798120a18718847bf50c185a20b4c4a450bf866a0ba285ec02b2177162c0f850b9866a0cdc01e8208a16f17dc30850b586423d4a859c7a70f6d42c63a0900783b6401a826c62b209942be35486d4967b006c7cd8b3ca15b02340e78176a15719243288d3aa15309cc13a823f03fe15d2853c5f7083a184a852c5d10bd941460569050a14706b426650a18ff61ed40fb81a50999427e0b186bd09c542763a2909b8c9a1a6284cc7490d31425e05780b10035425629390938e923eea848ceeb0685423e35482f6a11b19d4163508b8e6a13bc0fb50898e9210942ac508783ba10243fa412d8cca04b415850859dde126a790c0771e41420e27e84f71781420683e89d120ff12b44e0507d895e13145e6507b897e12cc4dd5079898212fc4a250778b562a8a75bc4c11d6d41d609b849c9d6f12fc25389c482a7054c0cc4e939a2e1f0c74983d91d6d41ce2618e30a0e303ec07b81caa0df12a449f506d8a0a141c2768a46928f251c28285091275251e4d38507128d41ae1fb8422a0d3141428384ff1481419e35384f51ebd41760eb905ca0bf078c2938552a0bb0c8439b82db067d416e39b86a709f24072827c15706193b5676a9066a077180c05f83f49bef04b46fb4ff585f23fd41a0503985f23fd63d887b89fa3077c7e846ab8d563fd281bc1571eed40ce311865883f3052c27b81f88b83073c399808d04ad))) (q (q (ReplayFast.packedGroup 6 0xde61dc83cb1bc90dbe95b83791bda0dbc6fa52b79bce37cc1b98e029f931d047e48fdca56b13c45bd52b382924392917cb95245e2682958d07108854abe2d58612a4171c942cd921524b936366c6845b1afd2efe83d8bbf241626da956c74106854aae16a82e513054aa63a0861086f30de41c18de2a54f1d0430652a59f863f5a951c1df03ae07444a052a181fa12023bec6a902921df294fc3f91f791df63be86d4a53b0d4400680192537046c23f529981e618ba94bd0250a6520961908825244d4a562c39156a5270f047285291865e3cd2749c5d307ca0eb20d5d18d03560bda68bc51f0df11f0e68b8e930f860f6c1eb8e96a51f14747dd48258a222092815c82b20e93b96772902aa51b06dc2aa528b8a4a1bf2944c51d1fd54a1e7168e39077e38ba92bc10724ad4a1612c9283849e41220bdc1cd020e0c94288817b20b94a0629286fe9cbb396433e8e5ca4ff172c2f6527d8e421c6c12e82590df549ee2f585749e4b1d0c7925279987a1a7a93bc0fd088d49d628d86f88b23164416d82dd119d164610382e5117500de01b8590a4e7009c03148df91be0c8419188d691bf237c18f890c80970d84025527181e611f2937c82b227e11fa871c00721c5481e3908725240d49b62d58e36a4d7161c2f65269848202128e6c15f2399499e0f280b508420382915c22b04420b125e8cbd124ce48ac4e74ec58bc63b12933c4c309622f2a8fbc59b06d9472e1e08d82a2cf47dc8b3512b8162012a65ed12b223d2ed65da8387072632da5dace71071232f24e2c9c5095e131425d8bb4938b472c4dd84a1138949962ea824aa4c7160c90d526183c2027406e525f9f82108a92ec59b06c946be0db91aea4b702c4099804aa49b15849265259801e001c1008eed0095387614c8e1c9ac338ec6b0829d1c2d47de8fb810f137547f68fe89a0850b45cc1425085a4264212510c313063e0c845104b6d9dc22db450d8325160d420624d8eb79d6e420283ecbcd20f641f290fc623243d495e18f922702f71fe40bd5255894e229a929c2610616092a70dce1b040d49462c0921aa49f1cac39087290e36463c90d924d8ac61812925c51109fa2e32924c1d1063e489c3fc8170a48f074418f8815244d287e18f8313143d49164f683231561287650e8a0b062a2c2250ec31f06262872921c31f064227ea920c30f066148fe2e983b0a47b02d4211523b8c461db291cc07500e6072a17ec0f905fa0a22021c04306d148de13d8df6a46b12a442f52339282043c4bd523188fe12143108654a43f484424047e983ca1fa2857c1b7243d3b9677290ae95bf12bc56f522f897a2df2509c107021a284a916c10914b948ae25489c283f30c7c0fc52298b2616ea913c1d1063e0cfa912c56b0ade1812911c1b709311ece28f8f2a864f1ecc193522185860b04099820ca43f07140704435886a1262413c7390c6a178c4138684a43b20ac783521b8b2616da8b0c5ff22c1466e73f919b1ce5363e6c7844f1b0548662d583531b01485e0fd82e723ad485624c8495026a0da2909c351069a1252908c3510c5a15d2907c02700c9483678382e89e4b077c18f8f24a41712e44e8520985b6081a8f6c49b23da1252903c4e7037a1272902c10d13bd2efe25d84c1098a2efa573c4c1098a2b9a901c10d021227b2900c6a702961b4c3bec77d02e90bd635482f48daf142c31d86d6a3ff12fc4d251fd898a2e528fdc137058d47e68fd91f9141547ee0838109165947e60868a3ca3ef041c8b351f5836a138a8f9c4c509762f0a5ecc4c1098a2f628f8c1e122d547be2928484a3db04c422351eb82524632792c5071e4947a63a18f259e4a3b1a410c80b1041479e28d84e4a3cb273c25f89d4a3c712ac5d951e19dfa04e28efc4211f79477607c81ca904b20943dc51db9c56340467c83bf19f5398e36686c91cc51b0e361878099970dc466545918b220d1a8ecc3bf0f0d33660b1815b088d3336666837b19b1475e09b82c49d530cb437f41e78b22079a69eceb91a7a0f0475451bf81f246fa7a9c1d106463d4a8ddc0dd2376037a3f3c7e70f7147568388446a3a747446668371198d47461c4837d1d19473e083814482f305e40d2817a9f3b03f423f47758e6a1dd27a1cf9d1e8609ba05dc369017609ba5e8cbd913aa12ac5e851cd82b619728e5c4ad097226ca8e4c82b058d471e4ab8a9f151712c454551c5953213044ab51c382c60c3a8e0c0490419468e05b91a2a35b1c8438d91aca29318d48a451bf85fa0a3a83dc4c120f541f683e8bbea37b131410351bb83ca108a8dcc71b0e4a1a728dbc009001e019201ec03d00760b1a8dac79d00d146ce16382e8a3630f1c1ef51a380ee09ba413d1a3104d46be0e280dca35b149437c51aba0e211228d4c71b0e4a1a52893c03f0ed50d1601191270689469e2938428a34b02cc13751a39022182a8d0d1a105ba0b6c4ea51a1840e0b944be519f953e0b944ab519d84d61812683cd07077e340a8cdc3c11a1946660da81bf01b93aee7558ebb078234fa8cbc1e1033146561f28e8ea32700fc1b451778c32039c0f5513b83c20372806c41d201942a669d90a8a173174c1d942858ae60a1231ec57b0c792fce1528bf28bcb0efc2f24ed5808a3b522e0c4170b81400e3a09002a017076c805477586361dd27bed0b91ef93e362c99176979b) (ReplayFast.packedGroup 6 0x47840e543bb877633e467e83b719f50eee9498e41077638fa949c3cd252534e622784671a71275617089d4a72b3b3c13045b98ad2158c2dc53938ae2159c2f652f59f8e46548e051dd866a04bc8ee91278cda0b0a88bc26903313c2e1f191269b1f3c2c88b47a79dfa00a409047a19b1e11a42298ea08ebb075c0ed88ca8c2f49ec37d445f8b8e179a0b6d2f519b605b467441e9944a2e0c2848b7c80db07a4036874c82271d74089443188264d3a167c0e908be185c21842a992ae279c0838a6283570b3c13d86a90c6a06ac3d082a883571e9c3d781aa833b05640f1851d033910b627a842ca72300b410a41b3815206ca9c7c66b09294e3632786470ae9180619b86010e594e2e0f0809d033d4dd62cb836482c305849ba5355804e4d529c4c56f0cb52d1e5a386d2a70f3c348208f0693130b9416a8988a70b155c1a05383820e2caa9c0c53d144d4dfe29b909ea6fb058c35e830aa4af0b6c92b537b91d2105c54c53798b06194a9aec34f0b0e4d729bbd3410c4218740e38498a6eb057400d4baf892a19ac5d789aca28b00248a24baf897a2eba9b9c38118394dc629d853917aa13144e45223822a19ac911536f8ff20cfa99bc747266d12760e2849ca033058c80c536d8d6a1ae42ba536b816a0fd28a3c009228d4da62ca866f0ae94d9e01781f0a6cb1f449ad536388c630ea9b0c39d02d61f5c3f78514a6bf1d242a8535d8b9e15d29adc53f0a7601c42e4839ea29f00ac8a753598e8e15429a8c39b26a2144a9abc749266945fe28e917e873b14fc29d839ca1fb11dc87e45138a7614e4289434b8a7614f430b834aa6ab01e400d47558a7614f422d86170eaa1e1a289c6c70a251d563aa834a873714fc29d85c507350e76037839ca6a705ac28a53518f9a1faa9a7c73f03ed47a60ef91e8a69b19143259160a64b0cd4336872c8563197c39282b103e609d2889c74126493b3e04191128ef301249a647779d9e0842062c1d5020e02340bc87770ef21dbc7788145035e0312470c8e100ae25229a6c5a306d14d2e02d805911754d26339849aa68f4134145534586e2326a9a1c6290c4a1cb29a0c61f0c3a1cb299fc58b0cb54cf6359830e9ecf02b47b3533b8cd2199c2ba4769883a1d041ae8769214d49ee2f4927aa67319ac84e509183b642428e4c67723914cde2928550a66b19ac34a533383b60154848d09101954cc6326915aa65f0e9c1fb532d8e8a1be2995c64522b54ca6247804706d54c9e335849a8ec30f643b053258bee02a483253239c1e11846f8525d86ca4974990c59f0e594c7e8c785b6a63b3fa413a860324b94c6e3a48554a63316ac531531783b64b4a8acc48522b211fa98ac1db06814c4e0ed8741201a0d02957c739255d4c4684880c8904320843684fef83b63fbc061530f8c421102986c56b0b6d4c2e250889ea61315ac02152dfa5be37ac70784731aa14c1e20590b0a60b2a1c2d58a84a6070c8439b912320b94c062eb83aca5ff17d42028612a5fb193497dc52b0e014be690e8f0ca39304dc7e38f07232a47227fdcdc11b920f546e64ff58e2e1c7c34a47b19da6375a3cbc71f0db6456a0d2c7410bee069413381a7035a3fd20d2c7971e7a1ec43db82f9034a3f5a08ac7490ab104463a08ffb0679000608a800102214bde2cb85baa5eb05ac0b78d469a370d3468d52c58b5e183a72cce41070e39625f9c57b17e53b5607a8ed4a33b17548ce521783264b1221ac66f0869479e35891e6a3d719b490b51d785ae47aa80fc5f9203d470633b91d6a32b168c8e050378ba64652196c32d206d419620e906484af105c12b52eb87d245d2692cdcd1b820f646734d1b8b3615d2688cd251a360f2c1e983b91a214b2696482e325d54bce97992f507960f4c67c52f599fa0f6472052f39cb639241e68d00a5e30ee471f52ef87ae0f2467e52ed8d021a0c70952eb85c22692974c00b0022019291ac4c324694b1e26981649da34b1c696c46708d2355a10dc21b0f121eea68dcd1b07760f3474b4d1b9a360edc6964bada5d23b445d6840316ed478e0eb91e29f333e645de52e99da22eb45c952e7881e2a625d6ced1081a0fec5d647718ee20cea972c1bd09c51fb63f687c6a5c713ec2838bb6a5c3020426e8164a5bf4b7c6ab846d1a914b7e238846f1be136666e58c951b32086493b52dd8166037296dc4bd13414a9e2ce820aa3c74a9c9564f999f3226e44e1c49f13853e6625b91e28c231cfc7cc8610a5b3175413052cda59a4ab28cec59d23394b5e2c992d58b0a16ea302c59b07d21812953cfc3254d4b4e9668fd6a5a3372c6e0838b19294b3e2d885af17854b367e192a89c6301c471845438a86445a965cb7f16fa101c5b752c9929a0b9453c52c79be211ac6a452c5805a11dc7d852c39a9635446a484c91a9d4b0630b8640a57f4afc1c7838119314afe64e83891bcd4af62c985810b750e161c28391993a380c1c58de6870b0e141c1839119310e1665083851bd94ace18a92b2a4ef49dc95dc4bf0982256293bc955098a2a6a495c36522ea482c93b84d312553a6e2d885af17310fbe1f78e9a9d873b0c75584511d413b0e22784671d8549de8ba920b0022111a820c62d24ed023e2e3806d2082023a6e1cdc11b860dd464a52b9a57237d41b88deca5730dec1c38de2a56f4adc65083891bd94ade1c983871931)) (q (ReplayFast.packedGroup 6 0xd4487c93e31eb521262b985670ae215b44249419283a225a424d435097222944534845913a50f44519419115e12f44314843895a22ba3d6c73721211e0e3a086128e770d341a8873b0f061eb41e388431a291cee1a683510e7634141e08d370912348a421c4891a1d1eb61a6834f06a2422a3c1c3d9077e1e0a39dc34d06a23a842448e8c8b8312b439d87490942149c292851927261eb42578865108e21a443085e31a0a0e5c42d941b23be21242e088428f5b00640098017001a12bc42c4783869a0d3c1a88d1f0912349a39dc4af10cd17e6a0a889c856312d443341d9869a484c392834f06a2125c0e283f7037a1c7c273877f024e197ca0c84e903b2218c423885d10ce218442d94230e7614ac1fe839710d21a9c85087ad0f0617e442482d5056107661a68351092e06f4909871f0efe506413c85730ace07642618871113a14ac32a887d090209ec0ca830b110d07661a692130e4a0d3c1a88497038a0fdc0de871f09ce506483a889f115e21cc456889503b214ac42288b30ffe1f049cd5017a83250e426084c5115d2d1ea0c88a5168e1314423852710b92d1e44f852710e52296a0c94368efb229444b85730032159c006835121e61bd445493930bc61e823bac1d90e6a13a41a78351020e48044509019110a22340a486a90eea1df41e98b468ff30c8c80b87f920b950ee80c8532a83b12ec42f4eb38ae6159c2b8856d0a561e6ca1d4ead8032004c00b800d111e12ac42c4e6d91620c8443e4d71a83a21c2250c4af09422172682c34d069e0d4475984891d5921d643a8d05078239b269ccd391a2a114468e4d6f869a0d446b784891ae150f6a1e889d287f505442e543d893e1294431543b912e228c8ebc4b710bd422e74884891d1139b61a683511cda12247334d0b895e218a682c34d06a234142448d0a9cf7129c2b985671ceb15c42b684c110bd21d61a6834f06a239d42448e7a908b12dc0ec94150a56224445983fd21150546274816702a11dfe1a68351283241d442884c511050546a1c834d06a2125c0e2834f24261c941fb81bd0e3e139c83a84c310e2220444788ab112607340a591d70a761dfc3d680ab015a1ed4422887502a240044435439a832219c25f8862a86f12ec25c8866a86b227c262885ca86707440a58174a8631a9c39b86d2a85f15cc2b385710ada217c45088a9285b1a9c9815035832a40d2400c66d2131070e0e1872c8f3f19b416040eb81d607ae17881eb0f3e2002510c157060d27fe4ff8a20a06b0064006811a806700cc20f9034841f088c107542b89021bd423f54298e3e1c5c34c54278d2e509638f86faa84714fc42d4ef39de63d42a10c5730ace0d4432a847ca83f1d9c065541d8956211aa0dc603069a0d3c05f83f6a83319ac9095417836a1552a0ac4c30956505444f866b112d50562559213112d3b3605f8ecca1b318a422046118826178c30849ff864627fa510c9ff14424362a09c50f145550463589331088d45d67c1917504e9503e39684db2811503637586df0e59502e10384c5097e25ea94bd2970a6d3b9618e8ee4a8134d0c2234fa786523e9aa03c2c50b3e19dc86f526982be49a2a02c4ed0a0e13fc51c54038b3e19ac86f54018a0a13fc544440388062cfa7d5c03f1f554ffe0f281148b97172c2e6872ca7fb140453d50fb8ac243ea9fdd1f91286043c4be53f98cda42729fbc66d27eb1d1434e53e79f0648fc9f350f78ac643da9f9cd2901fa3c1a728c3bf1ca14f9e7808270931b263416993e6979712dc5e553f1886e4fbe09893caa7db1a743a2865aa7d7188422353e98c8a192c2ba53e7859625f29f2cf831e012be61988260931b2be416d898ca7c71bd499f4d9788d2119c6cb53e18b3e19ac1b653df87960ee474a53dd8a6e14cc9edc4cf09014f1e2b793c6a7b302d405783b0a7af18849ae53d5812e451a001c2f1000608e29e9c6f124d54f463a493cf8cd61a729e6c0b304e94f2e335849883ef074c27881f6a3f71d248ef50b7882e42da306c6cf1eaa1832694c67723f51d7e3af8d28a793090c35d830ea78f08fc40953af88ea4eba9e2c3e322f54f0e110802b22814f062eb84d507654efe1f18778a77b3b3c3e583aea77701f41f383aea773147403453b787ca108a9dac56b0aca16da980c4d526014ece111859925a94ec61f18368a75f18842678446a75b140c7934eeb9dd6031a3bfc1290efe475a3cac5f7082e1e547ac53ab862a3f729d4c2d325991e2e2f3878b100140ae8158f0ca713158c9c4478f8f1e19524ffca2113fd420e2369082a74f133c8614e1784f6385a9d2cbf7268141562a290548b7b15ac2b285bca747112c03492dea74315942f6539f88164b4a9cec31f040d4e6e1038afb216944ce2429191090110ee09b86771e1a0b1c0fd82ec834f057421d84e0819b36746d782f11b7d031e06381a7019944c689889cf13420ffc4d65131a26644c2872c737029613f4872530781564c1a3fbc2ed058913360fb87f709991f3e1df87cea0730c547ee814920714e6638582f6a3ab1de47e34f398ac215ac32d41ab863606aa75fc0bf26864752394c7210e521c6c8c78f389a7f19b434e4d359d7e34fc68e83cb1a69216642c801aa72f4e5c90489a4a72f0b7417289709d7f4e5c1e683d91d7d4e5e75583d31d394a4e2e783b2a3c316cc2da857499fb) (ReplayFast.packedGroup 6 0x15162a2937698471ac468b4b4783b6444a495c57f21051d760ef875c9187076c95648b38cce4caa458d373184522be9b98c5c915b4dcc62348ab801a3e6a454c2331b31229e2cd892a904b1cdc41248a58ad6487a451c1d724ad0a1633882849143143497141f983a207e244fc7cb1e85227605a8ef6912f148c9c545738e7e15ca44ac747207d224e3df833a91230c4c1658e16911f0fe482f488d8fba407a444c0ab2121221e0eb82e10efd186e0ed87410c3522162d58fc89107425417648818e2e3eea0a8c1db02a121f618b931490f70b8499948759e761ee419d487388263f62438d399055d21be0f2879c90d321a422784531ac521a66b384691c85219e33682e890cb04240868a0090c7180c91f48618326217e03c900890bb19a42d248598e6e448c19e485390b2214c1c08cca90b70c84518485990a632fc1bb8cc290a70df41c783891d15214623384511d3d213e2318461089a3a8a424c4f70a1e140c5eb416d82da3e5a423c4e709c21ac429b4845908a0c8418f8a40908b2cc41918a04908733b46f283d91bf91dfe3a091288efb105c1ff88c28eeb16042f64743801a191c32790a88c37403495645f980ae42422e0cfa7051d15ce0ee841f207915c61bf8e3c8adb32ac1b98cb28acf0dd41c58e4c8ab30d747ed8f72894319b416243519d0a33fa1a6ce0d0f9e37e216bc71f0df90ac675d8d2f1d320f1c68e411d9cfa39fc73983bd1d0d00663f088192581004e0f0809d25b9003600c800d06a2004c16b82b1287e11fc080811b06a2004c16b811d056250fc23f9419069a5082158c2d7023a5064158434d823a50641a6835120ea004c2b98019001a0484146847d065a18c457d834d06a2047424b9213024e197ca0c90750942220c103888904f6156415744a185ae0d341a8811d092e049c83a84c310a2213c2b3885285af0d341a8811d092e06dc00992130e321554093941920ea00640068863115e220425e82d70bf211f423f863102023b7425088b1023621f419688870acf09ec8c685598f521e8c18991648943004c1a8811d069a125c0db92130e3215544319419115e12f42fc847d0ae6159c89b434f9d9235fc2298e9e82a317d49cf411d802615cc2b385710ada39ec0a8885f114604743cd90932842229c25e8896823b004c00c800d06a24a6c73d815110de15c42b685670ae6217c0098019001a0d4444b811d02123b246bf81d9889a35f20a8c01302a24a74250415180260544421879b284207620a8c0132126342a009c01302a2129c1a780131a160542244c2cb21690d3e00985c102a10766256930a8027004c0b38b47202d005e6e08dc5077e3732009d0170026484c38c8017001a02841a68351092e06dc2ac80d7283245f495b4151802615cc2b385710ada217c0a8819303b20d3c25d8896869f13a42908f8710f618c4a1741d99d6605461a788a903b2054445141d990de15c42b685670ae6217c0eb8013010e13a43a181d8869f21bc2b8856d0ace15cc42f81d70026021c274873703b3495c43d4151911a21ec009801906a21e6c292886f21a2225c18f810f1eb61df41a98d6c81d7186c07540138ae6159c2b8856d03b2054491a8845002607642a4834f091212ac6b88ead109e14ac43a832110d112262b3815103b215cc73a434f82a207641a792550ae600641468567001a07c442282e727f2059c0a8884503b200647b18f870c62129c2b985670ae215b443d877510bd0d3e0b38151108a004c0ec8019069e1dfc7b18f870c62193424484ab10f61dd645483250ee9122600c81671ec615cc2b385710ada0d341a8885f109e211c6b782951c46122470f477f83b2054492a434f82a2076492a877f02a2211400981d910920d3c45484ab10d10d3e0ec801302a22164192834e90b321ec255884e90931d143268f8f0d66094437d484782ce00647b1884f1f0e0c943268868869f159c00681f1069e08ac1168bb48eff07640b38151108a15cc00c85670ae215b43bf8f631f0e18c43268847094e217a423c15103b212ac43d888511520c643ba434f869a0d3c716477f82a2004c453820711120c6443a889082a30764260941910ce004c1a6835120ea484c24b81bd0e3e1dfc42281d90a9215cc00c828d109e0c2c429827b03560544434852b108d21160ec8845287e0ac625b82b0908b0764a0c85490ae6159c2b8856d287a475c44b401383b2004c42d943e8e77108c21580b507ed004e4229419001a096c0ec80190026005c81a8f870c62193442484ab0e762162424c31109d215cc2b385710ada21ec42f88a90eea21bc290942e908b15cc81a8f870dea1db20ecc84510920764447434f870e0dc41c48e771f7e32e20ecc34f108a21240ec88a30e76096c7368874869f211442481d9114600641a8852b111e1cec3788f63090107664228849069a0d3c1a890752426125ca0c877f0e3e1c940de81c5115e218c16b84e707ee22ac449888f03b20e5c458852b10e2218c00c800d069e21f408d810705d635920ecc6c1108a21241a692130e4a0d3c1a88497038a0fdc449871f037a139c4559419115e41d422585730032159c4478533072e059c0ec887d051a195431a8e289093170428c85250a4e13a42b980190ace15c42b6800d02363e1c318876d2832217c45488a1285a21ea422c8450b82212242dc5730032)))) (q (q (q (ReplayFast.packedGroup 6 0x1af48e153e98b161a6a9f1c15b039603d41874139801e04e29e3cf0d1fd10af615e8b20a74b47e49fd89b8a73f445c3b6539b92320daa9ccd36f224605929c9c1e103350af615e82b704654e368c787c2a6ef1d1417546ef8dc61bba9b7c0d901a2072a9b6c6710e590bfe38f82ff05854da67a28b7ca6ab15ac7ba534d8e8a43ca9a3c95b09822a72535c2d314d5074e0e981cf11d13a8678c8ea088df11bc22b534388ae11cc22e5341918a0b4c487533b8b9a1adc2ba5055a0aa19cc2ba48ff91760b4c47f4d219a42343c1bd8d189a430e1c69053338d7615d266ec91b080e248a635ccdd028231aa8e5d0711ee91bbe377872c9b1333746374ce5a3963622670ccdf19ca0efc670532b9cf60da2338c6750ce215d2992c16109c94c862eb872c8ddb081c4ba84c316551b86344868f0e5917462e885748273005409c44938dc21bb43964047808e124a98fcca7071238b273bc65d1a3e0212738ce771ce20dec7334e7786e20e1c73b51d19a760c32666d1d119994c366b786968eef07cc5f381cb19861dda985c7450df508a61148026a5d71c7c38b8696a5c7063c0c281caa58304e40e54287850e15d295acd6f1a094ac63729116a53b445c2ba529b81e2006a93dc6c70d9a378292ed25d24f622ec08788b4a4f7042408688d6a4bb2314482810711b9496689a828b025e485292bcced0df149562fa8fc884930a04124801aa47302040e552358486177290fcd9909bd485625082c50b2a16da909c66b24292c8e70f90aa964341341464403964210142014b21964610645904bcf895e2f3a3c5c5c70f15480610d8342a223366427241138042044c888487f82be056c00d4493892621fa8f0c58121b925fe4bf91dd86f237f41db8deea05f17dc9574f1593fe0cc46df49bf8952130c4df4247848e057c8174d938b024bda6c8c7471e29134e24684d109a61cb448c92ea9b1b011402081ca9afb11d4987446d80523c0a22bcd8d08ae36442368d7c88af115422b8d849b1b36346c95179997e04648bc51d780fe072a8e6c1d105b6473a8d5c0ab0bea41928c7c3b1075e175c2714be5a61a194a48ccbe5123139f65f28e7c9cf72f9473d4eff97ca3bfa759cbe51d6546365f293468b972f942e5518797ca503a8becbe5281145be5f2940c99fb2f9467e460197ca18023d3cbe50f4d45b65f291dca2c32f94958513797ca45b2894cbe5263d448e5f29238a2432f949a1511797ca4d02889cbe524b91dde5f28776a1e72f94992412397ca048a872cbe522dd43465f2918ea09b2f948264d1797ca345a838cbe520e128365f28a0c94cb2f94532483d97ca20f240fcbe5103d3df65f28f7c8e072f943814f4b97ca3d2a682cbe51a0904965f2812499972f946654f0397ca3c0a77ecbe51df91cb65f2872c83972f940e550b783a20c549b78f9290eb074418f887503f1333e6678cc107ae31ca85acbe5268646aa855cd6f0d3141b65f2891906d140d68369034804f009c8a050a9864647a2850c4a7098225da84bc56b0aca16ea845c56b0cb134ce3488c1f845a0bb25fbc0071a652f965fb8fbf17ca0e2460f48bd859622f2107c599041d0db62cb836ca10716642dd503f8af200941ab440988122e8281ec1d7134113be53d84ef14e53d167a2899d096e2de281ad017146213bc5145021934e13bc4cf501789e214245c85015a02a140c95a5015945213ac5124ebf8a0a3c9a2a3c6030a8e0cdc75f50118c76143c3694fdf89da10c27edc4b309762682204c40908162ef2412c2dd0c6a178c4124ead8e6e144404688a28c8346547e340e58b0a3ab2001c6190af61b242e3864110323be407280029d433a8409884969e9b1ef440887330bee107c7a686129fb30f6c6f74fb58a0a15027cdc7330bc642da7cbc75921ad3e3e33586989f1b1a9c27e88589f0f4cd438b91869ef7178c96647e387421f343f14f4d83ba02a43df87670726032a690c3711a411ad62fb877e887f1ad421f91809e87160c32d4919808e246279dc73f1fbd3cc60468f368aaf1ccc31a82dd0da2155c8924f218a0a10c277fca0d03353bde7bd859917ed3bbe05e801a9ddb104c7924ebb8dea188466c8f769d674274998864d1e96349c8ae44cd8296074c2664ead845a3d22750c4951f8e19bc1464e9f8d621bea74cc7330bc64042746c7250e361a5a745c5190aaa06dc81246118a0a1842743c32f034139f62cc85830d1a04949a085d90ae939ee2cd93209ceb0b64792400d801a4fa2736c00d24f5390e0068fb49c5300349e34e23801a478270fc00d2719385e00693548c2f003430b4d99801a4db26bfc00d26d1058600681609ae3003488b4269801a09a26b7c00d2675359e00690209acb00349a64529801a14a269dc00d23991f7e00687de9a6f003492c4d2f801a4582693c00d1f19348e00690aa967b003459e4d1f801a425a68ec00d2151345e0068f209a2b003469d4a0d801a2832685c00d2029204e00688128e0700343814d05801a3d320d1c00d034533b60068f309997003477f4cc3801a3bb265fc00d1ddd1976006865c8037003400d4575801a15d218dc31b1fc121c63dd87b70f561ebc4384caba242081a62ec62909a211220e1c1c1038522962b288a484af1ccc12b487d8e6e21f2428c46310a11e0e2fb8782988f0c8c872472b97ce4e92394c72b0e51) (ReplayFast.packedGroup 6 0x3f3c8a08cc30aca00f21a8ce8506a239341de8cfa99cb14849c94ce199c233941e383d91af1270e4e18f9889572cfc4be84ab166d44e616c9138a37f172ca50403d81b6034c19a866d007a51348df828f0602098289cc2e112e11fe60a587f8a26712042429133099e44e276dcedb0c464c6607c80f5286a0a2a2d8c2070b624c6274dce9b14ee16ac53c4fd9a6420eca679cd451b9e0a746d74ceb99e633ac7ec8dea99e752c41ea83d719e552c670683d919e11d863b08d9ca0af46041984843a0ae210aa57c46108d235426a7c469089e353aa56cd6523511a5e3a28696a95725d41708a5ca9533efc1c053e9805621049f48fcea94f3704a52c4691a89528e20a8bbca7b74f6c24254a18c9a49aa990c5d32641527e1528e12a93b29dc20c8a74a937526c96f443d887a4f2aa4dc4cf1eb551eea3d80250046336aa1cc1071aa14dee87b926a903f4dec20a841311d518069c4926a8573180415c881ea84350e49049420871b4d34174438187020e346f3438187020e1c70152a19f5600ac420836e8bb303c495045d58bb21754370445388a63522a4cc8c11346107c4d054978a5611f2a4ac3350cda172a726ce8519f138f671e8e4706e23932986c5eb261938f61bd83871c79524e9a18774a0471c3481150ed87c643b48c9536d866a4db2a46c2e105a226429f3d3e72911415ea46905719e552361df948c88a7114c6f454919eea3d6aa47c5351e8e1202a46c3c719d5522e29181a0a8f308fca3c519f810609824ead19f05c627529a1c5690ac616ea5e5d451268626824e1cbcb1386273a5e5c4a51795292652485af13c95226767937d20e54ebe24d849502624ebaa43c509127952165be8913083e2dfa991d485264537ce3a28df2a90b119c2318deaa907285c18b8a40a90328ec51b84ab127906ee0dd8198a5db4bb46e5867d1b9d51fe2b5844887eb34bc1fa547d9a2a09d2a3dcceb00423522a3cc2050ae951be3388d66a74315bc9d05369890a120428c84489e8b4da47a28b87094a2682266c4f10999000e14d8002a0230c9480854118d5a50429d4c1d7275140be20e902ea02f141c80b4ebb88ea3aea74cc4f91d3138a62b18e28a5ff1d0497f476180461d82452c56f1149091e05b82469f97102c7e54ef783e63bda306c7330c19504638f9410a75317dc9d453fb88964fea97fc5af25fd296e4a682db14b5518e5258a4309622502a2fd06928be28ea72dd43928dd394672d83cb1ca1396e72a83b71cb50a1e0ad8286960f2c1ca315477a0923d1aa3ac481090a1484224540d8c465032a02cd990a6900f601e9404a8e7342c8d75471a8e20b6c16c8954a8e325ec1708a609f8b2df4260899a9d473fc400388409c030f54700446f99860b0a22cc45908de3a8a677d47119e63f146775471a8e2379c1ec8e04a8e30f4c1e68dee960f2c1c1e483cf1c9151be54382e5129d51b67838eb6a8d7080c6b3542b865620aca1551ff85ba0b6c4dd4e57a3fa13048ff4b079cb639041ea8e5687a34bbc58383d119f151a68908498a8cf0934920430f84820c3a4c5d46712f60b2c4c5546785a60b6c57b5465a8be29342858a3a9ca70efc7294287850e0c32a31ce611c8a0f2c72b546181f2072a792c40d1e49452e0ad936e9dc3188c99f4e37802a057c8a54ca79c6e329c1c58e2c8707372c1c18dc0960f4bbc7224a6b94d6256a50dca1b1dc20c7c5834a1b9dc2286aa2fc50d0a222f02667c3c5199d51765e0831716c5516e3808e9f0a5d516639886350d09515e1c48df0a8a725042578a42a68712bc5c34fdb9fb62df2143c243050e0c2a669ccbf093131ee1278ee7267d31ce6698c73077e31ea669c3d90782334a7c8c07f0495117622e93431f22115a834c54920d2514a8acc47f20e24562a2ad07122f9514e0f485010a0628c2a28c4a709822672a27c66b27e947568ea91c0a4130b94904544d81b6034c0e55055a0aa1cb2a06c62101fd37ce6b7940d0db21cb21bbc3771be5512e04083aea7bb4f74242544983a20d0aa23d11721a54e6e39086fea25f44bc1a04d099d0634241ec8e6a867b1cf419e4d0387960f4c6814ef797ce3bda320d17b0c81423673d939a8c834654846836485071904694426985060ba20cfc19f034200a41345445837a0214661544389da141c4f1543d8a0a50f2a20c30d02b62c841845405866a330c00d81cb01f20b1a433c8670d29326e1c98c9aa58320f496041f583ea3d9a27bd015171a2df427b8a2aa02b501480a543f952213ec4f24653a22e194aa1ec51113c950e616c82e3040d50de33985a4a5df4bbc72b83cd19fd37ce6f983711bcd50d619981ca86ef0e041bb8de2948f003437d44eb89d6291aa17cefd20e2120288ad115170138866e88389192d341e7108d06a85b003c1044e21878e388267bce3919ee0f647165423a3aa34a2a10c94905ba25621c6c38d1bd94aae103897109862c525a8d2ab16a1050e0a0814318f9362633882c298d731ac6c44f05838a3c1413a531d80ae23b281dc0bf263a10ac81d541d9cfa1a62a04d409167d506e33b8eb6a407480c499810f12b950662c186dd22514cce18786b726655056392871b0d31503e35b86bb1c454d262cb9348a3cb1adc1874e4f8e3e479265ace49196a0dd4727540d9ade1a528f2c5dd0ce12f665ec91e4a813273c0838a48a387)) (q (ReplayFast.packedGroup 6 0x6a582ca0716093fcea3682ea967b07f4a68492f83fa2cf2118c231007920f64ff8e70831306240bf883c923f2fdc7f943fb881e0fec208891e925b24b42098415125d537e199828882c305845ab4c298e32062a60dcc1b070e30a23d3c7a703315376115803c9c2f30f470b514ba29600f4115914a844b089401e54db807e49ca8a5cde329b64ada850c33322952aae8508aaaa9b708b46c954d98e8e3f029a2c0bb21cd411612890449bc7378c1c493449bc732641be8de28c8334a43204be198360e245f0527188fa49c422440bb8f9602ea802c813200a22aa984c9ff176902ee98487790ac202ea51bca37127939260c38e48a9af2e5c27d8bd6a0d7034483554d58db21b948945271a4e212129f2d3e520e5534e0de8b56915722ac13754d184d62cf2a3ad42f28e93d8e242847d01e63d8aa67c1e525b953363e58fd504e610940dc8114a9971f2c7678ecca99307fc13592b4a98f027c00d5143805a1a7c8a180ef060d405634f84f7a4f203b4077936e89e7405427984f6a98b2aa41898ab8a6131f2c3bc8813261209baa61c031042918a642289ff0c52115a743c52b1d0d530688f8f6301da0b1aa5fc1bf03720662226c44d1bd1525e2fb85f515894a66138881304de1c9439088ab01e24a62a29c8ab04e5510e86a8121198603c4163543f905644fca4b9142a54f0ad415b948d0386072a8afc35922bd265e1898321132d24fea2984c1094e24fa104d19504124a9c02083f697b73b7478c847e925b24b420b8bda9ddf02e477746058b961814396525fa88650fa16bc71905ad446e92f84248a87150c88d543786be50daa5ecef71cd952ee2fb811083174ff424c4181831606040e550d580124352a5cc59522dd52c646e831512214ea6824911c967f021465f4af79f9a3b8c315904e95572bdc555897b27522cfaa46c1cb060a4502a2fca3d11ba0544519541799860b1a86cca05162213ec59450778d624362760c309060e1c5ca0b4ea7a0ee2a82428c8510a1e143453d485193d6142c4ee484f909e2142450c32106262da227bd015114213da66cc96f062e2602314d049208218a2428c8511d4e113c760462986120c1c3148cd8a88b17dc96644f389ee13cc2868a44a86b05642705413949a13d452241e9a8be07a2970c0fb25c1489604680c6947f0a2c912918c946f28dc51f53fd8e3e1c943939054a6334c64146508d893e12dc463430381060c0c1254eb987820f6475c46638cc6331c1ed8c7096af366427342d585aa0b741658b569cd329d49fe8a709c4f0f2c1dc8e68839306fc0e4908c9c1741a4a098b9681d736f46ff8dab1c160a4c0754d75987a3b2a16ac20705aa2bd26adcd7505460a5c6ad4d759c4e35d2950c0112195389e14a8e2694cb2994a1a92a0a7c333b437d51d78fce1aaa03dc07b23ad4a8653292a0a20303c489b49bb93760b744ba48bd917a23fa68cc36506ce15a48804c799a3231e41c38c709a330e241c98d188ae34f8434e456d9b82339c1eb8dc88acf15c42b3856ca7cf12ec25c89a4a58f41cc1304e658cd24b1a731c32115392d4e5a982d3134d39867318e650d963982897c737225d3a0e6f08ddf0d8e376a73cd3211e59012e09a804a9cd739ac73c83bf1d0540261ec8cc49cab020c9f340bd83264022025c0bd009515c672385711951394e16082bf0ce207142e794449a030714a224cffa91a33fc1eb83d91cc133fe68083d519fd356614d82a51ab10ef61de94b107aa394a724c11702fa246400d43bd9c9239841de8e54a45f262c85091158982129c4c3c2cb130d12d688a922f096e12d44d254b78c9219442ba54b5813e025c6b354b3871232caa58ce45078638fa891d123014152367248e4507b633e2a41c79f129551a6250894aa8c302848ed4d7fa69215d46bf9468888344842205379a22e4de2a1ac2430ae94fa603c82450bb94bc61ec8c989ca300bc420494b85a2252a720c207096a12f44bd4a6b9ca239249788e4082cb00440b24a59a91a29aa4a5c94b14b14db64d192ef9182102c4cc4f6582863d926fec3bd1bf9124624891ca946f12c451b517b8ef245ea974c04707ed4b9ea14932ca5b743442ba517ba3820d948bd859f05894b1e335836aa543410c2ba4d8d8e5a39ec33c4643801e0044963891882cb003c0b28d8c8c7f19c4160455b8c86156c31f496d83ae4ab24a5c2db12950b4616c82e105a225b2907c68d0d0e341488b8f428e9b10642a0404f809e1d328a0c45d051d3b261468f1927dd0f461e892ef1c812d7e51d831516c513ae424850109d50f36189832116bd0d3e1e68e7283b33b241a7846503b1415e84f9056a23b520c191831516d1222620588889f9f2d8c3558bb69143228451d4fad87fe2e827d5d26900353e665c1832116213a16087810d1275216e42d8a0106462c6a42dc31f10b5393e37286d926d92e5696d8b949c9b10349734377881a2cfa01ec067007a483c01f80d706ed381e0b084e69b6b36642714da58c1235520c6cdd71c0e36d46d280031c09060e0c6818303950cd619a845d1fd935e63928e4e88e315847d6445d81ea518212bc1db04ad116677e8120807b3efc22c93e908b2019c01e82e888b350841768fab1c79115e22e845708e2116269fc7490e8e195a67dc7491a7d252e165894a99cb0564672403da5d246dc950802b223a) (ReplayFast.packedGroup 6 0xcbc341852b20c23a1c76c811905861c74a1f4f9fa96a3b641624f6b83764fdc3cd8bbe9c3726ec8ff82e5040d272e8ed916304c11a0e0dd832f0f36452c4e58f9f0d0610ac0f0809d00ba067c2958fa3177d1a0e3418f9f139606ec0f68063007e0dba341c79b1f3e50944e581bb229617a4197809d0fbe3fe402e8f6b2716465c05793d31f464a6c3418e1aa84b0fe45d68615122d3e7e01e89cb8f36272c21581bb0709272e3cd81e1013a3bba4dfc4ed137e3e7c4e552659a2a499296cc7450b6616d49f050bf9f7e4982064c75d019116f63ae834283771e6c0dd81e1013a3efc77741bb8f3610ac0dd822f257d070638c9424837739442c281bb065e14ac2df864d25f60b5c8a5909c83773efc7528841001206ec97b90be83770cbc2de81c1037516f62de8687065e068436d86e70de21cb486892d9001942fe19785bf0e8a42fc38f87250e4e19a45b686faa17f0cbca5f948b0f361d1434c914b217e53a47ec83f70846214a96dc6e70db6445c96d52eb8e7a1a12061c1db0185238e02b88e29d531acc754529d9e12162c94e52e98e021bfc784858b19d92e1629e853b17094a9e1758d3705d9202637c880921af1abc3568e228fdb1fb41ab47619b9a339c3b08dc090134bac37c445fa1ae202422f521d838a4ba2248c4910395474e2258f75109d219ea7c886705d93ff68cc87df007938ce2a784849c5f4a9c98c46538de2194a716cf19213e3ff2264ce2f1c6638d42648e2c9d132714687d21d1a5131c68e98c7106fa0e2474483c71a1d543e2689454aa1b19ac3968d7f0f2d542e2128552aa130e5c3b187db1f95541e0f98f82aa0b0b841a1536b88424daa444c74111113dee2fa83ff1ef5540e2d3869ca3634b343df87670fba46c4064550180ba00f2a7fc03d01bd520e01e80e2a737064c80a51b58f3646d20bfcefd02fe33f223bc477218944e616086230ae9296e89c8a5aa6f3171c11c52b5824a4de2952d4832841261e952878292ef261c4bb4ab395660b4c4b04fc38f063f0c7e8503d83be40f276fd41516d92bce16982db15e51b5639b86d49cbf3b7c722844f1cbd47d638d939aa31b160495a8c329d1714642198e8b0aaa1c7c8fa51778e5a0adc8c6429d853a45daa65c35f093550b6a65942d0765465692c8d9882e7073c046817288e711cc6ee4641a32a1902709cdf1194a0e2c709419183224052a7ecff5265953ee3a393e0a9f308b495b54f7970213144cd54f583ca02d421080e286ef53d42078376a9eb2c5420c8b168b371c1c1f7c59b07dd37d61599318993737d41bd8c9aa8eb12149718cbf28e9012e0258422a9e71b2c93d8e14a9e338343648e0ea9df31c409f8ce08cf312342cf86250cf153b62df93430b024af4a498d6f22dd53ae5968b310bc62c422dec5bd21a553a638d87210df50ff65d183fd1779539e35987470df54fb69f6869aa93b3d0c36d8124a8971dac6f153059cf60daa639d3b521a531c66398c70a497087c127826e9c9b3934a4e4fa38de2492a6ddc6b3261536a61b38fa306c911ce6d48e131b7637b47088d5308e6000a967d2cf2609363636c86e51b19493637386db038548a6024801aa11749349144f118bea409a784c561211532466488ca28bcf15ec2f38f111e114fa626b944a9d733ae41e38e94a3371c6438f906108f61bea683cd0723353bbe77780de9beb32841be8df49ddf48f406e4da784a646ba686cd0b01b91b0e30386c29a072a6453a85e31539331e6f88da11b66000c6f740ff838a03fc7774c939bb6383c7068db90006369a1e4c3c91bdd0d3e681834e836707540d9434f869e3432648cc91192e32940018c9299834fa4122826098e3331c66083c718e1537e00a843719a53a867e38ea0a97b07ec7c14b21a9be2c82a36cdb9053a383aa1ed18f09c105fe0bf811a8ca7161c3294ba98a7214f429f8ba8a8333d7419850358f3601a2090c02d0241405ea09927896b71aa43538b5a9cc7398c5304a4da87a50644f54a45a02e40d45158a4d09f22912837c94120de2512a1bd2ed1a8a081aa0cc5071539504e08b8702a52751b41034d75832635d25b6c5e925690fd65b6841511bd01f603e83f4a28f1bc4300471d85021c727d8d1471f62047c94953999a02128299dc9a91372102c462530d8c921b6437294bca49717a4375930c9c2f438c70b5017a02e492a44bc159112d4a2e3a3928aa4b317fca1b43038bb60c0a21ec131087900ce39f8032857b1c6415e51518c46496288cc0d9273139de02f8e7698f7096463d4cdd8dd250625f2c58317c9155e1908556948f1d1452344eba23213aca094409a2a2102466e4b3fa676413a20fc1bd038a2cfa204c41f0811539608c81170035534668082c2a7fb0a3414580f91ee139060fd91c08ddb3904376470383e62f9c3814ebda9a2081a4e6c4ed1399397658d831715fd358638c93fc8d07397434086831d79351e99d830c9853334c65f8c289a8b351c6a24d5b9ab6358215fc2c1057e538e38c928c850f0a34143828aa9c300c409154d79b7e373c14d8dae9aaf080c1624d479a8e355c14f8de09a8f0a841518d46a9a30b944ae546d85ca24d26a2cdbf1b9e0a946a252ef88ba0a22925d24b29ad1df6386811083931df4977415583720722042c155010950ee79887be9d9b50ec198420984ee3b34104471d8e3a))) (q (q (ReplayFast.packedGroup 6 0x64c05e825d04b2021c6ef8ddb1ba20f54077825904ba377c0c98ddb07aa36fc04382db1182268c3a082db083a402c4b040ef954e240c58b80a90e82107480340eb817a097412c808701d636fc6ef8de101de36c414b927903261c046ed927b121a2d145588b1b082e1d0480540ef81da07bc1278259005a4e4407780f101da00b47e6828f050a025c8a240eb805a03ac10a80eb04ba096408b92fb223d045e07880ed005a045c7e6828f13fe025c142411781da07bc1278259005a03be88f817d012e2bdca09904328dd03ae127825901d628848a140eb84b2097412780ed01de26fc05e8be1010e045c22580eb13fe064c0be8187012e504c8318c93141a08cc64885a702421b343658e1482432c344868b4515622c6c4c083390f2a105c09d82f105e6305c0d940eb937e466c97d870110be485c84e90c901d5045e12c89bf04ba045c5818317062a2cc450281930e01045e08b89ff03264c8a08bc25d04b235d438040ef9b3a37346e78daf0d92000c22580ef02421c0490b818c81df3b6418340bd84b2093c05e839124f102f612787cb04c603b40f7821304b200b426492991c52204c13888ab234618840d1856b002203bc20483b5017a367c6ea8d9b0a961e343c281e71ba6334c8fb40bd8992468c714824f0f9603b40f7802d115603bc409856b2532188420483b5200a097412c80bd08b627fc0c9826d0572045a136c24f005a03b40f7929904da064c8d18e290f9622ac07788130ad6188420483b504de06e4138871b165e09745a9879112fd02f6016929904e2468c32b80bd23e91326076822304424ada22dcbe119da38ec52388610bfa2ce2204cd9909ce21842714391830e064c016941320c622aa15cc097030e05f40c98be1005a431460d845884db00b4863824f0d821f2c12e8259032605f404b943d231e09b41de811728260ae208bc8ab022e0ae62648e5f1f3109b6076824f165e1b0457d826d00c208bc8dc827084db03b41278b2f15f6064c3e5826d04661a3405d911b10a509b6076824f165e2bec0c3802d218e1f2c5f081f320b207fca09870308b24cfc136872b0e924fbc213889f06dd06366ce8dcd1b5e37046e3845b000503b67db824f04ba09649b3856501da3b8c93c81931be61c04174894b1c720486a6b80cd161903b6090942101da3a9401e92d0824303b47528fb70d3503b6076901701da0bb43368ea5007a5304441842b122e0e42076c2ed0cda4d9c2b285630ac23edc127825d04b22f84016821500d2048486293d521ea510c0c9817d030e2884076881b0e021f2ca1e86bf05721d244278409084e06324dfd4d705260a846de4487890e26fc7934e3ba0c247d46824c1b877a2c1c1f3918e97c3306c7df8be09c73398471d8e350d8e38e2135c23d04d61c940f68d669db30ccc0da81bf02ae5382751c58729a93a1e0f2950f1f8138be75084449c3b02cca4144ef8a822c52276c4ed153a13e453a44ed89da13ba6f9c15715ee0c1a6bed4f905d9071e0c581c720a921fe22e828f1af221fc8164d79a09a38ba6b5d1b91be50aee22e82bb1f56450215dc45d057648e400d4d0990fe3dc24edcd09240a276a684c10724590d3e1a78d0894d704e403d421b80b6075c3a085af04365412532c74528b5272e4e58a15062628024e5c315063e2bfa13acb57037e09d480c8f9091533c148d947279a0235e4162469781ae536a2decfe91e1a4d12291c2231d4510de1168840886308aca7c439986460c844ed42879fb200548be40ff907e19640d1862119a502de3cd8399013a10ac0dd80ff289e0e6404b809f0d2e02dc341832f0f360a1c8308b07210a334c25a8437003648a401f88a8850f1e6c2958523096a20fc7968a6a81ff0e6404e8697016e1a0c197879b13961c643929061252213a42958185032635f483e8f4510d2192c334875d14ca03fc53589c3072a1d042de87bf0ff61ed42188fce81ff1e6c1cc809d084e272c38c8725065e1a5c3cd868320c214ac83e864b07320614334871f0c3a4d3414380b7013e4a446be81930e4e06ec07f92e3243a2bc61f18e3c939706ec3cd93f51d6d1bb677588c287331a5c05b868303760cbc3cd839920c233fc76c81a127ea1bb423c8499090d1bb683e84990a8b00c48624399816e1a0c0dd832f0f3614ac1cc93f50cd6272c7a243998d2e1b9c291852b016e1a0c3cd907d096a4bcc8ed8e930a8a0e6234bc0b70d0606ec197879b25f61c0479481c10d2e41f437684b515e2272c04f80970326334c78c8d5b1ab3356470e8d6a95e34e1c83e4ab3a1aa3e1205bc68303760cbc7438afb0e8a02dca13483b95e20b4c4b740b7865e3a1c57d86450c963dac2b486af050e0cb43a286830dfe13a44a580b725fa1e6c4c5898d252206ec41d826122c63e7c1fc884315e62acc2a04f9f8f6234445798ab392e20c4c4c9483b89d215a44c6898b010e027404f8097030a063c5598f9f070226344c58afb12964eec9e787770466013441d908d26813e7e4bf84271a5e3e7612785dc95672bcc559903111813dae3418e8715f6192c19792fd03763daa05bc6450c96347405b832f1a2a4bf43a2929103764ef459c8f6b83464fd259cc6af16713a1e341832f1ed614ac97d865120c21934a1091731f3e080c67686ff1d0e027c04b941308de3e7400d4ebd9d7a0b7416d89689d0f) (ReplayFast.packedGroup 6 0x2f849774b6d97c22db273ccbe122451e9e5f087a68d7f2f8435f418197c20602302cbe10c09399e5f091009aff2f846bf444197c21102730cbe11cf1397e5f094469cbb2f84971471597c21c52727cbe1228105965f081648c872f843214e4997c23f62721cbe1285d11765f0845c8bab2f842ea4e3b97c2472a0c1cbe1030538e65f093209c2b2f848df4dfd97c251526f9cbe122b1124e5f084929bdb2f84a264de197c241526e7cbe125811bbe5f086ee99bb2f8466e4dcd97c244626e3cbe1273d0af65f082bc9b7b2f849b74db997c24caa370cbe10dc136de5f092b089a72f84269446d97c211b26d8cbe1216936be5f0906c92332f8448c4d9d97c239f26cdcbe11cf536665f08efe9b2b2f8475945cb97c2172a6c2cbe1230d35d65f0917c9ae72f848b74cfd97c233f26b6cbe122c135865f091369abf2f848944d5d97c24482695cbe1222d34665f091129a2f2f848724d0597c2434266ccbe12099334e5f09070941b2f845064cd197c23d2a667cbe11a0904965f0812499972f846654bbb97c23c0a552cbe11df91cb65f0872c83972f840e54849a04a10cc97245098a6207644228aa489d713ac8298849177614245db4c7f83aa40a25f3d1fb17cd02ae0ed85f5015646c4461429b9a2a3f5214cc2991b7a0a946ae8c7f0716357a14cc2990536079a177cbe105dd21c65f08749283a4f423d4c32f25f51e8e641870580d205da166c26103de17b2153c64b0c8a0ce20e6c27b063205240e6810702520b3443882a7055e1c1419f42a784f60c643d487a3054d09ae59781fb04d64f32663c9710596260a591c69d0b6a2c8a65cc1e30a4e3e1483194c7034132dea338260925f24bc7214c938a1242a2648c66b2049323e4d284bf1341320e0b38c8313363a144b84c83820e0424588406d80da3e5a62bc4af1711306e3a2864d0cd64cd434c8fbf29f1305e60b81ed0035305e005828108dd2f9e17391d497372f848688ef704652d4e264864d0d621ab49384b3987c63462587c26120e6210a444cb17161e22244814b0d842600f495b4b098482006a57bcbe10b064f4c378927f21f617340928c32954b2a941be8371196d2a96733838919711b567f493f1245105de6b68177070e35ca265ce9307ca146c211417782ee3efc6414177871235b20adcbe10b9e47840be94ed22964f4c2d98ede822702cc11d82730e42056a074c4fd0d4e052c0e887bf0f721dec3da880b286605dc7f284cb0daa3db4074811280df01bc7f24a4784860904a374a3f8656539a455c929124a178c489415b8476091c186815b03da006c0fe88aa937f1a4493147d5805e10dc06780d1070903c64df80f087fb0ff49654349a0f243a44a0406f869201bc3ea49cd8d3216da4cbd0d10d39227e3a09448912f027421793929107196468d86e090c342ec005913490bf4d9c13045b98b0a08b434885b88e53016402d88c08b733ebc39485b925b5206e1c48dee853b1b2414e432780f20f8c0508423033a0eba10bc22d042d0a76178829c84e3063c03c84cf21c209c49dd856f28e90a76193829c902704fc64b40038006039c74b42fd998e3742143c4cf1d260a1a144c28905fa28fc07a916a8fcb052485b83db24911e56083831f0559186601e8c7c89ef15d467685cb0dfd07ae0f5937885df13dc76540458f2a01120f5c2ef1055039e15280e70c3207aa3cac3bf1bd91e469f79108808b011469585df1d711e362a686e70a6d01163c68e9507aa3ad462b8389008a33423c6d3df1d5e035c66883891d291e165f0939a8ee7075ca82433386664f8a391c00b29bd17f639185fc8ee32f8468b445b8e8e116a398c72524391cae173803c861f19cca6540b981724cba0afc15f061d18a6197889683bb0c44314403383ba00ca38ac583241d0af639282bc8e07160c8a846bf805a392219bc33729911a362748cce8ae31dac2b84661866651022fec62b291915965f090148a97161c72743cd879a3972273c00d26591326326932c893b079428c931a88ab1e6c22a445b8d6249d222ac1e1013a02dc1158eee885f1f7c8cc43dfa2e6006a1cbc7310cc21c520b9c0ab02960e5c0b987730fb61f941ef870d085d01f61d9807d07590ff61fe84131f591136a7c82e887330e64533831f13d51026059947c87231f2c11a9038867302cc68e42f38932125c2cf83688573075c18f877123990a4e3a0873717350a16225949084e34384267856f2776111c8c1907084db035c022425787c6464a0f3c1e7191e0e246c241e79f7e36541c38d848367481c88583f70e3e12720c6c35f271d061e8ca905482fb160492885b7297243ea0b0c99719b101169398c4d007200ec971404183e62f9c8718041008a4b8a09dc00900f20582090ce8329e653c208bc3d51bf903c66d88de1052e36fa077c5dd1ac103b68108505139903ae230844c817b03b405e822b01cb039495b40bd817a49e2066cdd1070e377205ec11701de025c07580bd049e09640168087016e03c489f8e5d019a2a94584890104ae2c32066c0cd062e260417282d3040e2bf4661912681e303bc075824f04b203c208bc0b7022e0964075802d01de025c0c3817d03262f8409090631c9228346f14121816e00b4863819304ba085415c8c7b052622846dc8db308aa36da08bc0ef01d6093c12c83cd01e3288408b8c7a81df)) (q (ReplayFast.packedGroup 6 0x1f3440290f91e9e30c2563c46708d6301255cc46702dd2aa629e8539170d00de29f853d006d118e23185fc94db056c621815b0bfa15fc23383871386319c62d8a5d86e2314c785838917f129461ed8512940f14fc29d853d16e22dcc2198b6e93e730549ad8c36878b14ec29c83c526a5276e29d853917de2fc41e2936093870f041ce87d12259258e1c38c5892570f5c47ac37118951b2e1c38c6288a30e1c600416f88a230e20adc25d0bfa2ff412d8c190a7614e40ad8c270d9605bc23185170fde1f244958c1c82b709446098589183a15fc23388f51842056c1c38c2a91eb4d9489648a18e923e3a439c423260215346dc45fd988a17f47df838917f517f6634838718890e6e1df839a8b831c7c2fe82c285a3252c8939420841b0b44109803d03c20b24a10866d24c2004c04e81c501621284161820d0ac215ac0f88f49001617023ffc0451a79163e4508b03062e2cc21f6cd6d08820fb4212415786ce0d9468c81570b1d1e9e5d18ee917711dae15883c707b2114474844e783b64c42254cd7706f636021b3c91906cd0cb62858ec483bf258c0ef82db1551077e07f88f512c6075477f81df06761efc3dc876710160cb43a4805709ce031c563808d13e61e6c94784a915b5139e07f88f508222b1a254cad31d322b5a196ceeb12c5077e07f88f51dfe0c440ef87bf0ff62aa4a62831f064227cc56d86830e8a1e6c19686b326163cd47548ad50c46410427487911ea2270a0efc0ff11ea258c0ea83431e461cdc56a8adb0f36077a1aac6311f110bbe48c876a83bf21cc4f940ff81fe258c26081de826304c468541df95aa03fc177896305c22b5c4b687bd1022077c56c874923be4bfc56841df9dfa03fe0bd80b301fe00f493082ef03be53d47c187cb03e612a41aa82e109ce086c5de44e7816600f4930835505c208fc1288f2709d213cc3588bbf0e8a3bdc27344a98f960fe412794fe83bf05ec07f803d05de077c1fc8eb11759077e059926100d2077c21183551a9a04fc64e4355936e25d449e8e751335077e05991bb010e498475881df06aa25d449e89a90b5e0c7c92a43558e821dcc3de88110ffe0d5497f8b1c86ab228c129c4e929b1077e059926100d226e451e8b2d23f22dfc170805b063e3204642817722960d541298c8d04e6179481b8c8682f702cc07f803d24c20bbc0ef8eb129ea533c1fc8087095226e451e8bc5165a05ec5bf44a9908a1e9c4de899b0bc612a23d3c741108a0b843b987bf0f7a1dec40887ff0f4e4bfc5d3851116dd1ffe97f8a328f4f075c3a081791146320c5988f7b1639077e05980ff007a498442281df05dd0cfe4db93831475077e3d381df016600f49308fd70f7a20443ff84c1067d1ffe4db8ab90e990cfe170821b25fe07cc7c18ba085df03fc5288a85129e02cc3a0803d24c2277c19f8a83299e29c404382ef151214444518a5c85df00f475880b324c2533c1778087140e277c5428741129e276c52e817705b64924195814914d90cfe53880b3007a498450389df129e075c54287410826141c9a787ff0f820cfc57ac2db14b9281e4ef831f14b91e9e4dc84c11779077e0ef81d7136d18a678292c2895324f478889a884df2bd44c282cb12e9083e0f087df01ae1e9a089c45d003503fe314820f0622044c59e911d086203fc13782210622044c88e826f016607bc68e822309521f2c139927d237512a634d856b04a253ec5df426f81664f34137825129d103fe1888113167a447421882a71e12386c07f8f8309523efc8c98e3c895331cc11940ff816607bc68e86210622044c59e911d054e20fc0d18b671c3610c4110822301fe533c8d78b5f093212a45038b6081ff07b40f78f09012a093c07f87cb06ca159a59ec0b303c2004c04e842f0f4d083e3148f21041e08840094af585b60b4c57a420f9e4208843148f2103fa07ec10780690c523c8477a821f0d360a9c59e825917692cf605981ef1a3a188c30f856f03da46bc8cc940d28ce2cf41664f219dea18a479080b304de3e0c12791ba9e434f347df822b23713c166418a249deb18a477a843104d53bd670d82eb1dea3c0e1268dbe9deb02cc0f78d1d276a0bac70d91a5017608842b34dd7a37a25d255cd487137918a63148ab913e61154554832115b52ae63148873863e2aa2314c96303ae2b5c7eb87bf0ff62ae456a8ac710e63c847ef89f315b618a45694ab992c6075c56b8fd70f7a2044563840f15724aa42fa8ad10842499c77a8dd695732b5c3a089630bc62b6c22a89f3155201a416d810702ee1f941958ab89dff2b6477ec4c512c53bae2608ad49dc709ec6a14edf88b200a401680dc9db32cb48a48bc28c8702cc3bc80bb279a45d411d86432415324e4ef8a8319262a2275cd0610b4a13da17bc14905ed2f8678f82f7029228e2143cbe1050d09b65f0826c91072f84441499797c2265a27bcbe109ed16e65f085b884e32f84138428997c20a2243fcbe110fd3a1e5f08e86830f2f840c34eb597c247c222ccbe108b1048e5f0812294d72f8453542bb97c20aea6b5cbe11ad53a8e5f08ea282fb2f840be418997c20622248cbe1092101ee5f0807a9d672f8494e4eaf97c254320bfcbe102fd194e5f086529d2f2f8495a419197c2064274acbe123193a165f091769d072f849824d7997c235e26c6cbe11b1939f65f0949c9cf7) (ReplayFast.packedGroup 6 0x125c38f81bd09c601845db41a3806e027c13888b1000614ec29c84790346085414e83e3092a125c38f81bd09c62e3214ec8b1006e027c138800308f2068c10a829c842f4dcc38981a9070e1dfa10ac53f0a76071c1f18b7303273a2c38c8192838f1254a718496834730749b987130a7a2aa45c48b85213e047c38b874923022e2c9c089cb1109047e9b987131f764e044e583871f91027e01b82150006027c23c80031162173c0ad85870a7614f4935914b29421b642a18d5f07ca0f8c2a58de1023e2f244c48e3c823f000c379853d0a72427c08f81b50f3a2cd45ac889116d5027e00188b10b9e056c2c38037013e18847bc90c309b613746f083e5247e49fc00486831f61027e00185cf013e056e2c386e50bd9027e60e88b1000600dc0d183e502b60b3c2e78587013e1b646f0409f813e000a0d1c5cf0b0e150c2f6415b8b9e000c2c3926b0e8e1b640d1872c806f22c4001847b274e00dc1f283e3038e0d1c0ad8216868f1d5460e83d9116215340018ab9089e118c62484d50a3607ac74b8c5e842f000c458803707ca071c2a68d2b08f6085c1a541c7800611ec60e82cf116200dc1f183e500064e9c23d8c1d0eaa4ebc9c787190e3e194c0e383d90969071e45883e5183a000c29d853918c20d2c2c1844f038e0e945db403780064e9c23d834706e600dc29c853f175e2e8201bc00308f64e9c1b988b1068e125c0e2803686e70dcc1bfc42311610dce4588357a7d24c042a7854d123236e21a5cc1d070e319a1a3cc1d0a7e14f45ce835316e10b3e29e8539170e0d4c5d8429d8a7e14e45ba4271983a1d541ec83d718c90856001913f1dba22c460e875504e2085423c8f07053a2ce44954215859e000c60e88b1227e188c76e8215000e002401483470cda0d2c32d86b30e8a4d3471c83e507610d2e00185870b06319c1c58bf8868f188c81990d31e12161c9d88ccc859f000c60e88b104e21d541ec8003227e3b7414e8479059e002410a42cf8c463b747bc8677026e0b3c1f1849a859f108c1d88d3f1c710a7629f853b213e2e145b983e320e909c63118edd08f64e9c10a8029042e326c7838b38842f3d0c86984cb1cf907ae1b98c1c832f0e1c60e40358b0600d20c9c717109105be1158f6082b71bc404fc58721b901de1f1803f10e501ae5bd84bb133d01865ea84bd1391010628e815903c6066a01bc03108f6153c22c40358b9e43749e986d90dca34149eb935d0a860f946db402d8b0e49fc5f287750033173409240038bfa000c00c802d26c5006600c802d871200b200cc01900060d5c0ad85fd0a7614e45ff8c4318761b1c0358c3700f200d43f58036806b0d5c5ff85fd02b6310c0018c3b00d630dc03c86c7003214ec29c8035006f145c0b3802f014100d61ab8bff00321fc440e80bd0bfa1d3c458815b1886000c61d806b186e1b1c016853f0a7614e46028035186a0f8c2428ba1173e116c5d340358a7e14f401a837f068e30fc2c6855d0ffa18f4151867b042e30ba016c019000622c41ab815b0bfa14ec29c802d17fe310c61d8be90d8e01040358c3700f243b470b8c3502ce145c3f5874f006e0184608406b87864d42020c02d0006027a016c5fd08ce00b400c800300822fc403580bd181501ae0ad800318ca22c4012839b18aa01e487688f48083056c2fe806b004a01045fc83871f7e319a035c019005a0e1c0358fbf017a2f7a035c0bd1819006600c806b005a01dc458402d86ae11445ee4019803222c41ab804d07122ffc60280d901a200b49308bba813f4d8c2fe40418afe010203bc0d717c501061ea87ed0a250066080800311620d5c0ad853f0a724b7c2428019027e01045be806b070e01dc06b8fbf180101de5f883d517f101ae458835717fe035c5f4404183ca108498d84c51749006629f8539136e10844d44003916217f429d853d0a721f445288041013e3014235800301ae2fa409f8019136e272421989c0803314fc29d8421135614644d440038bfa294404f8c0508d6010400c815b18861f44017824f04b2028460a8c3100d601e403b80030fb230b43c981ea80ef01e403b89f2813f010490b87d080831f445288041180a1e1445840418bfa29440b78c3906961f8440c815b18862fcc61882590fa1006652885fd02b6310c2bd87d10a76064c0cb8c05186211ac36482a5008230e400c82ce808329442fe87d1032e30c40c98c0502b6310c1528167049e305414e8c2d013e025c04e8185031e22c413880fd186e006c9ad804112321f4c6088c350ea200da536c38906e22fd45f683e30b2e4fa46d74a5194a20e245f14a51916209b43e8c3570eab2ffc1c38c0107123efc5ee439b87361f448ec44519f7e11421abc8b10bfa29b460e802307b21d541ab8c2488c714fc29d8b7306e20f8c62443578bfa29b42318c1d004615ec1ec83570f921fbc5288ad10bfa29b42318c1d158e1b242bd83d91386308429d8539099e2dec5c6852714522e3c1c393730e263f22563c0230af60f641ab87c90fde294429d8539158e2b442678b7b172214945c64ad1870e318c7df838917e12b1e2bd89c3070e31647df838917dd2ae629f853d16f22dbc1f1938f29ed201629f8539175210cc5d044638bfa118c4028467187520162258a6d0bfa2ae42338ac701e6201461b90fd0ade43548c84805889614fc2e283c7220a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bd436e820f0c96188c374821521e634bc336832b051e002c07a81f12456446c95f420f841e085619590da841f083c10a8651138908563118659065644fca15420f9e0e0cac415408fa8f635546a08cdb1a9215f404741eb83b218a20e3c94505ba24d20e1d2a70b4a09242ba41bb8152139a0d9c3e906c906c63e18f448007000c1cb41a980061b0a0d1c0030ead065e0018780831b1ba436e872c830f049472f41699b36326a0adcd650dc1047e08f8e050792383208fc11f1bce0f3c6f5411f8796380201bc0370f3610ac0dd8380817320fc796409f9a92352c1df8d5480ef4a6c237406b8e8a2022030c82b1eb500de04e81e10f363bbc030806b032a14ac01b803d01a6083a035c06b227600dc3cd923c80d7078401e805d065e067a030c1e10f363bbc01e805f00ba0cbc6b84037813a1154a7f4023889e3762001c003006e2f8a001cfbf0006065c457400380061a5c60e8023000622b401b8bed01ae0e1c627822f00cd00de1c48c1c806b160c016c5970b6d006600c8d270059006687d8018805b3a8c36c81248033349c2c18c33003215d2001c00300470dc460e4003804622c401a80610a9e00dc60e875500060e1c5368077180e313c234806b0a32146c267802d15720f64629406b983a008c458803500c2153c1c38a6d00ee313c3aa8003023e0f6457b8c52806b008c01b88b1183a00d41c38371071230346038f0b17bd00d63aa8c1d006a0f6403088b100d6108404f406b80d600dc29f8b6f140e11fa04fc755183a00d41ec806100d6008c458853b084a0f941f180b9038e027ca7b8b7b0e9219ac21e8d8481731d5460e803507b2018401b853d170a2e2402081b3144d027e9b9853b03621c247e38193133e2d2c48a82d30bf100d660e803506961b2c03080030046173c0ad8fbb00d630743aa853b0a7a0f5c0b58a251452064c5134035804622c460e8003006a2972035c037013e3072011c037183a008c035809f88d21184605406b8eaa008c04f80b9073a1f5c3f78037183a01ac1c481691f7e2f7a05cc023013e00dc60e87550a7614e462a8c09017205ac28a87ef0f9240fc1c48c5902d33efc4ed406b983a1d544e18579006e318c1e28c0c804701840c3851b0a3213a401b8c1d00d60e1c01184691805008e3aa8c1d0782008c00186310e261c3c1cd8b830c1a2dfa035c061030e146c28c8037008222c42748c1d0eaa000c31893730e1e14fc0d481b10e12302405c806b18b60f645128b6f170605a421086d3115620dc1c4941e80d701840c3851b0a3230740358002830f1d5460e81eb023f01844588c1d26e61c4c29f853b035206c43848b7308422e3c48a838707123c6a05cc037183a11a46044061983a14ec29c8061017214ec29c8061176e14ec29c8061183a1d545c683d7031a047c0c3418d916214ec29c853f00c22eac1f1853d178e307400188f508ea4e3c9b8411f80c2047c001853b0a722e34620809e830f14ec29c853f00c2068c5d540618a7e14e40308b750a7a2e1c0c6818709d2047c45880030c621c3c3848217042a0fa414e90191e0e2d745a681c30a3e2e5c18e86d3105e1ebc17b827b1629070e00188b1023e061c29e853900c22e1c10a853f16ea0fa414e821716fa14dc3c688470d6209c40e1429d88ea1344246878d0e59085629f853900c22dd40c3811f1162000c10a847509a22df429b878d053a35945ca429d8a7214f45c3872d04e319ac5ca4215842e14fc29c806116ea14f45c3920707ee07149938214842f14e4030853f16ea14f45c381871162133c1f1938f23f9085629c91fc80c322c42118755183a0f640c388b1000608541d283e327a6018210ac755183a07ae1ec83c10006316c57b8962831b061c08f88b1183a000c29f853d0a7228ac5218a3512820d4c51d8475098a292c327938f279606341f194d2830f047c4588c1d000614f429c81eb042a28ac521809f04e20d4c1d283e5006a161c51d815b24d64c340c34215806e1d54613816b180507ae08f8037183a1d5429f8539146a2dd44d681eb07ae042460541eb806e14fc29c880508fe2e820d9c75526e61c4c0b58169189607ac7e4411f916200dc08f842b1ffa4e4a08fc003023e1bc42ef84e9183a18c49b987130e1e14ec384853903662f5c367883510222f4c1c3860a8367000c08f8521228d047e1bf8539034614847ed88b1183a047c3aa41a3916230743aa853b0a722e3408fc3c107b2316c1f1806186e2314a01bc8b100c2108c0d18061006e085404f80030eaa30741e083d918b61bc48878537023e0b3c2c38f0f16ae0d7c0d9421580c214e47ed81a3823e018401b80030a7a14e423d8479013e137c270871f037a40945c3411f80c200dc001853b0a72047c23d809f1719047e29d853900c22edc60e80b986a62e32030c037183a000c29d806108f611e404f80b9133e2e145c78f07042e0b4c5a540b98a7a1c1c26f81930e2e047c5c4409f983a1d541e083d718a9018601b8c1d0eaa000c03083c107b20f5c62d8c550de201ae1c3802d18b1018603093b9006e01a4440928880c314ec035403780c2068c01b80031a7e3eec0344061806e027c138853f0a722dd445883e307ca00dc04f82711552068c00180612186136c05c84b50cd6049484280291935018645883e3006e027c1388aa9034614ec29c8495271e) (ReplayFast.packedGroup 6 0x1bc4a0a8b6c85431974067845c853f0a8414f81e6885f0274217938a89b700649da86452741134e2588b268987432c6e141999e7e078c0ce8f41033112d64d188c1260e266224bcdd51ba20efc6ef4487934e3e344cf41938a32064a237c72911c62532234c5690ac616da231c97d1c8212bc59b4461a3f21c1222ac08d216111463a28c22888f271c25389d2887b4d2c47043f7962e261c553403b89da29cc01d8a9687af521449688ab0bc6528a1e7ce690793500454e850b15050f1601b8068871b0e3417643a9a4b604be0979472873b1d1c378855083934db40e489af080223321cdc41707fe236a1cbd17b1a6d0e062ec89c486ff25f42f1898085073f1c78384d320820a0c2a3942286e744cc7ba436399c635ec1ec8d8a86ab3444010434b9ac60d2c1c48c8086973efc6b183871ad10826a16820885cb4be457d42e385c60b944ad43478db61b9c39640219276131401042afa81e3d820c5c7452a05008601084c1127500865178a2b127628b4010818b11b228b43a082e103ae2d1c10d91ab13e207cc7c18a2283171d0449d87730f7a204497f91fb144500865178a2b127628b44ee8021055e09e40c582c905ce2804508827b142a0d2c49d896d0f72202c0f281d70e9219ac9ff91fb1f820fe451184e90bea1dfc2d393570c620d1c43788b31b221e5c75d91ed24161cb21a3ca011462216c98194310d4228a40af843d0cba4ada0c5c749068e289c3358f8f27a24ffc8fd8fc10b6616d40c592130e5a333c23a9404868f12bc49d42af92760abc16d8a00855f28b41a3893b055e28445f3834a855f24ec4b687bb0f56075c0948df7055e289c38893d127fe169c1fc877e868f079449d81d70e920b24173896d140228443dd81290f5637dc1578a270cbe1c2c38893ff23f63f041fc84e90efe169c9ab8631260628c443788b31b221e5c8f688a70e5900864ee8a2d145e28ac46c893b00420d1c25d84af144a4ce45134347804224ec02b841d03ae1d04164896d21221eec0d7876f0976051451281010f3a19347199336804324ec02b841d03ae21ac4368a31068e0b244b687ad0dda28043dd81af014a029c3b781450042040c3a9875b01210d1e518893b00ae10743a4834713e20d5450882d30f5a12ec25780a3144a289c3a18f8e86ab47ac1a5c4af144d0d1e49d8057083a1d0405487692122169c1698cfb14210c7632f860f0d0a177c1aa43018f9608ec78a42dd9bde1f3c6f242b784a23f5215ac03d19410a7696b93b3056a062e0fe818b036317ec211418b8e421c6c931858303fa164c3928e1f001a15d431081b10366062c9db910c836701a40f08ede836302d40598cca8317164c7df92630b0607f40c580d124c2164c7df92630b0615d431081fd137e062c81b921f001a387c127862309d606c477389ff02ee39bc7128e35052a46120d8d2631f7e164c2c181fd04b2062e2ba86210c46003470f871b0e4246648d7939309c6062c0d985090662057c7ae8255217206c20fec1e508421c6c14e82dd013a07f43bc82b52116190c2aa42b58b261c6c3928fbf29f2462c4e641fd85ba025404d80d1053a079421087251f7e0ad4a0a85bf276a486c92790852316098c0fe8301154a0ada15ac2dd01a2108404e829d03ca3efca7c8c1f212e422c15a826306022a9434f430183ca0c0407f8e4326d10c062258e3b1eb50b7614e81e508421c6c3928fbf25ba422c92794f90d310a767df871b0b2610840f28555053a378a167cfbf1bc50ade68580dd03da347a15ad327026346bc09a8130853b1c6c1b483652416004423a84d327d50a0671c83a90e92108a01dc505152100e6871803b007109c623e8d5d24e1012ea5784651a910126024803f009509261f183a92109085e714946e83074f9ca7b40398072060a0e5cafb1b85070e32586451a2a4d320b4d0411d75037e2c580de81c737b406980db1a76393a06fc0f50c46038c0da81b72296037c359828f229a0054204904702d236f4130416981be188c359828f00160a2c415914b01c6079407a803710c210dc1738f0717a232ac3d8831f143e286c261906e82c7041c18f817681bf058c07181e5036a03d43118c5101be093c9b393fd061a0b9c4158ff282c7038c0dc81b7036a188c6de8ded02c605a40e181cb05d60adc3968d2f2375072e07a914b02c605a40e186ff0b72038c0da81b71bda188c32685d51106326a0e1c7450e361c6407181b5036e37b40f281b903861d140f682ec83870bb411682eb05023b5c3118b090386090c2ba83631d6d05a60b180e3036a06dc6de83f903ca03d401b82c90c4644fc415828f05164534005801500220adc2049265049641cc9a6872d0ad2381c373816927e60daa0b4d075042d058e07181b5036e36f48a580f504c1038e8a5862301ea00dc0b48edb08ba393c6fa82b7056a1acc0e581470602058c124919901c6021c34f93671a160b9c32c821504e249340258df284e3188c173865907f203d401b82c923ea13a423a8f0717a232ac3a08f27248e518a124d1d1007905a63ea80b10c4603d41308c5104921acc121857504e21d14348816884e30bac17681ed0a51092607a8c5104c202bc3118249006e4994823907310c23a1411686e70f86272c5da4249881202cc6fa4217890e05b4a3142158e8e4a02107c0fd105638bc2cd844681eb)) (q (ReplayFast.packedGroup 6 0x9ac4a64279811e269c84a802106461d2416480e91346197c3888fc90b4e16bc34a894d0c620b9c24389831d1619944ce41a9811e269c16481f9212a008419180031182268c30d899911861edc399897104f2169c0d486070b72121c0cb85190d421b143708e0e84f3023c4d382c903f242540108323000623044d188c30f6e1ebc3dd87890c3626640ed80e91f92261c386896104d62534237821c84d70b9c58c89830a52264a028c051014e42420fcc0031182268c46187bd10221eec41180e9011e269c4d285ab255e1c44a2c89708007268c0fc8421133217d407481f704d6008484a89a5095a4abc4ce881710221f0419e82c925922d44720800284d707dc4d181f9084226642fa80e9011e269c39981d11f2a3f243db85a70b5626943a4849d1f82267c27486a70a7e065c318865f0d2907e607484e283ef023c4d3815b864225c2074c3f901d2417c01040e987f2268c20e88c127fe26940f2844b011e269c7ca832301d2267c28c8552824f1f2c4b0408f9346023c09392c905da02dc0d1894d134a16b425f85bf134221bc3614127811e1d1452d81270d0617ac2f4914b034635bc84d4127811e296c4b8874502b602dc010831f034619347c78127133a0cac4c993f90d95068e01080690d2d056e047894d134616bc01e815b006e1934348802100d2320c6c083891915056e0478a5b129a268c2d78741024e0c44197832b224a00844c987bd1022056c2f7915d0c2613a420c90b713421494641415b9346253452d8311224a1ef440892ff13321edc3d781d105d219b44b885af0e8a1d0487986ef0d421ac417b899f04f221d44cd815b09e226849af84210f3a11bc0db8fb92401056ea3690b6824f023c52d8971129a268c2d787450e824c2c38094e91d3e1acc274899f13260c4c89287bf0f6e1ef43da87af10221aac7fb92ff072a01c471885c913321f643c98237168e3cbc46083f91139023e0ad9397134a268c09380b7004225c418f8fdd011e23040e887bd1022268c3a0902f201a25844cc8f030f95056e4d18127016e00844b8831f1fba023c46081d10e8240344cc812b12c21f2c7c181ef066d04ae20e87bd10221edc79e87bf0ece1d042fb8f73214e2c2c1ae408f8256023c14489a10966266c60d8bca811f268c09380b7004204ac3a28971063e0304360826b12c2056c4d0886f0afe01a46418259049a096c047415b8a9210647e185a70ca504ae6478127016e1d1c94f89a5004207444d184e3084226642fa85ab272e1dfa093c9a3059207dc3cd8021113e1ef4408855102b62694093890b084226642fa92ae824f056c17588c102b626944d182c903ee1e6c010889f0f6e3cf43dd87a512e20c7c093831d1336320c31b84a30556267413c843b1a522d0c4b0412783ee1e6c0108971063e23048a589a30592227c3db8895133e21d44cd852503f2192432887af0f3600840e8874720c2225437f8f6909ee267c4c9820302963fdc78f823504f204ac1638961024e02a40d1431d83f2056c0fb85250f3600844d2855113460b2444f87bd10221eec4118741099206342d5831c8993268c2f792ae83f307dc3cd80210a4a25c418f815b05d6268c164889f0f6e1ebc3a3914b1f121be451f86a113260bdc13c821f058e06dc3ce415b83ee1d1c17389710512056c292864d22963e2426490d70d29056e16489a31182186c4cc879b0042227c3df877b1336452c0fc899f0d62056c22d42898f3600844b8831f13061d1c43781e50afe01a4641832b13260a24771455187f2268c0fb890b083a23020fbc9a3134210642ae89a105923c8c3df87fb13461d040fb899f275a266c2a889a5183651422a8c67b0aa243ba369c42b09c51b3e13491e48d97260c4d189710c2e48dc85991248007064c4cf886f134e1a9c7ca80030042260c82f8fc725ea47041018201220d0dee2fb81d712da1dfc3df837b11191b0e033846f19651a7e149903d134626844d388c112c20c847a6834083d3382c0f4469799060d2a329c69d0cd62f2a321c0370de605b401041a182da0684010435787c60d5c21142a181aa0a82227c47527d503ae0758e09089e37aa31ece490f8518a61698afc8c2f2bcc663460d85b62512214c429123a138a305d3c70f3d18167f48c9a866f08fc19b42ff8e3e0bfc73382c28bff365c6c1846b1d5517f604686ec8bb3090c18445d5a852166c7b045b9a35217ec2ff8e1e8ac315842b5866927d9166e2d987148b2701a40f084588b1b2c1c72b457f8f460082250cf610846326c9e887491a310ea61d484a08af3191c69781248abb00dc0104551964a0baa2a5c321040d150e55287710cba037229fc737270a50c229ec779193514ee01e805d229d0a2614480b31cf514e62f187330c6a14ec413860b0e1614e229dc6350e221c3441094588a733d54368452982923f4a28bc3d5194514562628a9e8a27016c4684509a3722172276c5830b6d138e2718fbf257d138e70183871bcd00b62c2802c89c3112c96f8f7f109d137e01b86f70dd61bc42f485eb215605f4976820701e2447c6a244dd8dd61b7c26e84df0b02357a26fc4df09ba38f42f585e90dd61b7c270842307d2378475b44e18dbe1bdc37886eb1b36185c29284e10a9e1e6c37586df1ae618141f486430849138633789c489bf0e0c72c44dd9f461bac36f8d050b02) (ReplayFast.packedGroup 6 0xc64294421b8d7648d20b4c47502d102ae1ff80aa841b19a44cb413b880204ea0fcc2e1043507de14f8d58812703dc04941a5854200f20cbc6bb0bb1065632684508073540401c417b81ea455a0b9c17b03bd056e15d9318829f1d14757414d9b6e363209dc4fb02e5003e007813a82330b6c15c410585924a92076ce7d21a503a62f58b6c8193021c34640a78e9215c2052c6250921024e24793552651024654f874125762a6c048879b13d2074404983410f7e1dec53c8105014a2a1c274851b152a0324a1940a581264aec54d80910f3627a40768105150e14341a98e6e81274aec54d80910f364e744f440919546152c4ac81d7154603a454f8091014e048a048d2bb153602944ac81d7153e1d041a087bd10221ee44058aa301da03a453c85e30a163a64969860f150e2a542f785f5012220e40ce8a7f11da024c35f936a81db03b408c8a86824f178c2858123a0464b4a08cc4bb12b103b618880ed14f2041654f92bb15361e6c4f48fdd0f7e1d9c4ac80e9020a23b498e9224820b4aec4378a9a81db0c440748a9f0e824aec54d8aa3014a25640eb83410f7a20440768a790bc64b4c30785f5012229fc21088ec81db4aec54d905f014903a60748a9e819304244ac40a5954627a454f8959014a0324074c40f14f103267ca87bd1022183c053c5e314f102964f49277154602944768a9f0646079474d840f0bc6400c52a80a708423872053c0a511da2a7c74d840f0646178c8018a550166144439b803d2376021c45185b0814b2a7c4198e9a812316ac060927700ce022402b879b1d4e12ec2578387259e2a342938193152a3a6c27c8cc4811302244ab408f8a722522044c5ab12b101b64ab805711d5014e14e8424809f268c00189a1011e013c4a389a700420c8c3a6404f811e269c0ad804f000626840368540809f014c11a80031342268c04789a70e6613a407685011336013c1ee85f5080e3c047f594350e0e1a842198993133a0c5c7e887bf0f6e1f743d7819705f2122c0d683e0809f023c4d38003134203b4029823502ce40f442a88571332022436686c51fa21efc3db87670f5e02944b880a71182526434f918913260be417a81ad029e053413d80cb13060074a5e8091129a013c3ac40a7814a021c04789a71346022436286cd1332000c4d08501133603b40ac84e900a608d40f08eb527163f8c6d383291b32264c11e81a512c1029604789a701121b1c36286cd1332000c4d08501133603b40ac84e900a602940f08eb5013a4e2c0cd8fe31b4e046467a8d99218e020ca1a40a5800626847e887b70f5e1efc3b38053046a023c4d389a3118252640648f4d035a258417c91891325022603680031342023c4d38501133607dc7e887bd10221ee440580ed207a268c39992d30c1e1c342d386d10c6219f44d28f871795014e02980032262108c2714053811e269c04480031342014c05284e901da14040ac899b1d6a4e4c08c8bcb22f20e9c20f40a580da000c4d0808f134e056c2a04053811e269c0ad80031182023c4d389a313423f447a68126800b401c06381ad014e029402982f9211e08dc13e80048113000c4d1808f134e1ccc0438089013a2304a4c80e9020a402c0934105810e022404789a71346027407488c1000626843669031024d03a646080031342023c4d389a3133212d484386cd1de50226001903d134602244cc91310bea07dc9694089810e000c4d089a30f9625842b9809d118101b600189a10832268a001c9a3011e269c39988570006266c07488c1083a076c0448123032a25842fb8971064218ec98a898720164c5c3dd87bf0f6e04ac2d587a50ece3cf416489a506ba3d6402882e700a61d7c0368983020a45920cac12301d2268c460841d09c6109404789a7297a2c643e58983132608d418b887d0f6e1ebc17a827b12e1048e07489a311821074271842503b6023c4d38733129a11bc2d78b4712c23e0c0f98a5b2401022607489a31182107427184250006266c04789a70646143c4d1841d1f2a1efc79b80890f72202c3998123202225c2091c08f134e3e543db8f3d0646268c20e885510ae1c3435486a50d46409c7e489930bc216a458c855f12c21e4c11c8f5881d303a421094a929e903a6001899b011e269c4d189990bea101427181950042143c7ca83230f7203a47e4880b129a169c2d589a50e924adc0f2805f01a601740918ed10c623d7c3508db9257106564d18999080a138c001899b011e07e40ca805f1f7e034c2c98ed11e72464c95c4195811e269c001899b133207e44b8863b064202744d1840509c6079493080b1032a225c7d3804109d22d6c42c82c9272e512c25041958062431407581951c4107e64d185f5011e269c4a6815b01d106a68db8a0c81d316bc20292ff1f92205c01087c1041a4492001c1f9272e06a400188c103b603a44d1808f134e1ccc84a80211f2a0c8c806899904d6258405f82791f921c344d18b190722264a13cc9a30b4e16bc34d8743129909ae04789a7212a00847ca81a9000623044d18b47025625320fcc1a9000623040ed80e9011e269c4d188c303f21efc84a876700420c8c135896106ba0e4c4c3426b811e23044d1861b060226620d4c003118203a404789a713460b24461861b0f6e1ef44cc87af102207e484a8021064609e40d48971204e400c962870d12c2))) (q (q (ReplayFast.packedGroup 6 0xc060ed873706861efc3da84f90d4e416c1e983c721461eb217ac2551249030e170892503b6030c77887bd06760c7c596411988220142061c92500aa030c0d7811916590a7e046829e84cb492412ac08d00a108a69e88bb283ff3a1c39641a5888e13045e7414583fe3e0a085c2552481040e3a292d9284d0386034925d069502b61958f7680a353dc5bf80ad122610743a0804f00ae014401080e10592424458881af02310386027805116220b6c0d1406f8f96077a028c0511f8a1e6c5c180ad1226015c3a48b7f083a0bd45888f9905b64c4c3d68b6f015212bc0ef8b790c064f4445085d5030d01467e2879b1706078c056891300ae1d240ed8b7f083a1d0444582c90f5a0d0c30d86ed00a22c447cc81ad035e1eec3df876f0f6a4c6c947814509d22dec085810300de048a056cb7f1f8a03fc02780ad0592038404e926716de10141bd40e1809e075c5bf8741015a0b241a187bb0ede03fc2fb82f51e0a060c1738b49025205141c783930efd02b60708b7f015a10145b783f90c2a0c5a070cb7f015a10145b780b507f2013c0eb80ff0bee3f140f282f51fae1edc79e830101c253d40f98229012a0dbc13281a5046a16f2180c0b507f2079407094f5012a06947df865d07063fb430b40ad81fe3f14271842116de0c64056830086333e647e2879b062f008418f8b1086033f14271842116de013c0eb80ff16fe3f5c4c387bf0b4e16ac3ee8b8106b64f445bc42f78b5e1ad217acfc514e200f402782f5122653d407f8b7f16de17dc2d78405110d0bd65bf82e1168e07e430d81df03e63e0c5b7405b85ea016c02c88c485eb239402b894e85bb32ec1c98e80809752bc0258dea8553162c9b341179e3220ac8e0947680db0d3408b82dc80770bdc8e2803b05ea0c0403682a88603149c2928300855300f415443018602279a154c2a913ce42544ea82ed19610aa617a8a7711d6059c0468c7724f20aa46444301954229dc53182f511d63ab44ab42f592ae0bd428a40b183c206fc05780b129ca066a17ac2f505ef2a1425d895685eb298c8e2874912ae4254437849d1f82279c5508a9309d21fe216bc28305d100ee01d8a7685730ae47ca41898b2e378a032c065083610744e74065919a1064465402380463742014c02900ca06245fb42539a760ccc6e74217965e08f410b41e98b2e30ca0bcc2d70e321fa475b81e903ee1c643f482f505ee094c18881f70e321fa417a852b0692395c2748eb7091a2f64a05848102021d0491387bf0ef605e40438e2b06ae4bca17bc52b0692395c5ec86f508f6502c1a58107063e3bb493689d085eb07dc38c87e905ea395c88d83e307790bd60fb87190fd2163416bc7190fd23adc337859f1cd909ae2ca8c3284bf17dc969425385ae137c0e041f78e321fa475b867715f507a6339866b03a716142db417389f250c20acc6fb09ba1bf20a8cb29140a2cac59886a70e6a1332064c1f71ab50246834946503d1023e90181de811339ac7138e7f076e39ca01dc0c9006e022401d850b12b623bc0338353011d00ee064803b079213a44a790930639023e02b8c988077056404785050192022401d873711d2076c40f8d0315322984731931502a24b4c3de8a7d0e1a17dc4088557225e294c30780910c62169c7c3903a82b3023c27c80890192056484a809102e6074c84a831c83a7178c45b89490353076c20b85570e1a4b320b9ca930326471a0acd0952841023e0649347212a023c048408981124d1c044803b079e0324274850502e605640e941739c9a2a64681815903c202746728fe328e206a4a5d801314a50226044817304a63a9c28592ce84a713a406481e1263505ce27480c903c205cc98d809082e7022433d82530a1605cc542894f1cb617dc2f191e284a7022454482e30cf60d4c2df82ed1c8d0226064909501220224047c4c512b502260649095012213a427c808f01120c5c0c985ab1515023e84a8091011e13144a9408fa12a02440ac81d3098a50844ab840f011d074e188938a8193097c0648a4d03a627ac27c825313c5074e12f80c90a2213ec0e98a9684bf032442889df0a222a220e9c0c9149a074c129c931098e12bc17b41d381922934288895b098e12bc17a40c989d20c04064850d04a6497c541831912aa097c474808d03a62a6440f90b11fba06b43df877b04d50c6618f8a6084d745540b8425f8d6209ac2f585e924ee0e8c6b7825f007a46643d98d9484d7065493b425384a609aa18bc5ab152509ae064850d04d623940468411150a253c02b8af50dd909ae27480c90a1a13ec18c83170326254413584ad01210c5e06484e90a1a13ec18c831d04d71ac43268195074609ac18b84390cd239b218ec4c501210c6654088e7082202344738a9312a6015c26286ed01220b2416993f914d1032606489310976277a064c0c90122131449840c986022794274931b036e21bc469935f07f21934498805700ce12bc4f088a126ae19ac993843505924d246ca8ced2206279c06486ec8603141c180431789264af49984301898224c217bc9e10326278a17aca9703262a3a15dd3f100350ae63f38fe685631b6c29842ab856233848ed867f0ffd0a862118eb50a6d0a7e2888f5306462052144d469284109e6331827884fb027405e427b88760baa13ccc772012335a00ec01d08bd09ae292847c8473) (ReplayFast.packedGroup 6 0x262c30b8ce10282129c4bb4139807a1f7c6f6805d01ae034c06d8fbf278a054c70f815f19fa04e467283b282bf0b9c101850882a700f43ef8ded278a175c2e986e102a604e4336828082a700f43ef8ded00ba017c06b80db003653946618fe302a613a4188815f1f7e38f488a898a82bf05e41fc84ef095606942f18aaa82b7191c327803d02f2017402f80d701a6036c7df819f05ce45b433691b91ec2197411483311a76057c9348ded02b64f142d282810ae908a607180d704c1067e01e822b007a038c0bc80d701a6036c7df8f6104a62be20bdc03d01c605e406b80d301b63efc84a826104560cc47b08cfb04a5038e071817926f5038e0bc858721ba094401e805d00be035c06980db1f7e038c76d817b219a17b42e6825b0612067c23d8d7113fe03320cfc80f033e076642d80cc82f705e49d040e382f2161c86e803d2296094402f80d70cda3404a68862301c505e60bc864502f61b648a58745041a39b20bdc03d02f2193406980db006e3efc115817b0dea0764322864d289e38ea0ecc0d719d6034c06d846d03b201420bdc0d701a6036c01b846d007a017c0bc93c30c961914204817b00ba09841148b09048234ec121826588ba494a114c0d702f2192c32293c3081200f4115864d01a6036c01b8e4f0f3e2c3c30b81a282f71b6c35986dd069e4f941304179807a08ac1a482290ca2192401e80d301b600dc236805d00be035c68e817b27860b041309489069e1b6c3738525084634bc13281790e590b0622586f5049a0b041a8834a85832bec0fb82c086a3339c6e4816b0ec105ee0bd8e4f08ba2c2413043498452192406980db0de600f402f805d04a23424727914b09be194401b846d01ae190c1a4930d1ca62bea114c03701ae20fc1a8914b0b0e433c32c8623278608a41a481a286a33c2441f803d00ba035c06d8bbf138a10846c891071d42508c0c183ad15f60bac8ed434f8f860682073ce3d1f7e370a029c3e500a5010e0218cf9071231ba021c56d00860f041ec80e709ba47841c48cac81cf15b49798e2b06ae32d2021c56d00864bcc71583571b85010e2b684dd21f647841dd8dc301ce010c8dd842481cf15b40be84dd0eea17346e191e107760fac0738749085642fc8cc85332026069449f825b06464c7a073cdc307d6160426e90a51b5a478471f87750b9a136c725927f274205f42e594950e62096c330828b263e38644ff80e703020d2a1a4c35119fe173c9ec834907a246ec1a6c3e31b850d261a883d11f7e2bc41a483d119fe0d447df84231c7a095ca6c90fa869333fc1e883511f7e2bc46c74343a9560b6416d894e867b34b474e846b1af50cde1bf804e85a70b7c49a82d313f90b7e16d82cb126d071e94981c705be1832199d15721ee08a2197c41913150c7630b886900a10c6e6b28cce821b48cc084810d14110c6623486af02490c5e3228d15199d03ae075805086030fd44e542f99e62224a17ad2eb10523bea141c80d1059099672a873b07e108de0188bba845318fc57d4171806e14ba044c0891e820d3a094c58325ed046625d804e81e7474c42780f325bd031e7c4869881873d6c07f408b932a0c5449e405586563da2002c005006e030a002c9b71656248c02a8b631782517444c889b0052014443e87bd10221edc3d787bf0ece1aa43a081db082e178c7cd912f25a618e431985f10be600142af808b0f2608dc17c81ad18fd030e014892300aa2d8c51d8b5f04aa2cac9d587bf0ef6052449181db02e2041c4db40558052248c02a81df165602a420e8741136e0b6c2fc4055963210a2014c029018e00ec061892513724e9403480550c3104568568050818f031c08a81190d8200a476c865700d24e940f34119822a2f0c39e89b9018624940148a3d178a2cb49d2831f08c20cac5b2814904c904560148115178a01044dc8029147a0b9c5968069274a2d5418f81cd02ee0cac5b24115937200a451e80c3124a2cb47568050805326e459680c3005200ec4928057006e2f1408c905d0f7e1edc3dc87670f5e202c25784c106ba2ecc5de81df23e6078c01b8bc50642030c3a4866b23d6045498d928f16aa10942748bb90c0650c418d872d0c622d94a078ff48233030c08c892481870a0c11489b903ae031c0618bc501fe2cb482e87bb0f7e1dbc3ee84c1095e2ef45d993ff23f62f9c17a83f917462d5451e901f02520df48e742f580a203fc3a493ff23f64a3c1fc87a6850747cc4dc4229937247cc02880c3178a031c1148bbd03ca00ec4dc81d70e6e0d0c2578bb30f6e3cf407f874927fe47ec5d18fc103ea0a0c5aa4229881a3afa063c0c71371030e4dc80c3018f0b6c59640c3806e28f40288b2d00d24e9418f81771e4a2ef43a389b923e612bc7e08fbd17661bd4335935703fa1bba020c069274a0d2a014c92505c201440618a3d00522ef420a8ebf05e900a60618a3d124a0154170821303b61e6c5e2873706861efc3b387b500822e8c18081ad0152077c18b83f9018e47cc01484af2296524c11443178f362f140f1917f0aa60fcc5dc84e9072a3f92180c2e1124a030c51e879b178a014402a84110f59030e0288925011a030a17ac037178900a649282f5005101060ed805510621004028402985c228f43cd8bc5010e0154028802917720c041908b2c8053014402a82131072010428e802904f1)) (q (ReplayFast.packedGroup 6 0x4984951816f06960104a22808e82df0034a3884b3068505b60068bbe82bf2194027415b89d201b203dc32300f5055e0fc82f703e63e0c56441538bc6013a09cc1e1001a3bba094c1e1001a017c7774119a912341a07dc00d084503de14e8e8c81bb041c010408183c2498404e81bf03350036006805f23320794210808105de378a040c42100be03dc06e808081ef03dc2df805f084203740948de281ef03dc06e842100be326c8bd894a81ef03dc02f800d01ba010c08c839301f504666598387195103ee06e805f001a010c09c40f781ba054c21083f9009e03dc01d8acb16ee12bc5c480fb0f321f7480f835901cd03ee7b381f503e647045a740f783ae25b43de881101ee29bc1bd8a4e81ef0bdc97f8ac481bb017ca7c815303ca108417680dd01ee07f466882e923923f1c320830505dd03de17681e5263603743a49357241a11d416b40dd83ca0bb498d815300be037407d81fd19a21a2c2688c5d1e8e004407b8ff1058e113207dc42103ca0bb43a4931b01ba055c68c836701f6317206ec11901ba055e02f8c9a823300340f2842100be46641b340dd85da037424e84210b4e4d0c9ba83ad05da42548a582c902a60034210805f07f231c4027802103a2315ca4b877e81bb0794176931b0e92452c006842100be0374028811903fa33449ba930118e1046664d8d1906ce1e5c26c81570a6903760f2800d00be046405780dc8233452c006842102b634cc9a183b1023234e43b58ec282b7108402f8da91935054e00681e500be4b7209ad4792799003606d800d013610da006c135001a108402f81530252056c0734129a6ea04a4450415b83fa026c04a81350e9203440f2815b19861704879415b801a252a0a9c74927a23d8468c8c9a827352cc7234135801a044e02f85bf256d036e02f92b6801b003402f94f8801b108402f800d010314f4119400da76607f402f809b012a0344210918b04b2093c12e808100220e5c00690491e82086c06d9375225606f4183830d0e2e2c8206dcc29197e35fc08b87170611003602f842101a2096404e808104ba462c00680d793fe3882006c1e5002207f46c8879d001a37342d981351389020604a808106da378a006c5b70e924f8418c800c81a745b468540c388021fd2056cd4502da04845074085865e2632040c09b29ea07946868cbf19a60bca03dc5110245017e03d80811f7e00f421892ed0d36081c02f898e80f73efc01e84310149017e0408fbf007a10c4976869b040e017c06980db2786096c6a28085006e11b202fc0811f7e035c01e807b08621a6c02f93c303de4bb410380a5131e47043938b39257102966e583871b81024e67982a3052e350a042c03d01ae01ec02f80d301b60984166914b274216242e683351ca64744147407f8f86014203dc081007a3efc03d84310d3501ee1288081007a017406b80d301b601ec4218f0101063b3c933854327b62efa03dd397010200f402f80d301b601ec22584591da101ee040807b007a034c06d80511c86197412083cd049a08ac6df407b81a6036c01b803d08da020402e805f00f6098c11e801b19a61204061407b815a034c06d8037007a0944236808120e6044c669865d00fe01ec0428093014a04e439d874703fd02168f784850a3e021439d8139849a53a2089c0ad20e6034c06d803701ae0944236808101c712047ad884300a102b601e805d00be034c06d8d3b015a09040894085a652123ca3f4081a786021404080e302f200f406b80d301b608ac2c58139085e0ccc2368cff034104e6069803d00be093402e817901021db431080850b161874115923b21ee18fc23880d701b604e424a849904ae107a09cc17f0f1d02160bc80810eda187c042803d049a48ec2c593c30456035c071865708960ccc09c81670ec104e61988d3b28cd02160bc80810cae11ec87b80e3007a017402f80d701b63efc6b882cd044208ac2c5923b066639548ed81d8810300f406980db010a05e479c808100ba3efc09c82e722da46e467d865d010601ec09b836b0e7504e606980db1db605e40429389007a017c22c8f390102038c02e80d71f7e08ac9e1858b267e09348dc93cd0c4252246b882750a6a0d3a042c03d1f7e193c0428749027235bc115869c827300f40429095010205e402e8fbf0ad2090c8838152810b191c32780811f7e53748dc80851f0204e470f4153866220f209cc03d00ba017c39d82450576437a042cfbf29ba3d848dc8647010200f4071805d00be035c06980db0ad2021409c81451e2e4f0c284824d02a629ac1208e4f0c15054e132801a82733efc80d93c310b902167df94dd2372020401e93f10cba020c04285a30e7502167df815a810302140bc8081271200f402f80d301b6116479c80e31f7e08ac0f793c3267e46e46b791390c4234ac18e88690f421d244c685e322e1021604081791e72021402880e3007a035c7df822b1c7a095c8ed4085810205e49c48f39007a0b240f793c31ade44e41374081807a3efc09c93f10cd619740428081050237b470f813702a642549e1815ba4b2108a0a9c03d01c605e406b8fbf04c2191c198816f1c6d021601e865d01c605e402f80d701a6036c73b8085083e34ec2368499066211d41a741398c9e191c14d844b007a038c02e805f01ae034c06d817b02b6059c3ef8ded0272340467e822b0ec2) (ReplayFast.packedGroup 6 0x158c024856900be034ca7c82330b6e017c06994f901ee0322069c56326cd03262b7856301a20124a3e800d013a4a8c06c8237012a026c00b80e900be0fe4a7c8d670466093c98c85a7032e03244ff83f727ba177408e86b90a650126069856301a2027406c823700be4d9c11194f9286e03442b1856f26ce347402f94f90446036474680490089034e2b78563013603640688017001a43dc9b391531a3a01240d880448093080406940458ade15a404e80d901a2003487393190422065c0b28423074a41aa00bc01700920bb406f821f0089037e00b8049016f0bac33b8034808b005c02482eb008a037c02f80b68093005c022864b0c8a012402280370c9a01a408086f501ce040402280170d120634699805f07de326a080c017008a1a243a280e90202041437f86b10d663984963410589960d1a080c045006e1934034801701be0b2400683f9020213a408281e502ee14bc9be89ca820b3c9c0cf4101808a00dc326806901cd03ee4e5857e81cf03a402580dd80da0142063d1e9033d02de09782c680930a9c14d8d15026a0ba201ac00d1d6d005e01a8049284202dc02280fb0ca2005c0639421001a037200bc0b7009200d4a1080fb008a003423d851f069602d407380e9002d03ee00683f90342068c79384e9018d03767a480b50695031e0748ffa816b013c01081072555012600680b7254601141fc864d00921c942f780b50082062c3bf40b5808a191432580491a2a00d4074805f129602d407a8d65025e217c8ce8288816b252c39292210b3a0412024c045006a017c024866d0d0e252c9684049816e011432680690c961d1401a80e9001a0634396885f0d5e1ac435982b100924f346ce869c809343c4839834e806b011402480350e8a193434e829d0b3501de05a849a806b0124022800d00ee00d484080b51d6d01de024805f008a03a400682330b1607b475b80b500ee4efc3bc83e906c20d7c8b4818d0e5a1b9c99284990b16188486185751f3a0d3a05ac05f026101de02f849b02de4212024c04500be1c6438f8b9b00ee02d457d867709da012205ac077008a1c6402f871f1736187400684ed1d6e08cc33b858b0672439c2b3407780be0114343866b00931814119404581f6017c02280c7059201dc0978049016a07dc1628f8b0c0902d60638045272e017ca1082c900ee04bc01b80e91e1a470488f820304023e2c0f78ced03da02d4195871d0df502d678680b501d240ac41583e31c0e0aac06c845d1b99031e02282c900ee4fe40244077808a0b2457d87451f1e0186006922e8093011416480e90092018457d8103129501860748049006e003453280e900920704022803700d20b2402f94211c3604bc1618f5b1056111482081011d3d0126022804915f60b2402f812f1c360cac01b8069001a018433b8bcc80c30184161404980921b8c02282c9001a03dc9a686ef0cd648ba024c745008a0b2407480c6808b03a4006805f07f2011403b803701ba0c440248d7d02664cb435884f323d104ce18883f909d247a206ec03700ee03a4006945b0e8a2efa03bc0e90f52011403b80e906221c0427480dc820345cc78681ed0e3903761fc8f2680ef01141fc91e909d23d8a024d1e909d24b9c83d404581ba0114006803701d2013c58a8b93004201244b6831f06961efc8a28bf70ef606fc3808f8906562d740e68b4d006201da06ec05f29f20114006803725460fe40278b9314ea055c2114049809e037458a4045806e03a4006805f034a06440809409032a0124a7c8d7d0396286c0ec8423053a0fa46668045149216bc530810712a904be099812e83b3017ca7c838d1afa1d1422681d90dc612120ecc00d084602d439d866d01d2341c06c809b012a35e436a9416809306540d2803701d200341de91db0136025421181d90e7607d49438a1b03963adc65f80492142342a0fac0d901a2147c19586ef008e390c6e641d980be0a741f48566832b064408081a527b6064408081a5006e03a4006805f1d26039ca7c844d1afa0e343a281cb0cda286c7248009090a1b8c4208bb481cf06547a083e301cd06560748d248323069401b80e900be06441a591450aca476c67f851f069a0eba0c8c1a5006e03a4006805f089a35f43368745032a072c50d81d903224cb48798e9303ca1e1442141e581d2027a0c8c1950e8a1b8c2428191228a18f20ecc0e90e024c2c0bb8785228a4f0468341cb865636ea0d2c0e9006e003402f81a11afa1d14a2d832b033e01a40d28d55165600a45b18a3b0e821f920dfc4e9162a013c01081a3020e50cc28f8b8c83673b4402841a5806e4e8c0cf852f2936027a0d0c0690696067e086833e82ff0d5c64d417b8aae0c843be4179993e145c64c416f812a46ba074c0db053a05bc15b85812296017c12e8523235e485407485e91d2a16cc2cb81ca81d3036c07485690ee903a606d8581053a0adc291914b00be09748d792150252466412d84db01d209440068c331a8e27fc8a58f63263e14cc648922e82df036c2c0914b00be16fc6c9908302de0ea44a5416f81b6364c02f914b1b8505b61f18c9a81d3452c0b6817902de1a6c2b080e90c0105be0b6816f0b66136c0bc805f0b12003412e80e9235e466486e8423054202d40d992df101e01420bcd14b053a46e20b7d14b04a2177c006805f07f2108c05a87cb0366)))) (q (q (q (ReplayFast.packedGroup 6 0x1c94009824f1faa189412c8049008a034406c8cd3012a027404d871f0e3203a402f8b9b057a08cc0f783090eee15d497085dc8093006c00980070b2a39440f785b6808b006c05b80068037001c38c805f00361a2434588668037001c39280130136034406c8cd3003624bc38c866b1b62189471d866d013a08dc38f80e900be096412781ef1ade177404c80450465006e00380130cda017c174894b1b8232541c58e511b95004e00386250e4a005c02f801b0166004c8008273279a0cc44ff823f0b4215d40f78585006a19b4226894b194d00d600b89ff0662017c6be94211b7d006e02f801b1afa00d4003800d2836017c33c8afb0acd006e01a801b00be001c336844d0d3500d6003859525aa001c01a866d1e321a2c074805f2332189400b8e23279204a419889ff04c2046430b931e806b001c2ca81d28037001c312801700361a1c7d9401b80be005c0038625267e11e423a808100ee46640748035003601244a5866d28410126392871f0e322e6c6e3858b0cda3e045ed8cb6806b1a243b6401b80be4b42003c05f009204e40038017001a017c00d80350a6e4edc29984d50e5a1d2c0bf8099824a4f6a048c33113fe05da041d243248900d6006801700be01248d7800701d2210c94b8bca8037001c0188477223e01a423d914500364f04317800d002e14cc08d87230092017c8d78423006a0e9404182c905a2388c34d4083806201a408d872300362ce402f8dc300624514034811b000e1c8c01a801b001a4edc9e0805f19a205fa00dc031000e01a422584770092005c074800d0182210c42d8ecd1ba2377c67483451ba9001e024801701d2003406080070f86006c03b803100d2046c22581a7148a37e46f58e0d068a33c203bc0e90f86008400b885b009e00341fc81050e0e031a00dc05f23320784930819b016215140754007800e012402f9199235e005c006807703c2498475a819b2716345c05780b1076a00c400d8545087e415c5df8017267e3fd47118ea480ef01dc2c280da80ef012400b809100ee020c7678099015a032406b8e2d12963c5402f9199002e03da06bc05f009246bc162859901b5032600b805f1a662c341268399176902b62b580170caa001c02f8049233246bc19c80df0191026603b8ecf010602442b5800700be01248cc91af002e02b419c80990193092c71680f6815b01dc76780830122001c024805f2332005c056844d01920acc10280fc8193017c048807701063b3c0568d7d089a15ac0038049235e005c00683f908125304163824b0606032484f40ad8ad6001c02f80492332005c0568e2d01ae102407ec24b01ef1af4a33937c81af252c00b805f0b3216747d29001066227fc65340ad800e017c02491af002e03a46c482c5223e081412582fb015903261648f1d041e4b7c6498cd1161901de048856b009203a41308017066201dc8e18cbd213e03f471686bd000e017c8d780c90caa035c06fc2e71aad035e00b86550cb6017c0f88009076215e40b640c9a13e15ac02f809903e200241d8830f06e50266a7c8d5680ef024402480070766451403b856b01ed01de00383b3228a005400b80910ad6003432d847f089201dc1af84228123001c074804900be466400b8575012218846da8ecf28320982048c00701d201242ba805f2332005c0488f2b1d9e098419893332422447c2414091800e012403480e90aea0e5402f9199002e00341fc809101320984198933324224dfc22b84eb02a2037c6e4409981d215d40488069002e0934056409180be466400b80e9059253e404c824d012227fc35b8269061502460348017001a0fe40488176813309843678330800f017c0249199002e00341fc8563000e0b240648e390e961a3c34994f91e3a07c47a4809925be2c3464940c98ade158c2b480e900be466400b800d0f86444408093c9079a032493080b12712035a064c3310191041600b80e900be0412080c0e900be46642b1856922221f0c2b78017001a0fe4080913d020b0204198834e8203013c2b78aaf06220ca465e8021018f2914a1c84ee800f15bc02f80492332005c074800d018e2abc9e48329197a001c3e18707009e291464f8d51027a3722003c0070092031c0f6805f23324f2408083ab213e38b407e83de820301242b78007018e017c8cc93c9155e32f400b81ed01ee4e2423f8bdb1e8e09248ea40f781d2138424280e799d6014206fce0f05463542063c56f0ac615a4074804900be46648d78017018e098419881e124c23ad40cd80af01624cfc2a2938d1b6a035e2708050818f15bc2b180070672017c0249199002e03a400682450bb6411c3e184e5079a09349c580c8800f158c7a485630092005c074805f010207c40038331069e176c13040078016001c2b785630ad2017c0249199235e090c9e4829b16820a32024c259013a005c074800d0092031c068809d01b208dc02f817701ae204c02740d7809203a402f8c971ba2125c74783e306ea374a069c04f192e04f46df40c9948a376a063c0c7013a005c94189fe818f216c2998f2d00d9024604880c68093034404e80d9046e005c00680490a6e02446ed85630ade196c0ee824313fd01262b19367002e032487b856f01a2027406c805f009234cc1739319032e4c22024c017009215bc068809d01b2025404d805f1ace4c640cb80d68193) (ReplayFast.packedGroup 6 0xdc25b893512de140c8754061940a0184581405d89f6017203bc1cf00ed050e38b8142829f09dc104414d9a661c0a0a1c72105fd042e335887081f30b6c3ca40f18ce244e2052c2e7002d011e9fd841d036101160d380e08033031c2714011813a00548a580a52852006412e8581002242643a488a10cce19a46b785d10b9e096c73681971f7e378c7108155008e01144ff8043101e06040a18160814b00647df81e91bc5006600a914b0d3600649768206803300548a5801104b603c200ac0150bd2161c8a584db1ad602741ce80c700221bc43728555036e362400c8afb1c79006636c86e50b0e0fa46f0814c802b4dec9d080192296005407c8136802b02742c3927f214a1804a6687491c2a17b42e693a10032425486e90fb002a00448a5820b161a0e6405281b5036e042c1448dbe814b452c0c587310512029207cc587214a00549a293a1003242f464d4015a29602749d0937b003233ea008c09d229600440a78cfb002a4a5407c815925f20e041474159802a096c87d85890022053c8a58cfb252a094459f911f286d03e69d08015a29600440a78cfb0f36447c00a862d1e0e22944e240158e8e452c0158011029e33ec2c4914b1cda096c1288675002a0a3c3598f7117363bdc0de87f6802b19d4005801528d607c2008c0f902b20a34145800b0022096c1288d0882b3452c3138623213218ac07c87471e32096c945815905aa530c7ad40f9a742096c2c4828d051603e4822414fa296053c33684db2131053e8a58c3304d611a42cc82c5036e1dd40be8fa0828b06fc16d823c826f00ac11940fb828a354a004c261208e002421b40ed8f3602de03c80b3805e0282006c0b704b21e6c292818d0a361d1c51f94e91aea35840598259001a06347658f5b1bae026414c8bb4816f1e6c00680b7026d02ce3cd800d034a1d1c05980ed016e1b6c69980fa81db02cc12c81c10132456a059c79b001a14940c68ecb034a146c3a380b31142110c34c869b1eb619b413784c281671b6c3cd800d0a4a06943a3820d01660da412040b38c8a192c37a80b3063603b47328c9a828b369427141379a661b9c36d879b034a03ee7418c9a81df012c02840b784b202dc017824f006e069468440b7855200dc0c69135005e093c10f81ef014234a403c80ef26ee00dc0c691351a5207646998259229602dc44a82eb0c9a1a246ba834700da07aa077c037005e028403c818d226a087c694813703b20964043914b0e4247d404e8895042a113c175922307f203ec8a582c9092e027c50e81b1011e1d040dd40b7816e1c7c07740b79a560d1c75c84f706be02da09bc137006e063489a827b05d21a243258645062e347468a8569028a06e40e2814f03f602da09bc037031a44d409b8d3304f64f2ca0881c2807300e40cf4241818e214a110c411081e03a2033c0c70442138a00dc01b00cd027600d809c80cb006c032405f8036017a11ec01b117908de00d83008457006c21e42298036247a110c01b07f5001600d800481c3006c070421b8036144a10bc01b0735084600d933a841f006c1eb420580360fb20e4c01b0391080600d88aa80b7006c02d41ff803622220fec01b064d02f600d80bc83f7006ca8541f780361d720fac01b1c2d079600d8e7883c3006ca2f41dd803652c20ecc01b24f1074e00d88de8397006c23741bf803623fa0d8c01b24b9069e00d8590834b006c871419f803649ca0cdc01b234d065600d907e8323006c48b418d803630f20c5c01b2111028600d80a082df006c4624165803623320afc01b11e1055e00d890482a3006c48041398036243209ac01b120d04ce00d88ba8263006c45f412f80362352094c01b11f9047600d88f28237006c47b411980362342089c01b1235041600d88dc8203006c49440ff8036243a07ec01b124d03de00d891081d7006c49040e980362422071c01b1171037e00d88fa81b7006c48140d98036235a06bc01b1195035600d88c681a3006c46740cf803622d2064c01b11f1031e00d84248187006c21340c18036232205bc01b085102ce6b294e88163057c0284067869621a423294a517d64c3c3108e450016005428e90c128c100360068c4c80c712a41b883871b0d00ae006802b00c600fc033822f257102be1788db2815b096412e870104b235140908b30814f0b847d4409d922e1b4a003c007085501760e88c4705720c8c1e3901c8037003400392be801b00347df853b070614ec003805d1f7e006c1b7405d801a3efc06a80cf2a0214ec9e18d0b066a0e0c30b840f1319006e9e1803d00ba001c857800d280e006c57d409ba842252c7b090f2813300bc21b408581323efc04240999a260e2463a4095907e3aca042cd31070e344a040c3891a2501de04680c280c3074418a834080bf3e0c2144049811a071a022c3cd1442216a01ac28d1d924a8200dc08524ce029a00bc1ed03de07ec10b40139a5a33242358c84801b138c003c017001a0fe4003801301b6169c00d8687006a02742b292a309023d6c01480ff108a261a01ac00701b6006c343866b0b2a004c38f871901d2017c01a815506d60d9493083e317ee038a01ac00701b6006c345805f1b86001c00d866d0cd6018200dc0070e32036c089871f03de357a009c01b0026027400387250e3e1c6412c824f008a00d43309285061219dc7a34045800e)) (q (ReplayFast.packedGroup 6 0x4b7c7ad86e3001a153c102804f26ae19ac1188cd1050e019c1f48c7080370fe401b8009062224f402782f90a1a13ec4da4013801600dc00480050e8a0044a148f8f0df2004c00d852500ca001c49f804f011a0964040401b800a1d1434c86670cda0044a1486f9282a3e3c01b8069032a13a400580090622013c2088015127a09bc17c4015800a1d147ad8285067a4304220815d23ce001a009c0050e8a1a64336869b001600dc00a8069009e3efc2088013127a09bc2fe8028802b00143a286990cda0044a1486f91f1e1a6c2928065000e3efc9178cae801700dc00480050e8a015c260800b0022096400a94290d361a6437c8fbf0cda006c29280070322262c657401b80d231ac0098254802b004402b80050e8a027400a85551f12457499681b70d2a1ab43578fbf02f200640798b5300a100663a285851afd0056004800b0022096404e82c909d2149400a83f9006e01a402b8009062212bc25d8051003603145934015802a12ec028400b80ae002400c8259000e00dc0108011001601a4114852504f1002e004832b0022001400380370042002c8ad8f89005605fca77400b800a116c01081d700120c447df94ef23de004c33183950016285c8eb8a388037001c004800526ae19ac7df94ef02f2014c3774019806e008400ac41109c5002e7eb802880130014005914b0382002496c915a801700240028011020500263a2800500224c2c0e094e90d6650a47fa8011086e02649d9800b001235844544005802a0014326803700d2012a00ac019002a1b6c37a8745018e359439681250cd6032c738803f1769006600a86db0dea001432680370e8a0064396812500d205dc02382dd280639c200cc0150de21bd4322864b0c9a00dc697806902ee006428d80890afd006600280370966043200ac0050976006c3258645002a34bc00c84031a2a1bd427480050266212c426897d12f625747a8803302a9006600d86450c96005469780370a36006449a813312fa25cc02781bf12f1006600d86450c9600546978037003a03645058a030816006200ec005094a191432580150036146c39286f50c9a042418a80770136007409a806102a1026e32586451a5e1c9437a864d163e018458040778a36005439286f50c8a192c32680371626272c030d1ed02d2346c3c88196803b01dc09d876316662cec3ed915f23d9006e18f8037000a006c25d8942803700dc01086450c96005469782170031005636d87450dea0054325817c802b005436d87450e5a19ac0028037160a006c24f8a1a80371b6c3a2872d0cd6005401b801d0c9635bc37090f30de21bd4002864d0a364c3c00d86e1198221a44e581250dc243cc169809b028a02340f680a118f1006e4e586f1009a287400d82d3028a105c9128ef10f7a4eac41d401d8c9a0f1200ac64b0db61d14396866b0dea001401b8313063e05f450c84a502b10016325864d006e1d140308115000a005437a801d002a13a405580610e8a001432686e121e600dc13781a1037a0382065ce831ce100560308745000a1934879826f0c9a018400280150e8a1bfc01b80ab0e5a19ac37090f3022a0c4403481a129020d2c763810703761eec4d987ab246e0cac0cf40ab8c9a018400280150e8a1b8487980ab0dfe09bc02882590ad902ae3268061000a005432587450dc243cc08a80370dea0074137805119ee03b4943401d82fa0602002c64d006e02ac2748005032a192c3228d2f002201843a286ff01ea0c4468a802903be1c9408a874106821edc79e801d020a044c0b78f67209607cc11a8555036a06dc99e82c701ee073407f401d8c9a02ac274864b0c8a004403087450dfe0c440148d1503be02a400e8051082e115200ec64b0c8a34bc00880610e8a02ac27486ff0622193401480371466078498383db00a1001632586451a5e00440308745015613a437f83110c9a345401481df0bde1c9408a80370c621b0495183fd000a1cfc0a3834104be261c08287bf0f6e15dc05490b10ece3cf4065826707b600720a3c31109e2141c7ee8fc920061efc3db85a70aee1f7479e93ed028e044c82887e32095051e1648fdd0f761e9405490b102d60ab2055c14901561934322864b1a2a00a40ef8d2f006e07447ee87bf0f6e1dec79e81570226412c11a8069036205dc0ba8f9301ea051c99e80f682af0524055864d0c8a192c0148fdd0f7e1d04697811504aa3cdc4518210829302ac32686450c9600a46978037020a28cc0f081db0e820d0498387bf0fba3f2c1e3805081571934322864b005234bc08a803702920414519805101560b6c49e4149863e0456030864d0c8a192c01b8745140a055c08a8311062a2c0c0be8d2f00222c7401486ff09d2052444a8051165206fea84807682fb43cc3968661048635ba0a4cb2b10f221dc0ab8d2f1a2a100c0ef802900663cea08ac64d006e281402880291fba1efc3b3897502ae105c02b922480c3193401b86b30d6205f45028157160600a43a080610f7e1dec86c8315029204520ded00f005105f60be87af0f6e1acc3268037032a00a40c08fd682fb1ac435986dd0d42193401b8069030205dc0cf817d17c20a540dd8dbf05ce1cac02d8c968377284c4c2419f932a041c50b418186260c7c50b417d84723f8451c4155806e12dc0aa81590a82140c27f802082b30c4c18f893882ab) (ReplayFast.packedGroup 6 0x8ea6e8d33256d003e007801d1f7e008c00f8092804700747df801f1a8a0934188858500223b4495f8f651bc6165c01680bb0b7650a4a0a8023114a336401481df02de1cbc09593148047388c01a85dd07c645ea00fc585045a06242dd401d80564ada007c00f0056384a00dc01100a5003e7df94571949001e18f82f88003000401b8007031a006a003c259000200dc007824f005e097405e8087003a06946848007013a149403689ca800f002401b81771baa007c05a8dd500a60ee4003401f80a6002401b85251bb60f0c010804f272e041c6df8b1701b62a9c10384371da61ce4805401b8002003c127802f28a6348c93e4001817a0964007804b0002027442d83cd0a4e078c7b740018096007c12e8053000207bc007844b049e096405e808702ee367c6e885c7004a006c3c387c50f9a02740308dd50742311c011802080c3096405e8177001e00bc00e81991972425401581fd07ce4a9c069404b84ba00040f7800f005e096405e8061092e012c00e406184ba00bc030801d00da027401780a100ea01cc0d2801f0002003c1278259017a153c2a689ff03ca43fc123830d1daa229443f8721022e0abc6e3848080c300040f7800f017a012e04e80238a4e4254918401f805e007c011801c803f138c12e80530002003c2258259017a0de4011885b003d008e007905f0139007e02981771ba2375401285e50f6208bc71040018552003c127802f04b2097405e8053004600046a28e51161a00ec03384e329ba007c5da86c9054a29ec6a4809f07aa02246a8401f84b202f46a294dd1ca2384a000c2a90046012c12e8053001e112c127802f04b202f400081e71a921b2400f809f07aa0f2c0308d50803f35042e38d490036007c0158c7c80030aa4011804b04ba014c007824f04b201bc0008df1004a112c01780770f0e1f1c40387c50f9a3be42be8dab0b8e02046ff8071181e09fc01083dd0a4e066c5d684e2810300bc00e80890a4e0ddc2714077877e0f2c6ff80618112138a00dc57d00c10006017802304ba014c154804b0d92025403b8259049e003c000809700f200bc02986c9012a37046d0857b00de13a405e80871bca020400d829300424acc3c5401b8a66014c4bf854d291e05047c7801a800302840b38000812b10dc5868a668003112c6e086810ab620743b28001027a00f464c40819b42379403880530b8e1b242bd84c70a3241243f1897f01860f741cf87d710062fcc4158de880ef0aa4007806f00ee0964017824f001e008c12e82a9009601bc02986c90102179c1e584e301120efc05e8095012e14cc7198481291e07941c3848f1f8e37ec52c84371b89025605085270139022603c93c1003a413c290818f27763cb422e8e5d0ade330c14840818b86171c2e28da300f20ecc03bc519013901be05e848480c33c4c3c3404b84b2012c7288ddc8097169c12c80cc80470974154800f0896093c12c80bd1ca20bf41c38472803727542f182e313b1003e12c80610036002401b80230b1600bc32c8f090c42003c297804a801f00dc00780a08037008c1278259009601dc00d84e300de14c4824823680df0204030804b004601ba00dc06100960204011858b049e00bc12e801b00df0614296858b267e3ce43108b56809701bc05e804a810301bc01180bd009614b42678d4f08a501be0178089003a018404a8ee1010200a4011825d00a6093c12c80871442014403785e307aa2da40578da0812b0224017803700390226044802304ba014c1278087006e01bc0ad805081130224011825d00c2162c127802f01ba006e29b852f0f1a1b6c061818d034a381c00d8beb0c4234bc6f0408984ba25fc028408184ba09641278023005e01446e88053010e125c1ea801d006e01ba011c02304b20184127802f017a00ac0408037012a0224710409580121fca044c02b01123d940454089805610dc95b408180460964030824f1dc201dc0408a210b1d020688e90490a6a3b0203bc02b04b23882011c06104b202f403b92b700c200bc12c80bd086e3d94639800918f64cfc0b08621004501de2c594dd278600f4a53822f1a7e011c8dc8afb107e3c24078406f80520144100820f0bc6138c5e080c3206201ba030c09d017a3b4403b8097006e09740298259017a021c01480510402178c20b89bd09c60184040809f027e05043764081833a0ebc1f1826d1bc5018612e807700a2096405e819d00c201b401e8f2d26864ada03bc07704ba09641278081011204844de8a41017a058c598408984ba09641278077010200bc00e80510a6a4ea424b4081805e02f4a7480090052021c0c6801d034a0144a298d0923ba125c04f81df01162d9c0ee8739015205042734077817a3b42033c05307f21824769949f01f5018612e82590e0202f4043806125be02b40908029059204043a084e7014602a492581de80c3097403083f9023e0142030c0bd25bd014e029881b1945014e6f7803d045e0e1c7084049800a53f2023cd2b012a002499f403fa5be039a019c049034d007603c80a0803717ec2ee4019800a1a6a005c00b009e104400c8007800e138a00cc037032a004c8a5800b000a1d1422d801b0f3a46b429281b71f121be434a86af003209c200dc03700d20024002801b009e09642088085067a023449e401b806e01a48a5800508b60b2400487450036))) (q (q (ReplayFast.packedGroup 6 0x14a011c23b000100660468b16802b17dc1ae878304323dca009c41d0442036a006c00703aa02a42fb809d0e82015c20e9065212215643b482c903e6169c9e88137095e297a003c09d000a004419b8052800b0094013854f236a009c3a38015000e001436d802e800f006400380130696003401380250022008c3a38f5b0d320a1c0198ce1272d00ce01380110a36008c3cd818d147e0b942214019802600340038027002a0094008851b0a9e008c3a3879b0e3e1c940c38f5b088237f46ba88a1277606346708060802700540068d331da10036012802700220054003802300a2003400c84e90f360bac0198311002619dc0364033801a005401280270022001c011805100320bb411382eb1a661e6ca7381771a1e022c5b3818109a50066004868b0027096437784cb19c1003600380230696386c13780051001001e3cd8023274a00542d380270a3600942a783f90e8e031c0038547011e17dc00682c9032a1dfa006c79b00464e940128027018e153c28d8747000e151c04785f72082081400a85a707f23c340d893a5032a004c57d877e800f008c3cd81b1004e011c0128015002213a41fc8019001a004c02d8c73098a3d6c4dd80068033008c3cd8027008e00547df8019008606c4009803300b50066011879b0362009c02380151f7e009400884e907f20b246998f5b000e53bc1ab8de2800f25d449e8195000d00563cd8015004e011c0088019001a00e4008884280730094013802b02fd0056013802500220064006801519c20d5c0314015804a009c063802307f2014401c8005295a4d5c45980148073008c0c14019803200e41a5939700720d2c0128027003213a401183f90f3600fc1038045038e46843a0831f28764c5201fc039069600640118e1b2432468201cc025004e006427480230f36011c9d2805b0b5606c41fc8195098a00cc461877f09721efc3888975127a3cc415282f4806712e470d4027804e008c3a3800900224ba2000c00104c1009e0088025018e009c01982250f36008c0348259007234cc01f4039804a008c03a80ee8067009c01980490462007a019c02700460bac02a8e88804f00cc01c80230e8e009c00288a100d601bc1a14027806600e401187470082009c0378e1a804f00e401391c115f5010601c802701ea0afc57d4039804e008c012879b06220104070819506761ef440880690696031c7c1800b011e40bc02d40278096009c0358f8b0096009c01c85a32571009e0028033004e0d2c3188311004600941fc879b032a010419d87410f761ef4411881100b64abc2d587110d09016e8b38206804f009c0028afa8097009c02580050dba33743a38f7d04ee326a025c7470df21abc22d8027029e01c2013c747251a009a01cc7470095009e01c82c301ea1d1c37c81430046116c8208067004e0b0c07a845700b60d0c64a406780720b0c07a87470406012e0f79256804f116c0118747236e009c724845700fd00e6336867700462712019d035004714940118067006600042b6403380e61494008805524de1d1c2aa81b700ce008c3248651004a031c69780050f362bec019804b1e1a36241618fe90632418464d80391a41019e03980230f3600840ca8525004a0fe43a38555002206e402a89cb005600149cb80670f761e9402786510c9218c464a81cb1a3a03e46e0838b07ed008e011807280eb05b43e140738f3614947b14071818e0092037c6f920ee115a036ce1b005206540378a37082e0be2012d3370f3600ac008802500e20004034806d1a6a17fc19e846708d60f4c66f4071804a4cdc3cd80690365009699b879b26b2004400286f5004a00046888355009e15fc18f91bc80db00a4207806900da00a42078085011a24f402b8cd480df03f40b784b101d501b60d8836280cf3bec9568b9880c31e6c9cb81a2809b0cdc2f1862880971e7c31f82bf0666149441f40478a4a02c201ad095006e011c01a89bd00ae040201ac01b008e013495f909503c600dc2ef8035059212ec4eb81190c3626c4027804b04fa00c442183e708b100d601a803700c212ec4eb81191186186c3dd812b13621eac4b587cb1f06180ca5e81f30216264409689c680c3011c01a803700c2260416589910cda45cc01b811903b6275c84a81e3014a25ac0958fd7062205845598c1680c300dc02b82db0271011e023802b00c2325425d9095006e0b6c59840618056425401b914b00a63264025827d004631b41ec8f3300a1012e95b8d33001e3b445984047805600dc84a89bd009e0d4c64c4035806e00f4023804b006a325416c8981006e00f4023804b006a0b8464a404ba12a00dc0254047a12a00dc023804b951212ec4ad4047859200dc01a804713ae04643a085af0c362d1c0ed92011362541c4b54047806e425402384bb0201011e01b9095006a452c02982c9007a4afc1fc84bb0052014497886ec806b016410d402f8b06357a012c04b006e00940fa802f0709009600286f10dea1b9c36d80250a3e467c41f84d70b16011c32c86230069012e012851f000a31ca01ac86324a5009676786f50de2001401a883f0a5600941304035806a012c3288170809700d401786db0dce05c432494b71b3601f2012c079004900d628d8525000a02e428d86f50de24e52017c037016e1bd4378826109961b9c37a8ecf0a3e011a012c0b304c1) (ReplayFast.packedGroup 6 0x16cc2da80050012001c00880010016000c0068d6f0446005c00980150e92006c59182df00d20244087826e801700140038011000208d4004801d0b4e088c0f6809d003e05144c68019083a3d642fb800a803f004400085b50cda1e7c523814d213100160038011003a16d42d9809d000a093412c822303da007c3a4866d273238e40789098803f263400c80530bc6185a00cc2db05962642001c0230005005e00b8002802b017c00140139f06000a006c23f0005002e79e82828007002c001800d098a037a006c00d000a000c0058015002600e200ac00b098a2b32009c013001a002c0019209003225b43dc880b03ae001c20b85e31d32049c0bd8ae303be064c56f4013801a00140058003000e0c8401c400d80162b9c001c0070016006475e801312d200bc4b2800512d6000c2f181a8801700bc00a8ac9002a000c00590950051002e00a80210032007c0ed800b000e490c7eb87bf0ece1eec3b7841d004a003400c402580ae31fc0d791cc803f047400ac01f004a046c00c840f0bc6009c097909503be004c28581d7002a048a013c5e303a201ea012c09d0032007c0058025004e077c00680191066076c2f1808320b627dc257819313e9009e00f80250032105c0ed800b0106049a012c019082e076c84a81df002a049a00fc00b0032007c0948ae9159e076c7eb841d0f7e25ac3b38057244a00d44fd400b800a002c08d401f86220024574803506220024041401980320094576401992ce00ec4fc803f004e0ca401b80070d5200640ef863b2606142c56540198d82001c1948967003e00cc84a8aeb003212c456e92f9043e343a013c03b13f200fc4b386c1008242545758007004e417431a87b9101612c456e8193008501064b3804103be12f4575404183be00fc01d89f90d8203240ed801f00661d2402082e7156a001c24480270c761ee4405928f00872b2c0b98ae08083259c3608007004e0b6c6df403f95ca13044b3403b92ce03240038ead159500e62628aee806f00dc56084c512bd00de01b8005158600ec4f78039000d00ee55f815f10662ada01cc037157e00143a490951586257c0ef832120ba18ec3dc880b20ce4a3c55d4037957a13044af40298976077a00fc213006600e402c803d00522b2c02785af014e007c15a4029813a00a401e80330072016400280371932014c1a983d503be149c64f4029813a001401c803300762bb401b8028807700e40198059013a001401d8acf00423e542d787bb0f120034170821c807700cc01c841d00b20274002803700a6178c4fd808d00761bb2006c96b001a24ca014c053159627e47ca8323011a14443df8f37079600a46e8403b85c225aa01cc11d019200cc04e80050252178c0298037a9262c32019c02f14a600f40028a570076293c2f1805329264ada017c549013900a61fc825919dd009e1908aec8037078c0c5401995d62bb455f81ab1569004e04e80050232013c00980c100320174067401382ca006c0098019019e009408c8007064a0594399802702de013c7ca85e30f72202c36b40278032033c0128119000e006c1fc81650a324d7c0688825009d004e00980d68037001c00c80cf004a046419281650036038c0a990028037006c08c8025800a027200dc019019e0594360801b009e178c28881d3032a048a00dc019019e059402781c90bc6144430180bf02ca1ccc00c80cf0f963ffc11a8ee50261006601b81190032019406b800706423ed40274019804e001408c800702ca00640b7909501a2054c2ab4019800a04640038321004e006400d863b004a030427a885905924be40a240258a3a001408c80070c76424c0124027800a04640b286a9026200640b7804f0bc642540d3800706421c344478110804b059422586c10cae1474008832d009d006e0b28153003618ec003401b81aa006c3a4801902621aa400a81650e661b4441b87b5085a4a3c060401b8946034200cc019065208ec0088000803300540b280e30bee0064027850b003603042078f5680370ca428e8dda8033059407185f701ae07dc308804e802b0c8400340138826013a006c833009d001e04e8007040e003401a800d013a001400c8007040e00a4558801b1302015c58d801514ce004c0088a0f011a1bb402984e3009a52f4063400d800e081c00c801b004a0034013801b154e20cc4f640278022009400c801300a6138c2f180c700422c643e58aff046a1aa481c4025800e081c04e80050022425401380248053003400d4027813a0014008805309760cda003c4c5000d0066013809d000a2d1400a803b003625f40178a0b064600640148033131a3d4c3df84af0ef62cdc0c98b3b09fa052c8568b1680670b9c2314019813a00145a2802f14160c8c00d897d00ae1cdc55680a900323fba017c09d12fa4254014c4bb0051005600d81db013a001400a8b45162e1cdc110802712fa0b8443d81ad09760a7c01490951415009e10384c512f9005610980150b7e2c3200ac0130426006c04e8005005e230c3de881104561bb400a808d0066009c5074033813a001484a8033066e12eca754033805e006c46187bd1022004c9624015842608ac00d802f11861efc3b380130f6e3cf43de8811002a2a9c02781ff2a0e07e2013c013004d00be1708006804f178c962401b81d20274002813901b6178c00d4025a9d6)) (q (ReplayFast.packedGroup 1 0x400e90972686160c2ba8597059d000e0008003000a00f40724005800600c400088410d35000e0078006800310c4000802b192a0e246e04001803a) (ReplayFast.packedGroup 0 0x158001256e00b46f140018006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28437 : (runProg 6 (evenMask 217) (s28437,get4 s28437 0) p28437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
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
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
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
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h36 h44 h76 h82 h86 h88 h90 h96 h98 h100 h102 h108 h120
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s28437 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3769,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z951,(R (R Z5106 u90 90) u102 102),Z951,Z951⟩,⟨Z2034,Z6091,Z2034,Z2034⟩,⟨(R u127 Z2850 127),(R (R Z7548 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4456,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1273,Z5293,Z1273,Z1273⟩,⟨(R (R Z2186 u98 98) u108 108),Z6736,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u44 Z3087 44),Z7715,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z459,(R Z4814 u90 90),Z459,Z459⟩,⟨Z1490,(R Z5524 u90 90),Z1490,Z1490⟩,⟨Z2360,Z6980,Z2360,Z2360⟩,Z3228⟩,⟨⟨Z704,(R (R Z4978 u76 76) u90 90),Z704,Z704⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5800 u102 102),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2568 113),(R Z7134 u98 98),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z999 82),Z5137,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2065,(R (R Z6371 u24 24) u88 88),Z2065,Z2065⟩,⟨(R u113 Z2946 113),Z7581,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4676,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1301,(R Z5311 u120 120),Z1301,Z1301⟩,⟨(R u44 (R u36 Z2244 36) 44),(R (R Z6803 u24 24) u88 88),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3124,(R Z7757 u98 98),Z3124,Z3124⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4883,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 Z1513 32),(R Z5562 u90 90),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2381,Z7006,Z2381,Z2381⟩,(R u127 Z3254 127)⟩,⟨⟨Z722,(R (R Z5025 u76 76) u102 102),Z722,Z722⟩,⟨Z1896,Z5819,Z1896,Z1896⟩,⟨(R u113 Z2635 113),(R (R (R Z7401 u24 24) u88 88) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1057 86),Z5177,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2130,(R Z6560 u98 98),Z2130,Z2130⟩,⟨Z2990,(R Z7645 u98 98),Z2990,Z2990⟩⟩,⟨⟨Z353,(R (R Z4742 u76 76) u102 102),Z353,Z353⟩,⟨Z1389,Z5452,Z1389,Z1389⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z6840 u98 98),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3177,Z7839,Z3177,Z3177⟩⟩,⟨⟨(R u44 Z581 44),(R Z4917 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),(R Z5582 u90 90),(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7068 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u79 Z749 79),(R Z5043 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1931,Z5849,Z1931,Z1931⟩,⟨(R (R Z2699 u100 100) u120 120),(R (R (R Z7502 u24 24) u88 88) u98 98),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3619⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4104 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5231 u90 90),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u44 Z2147 44),Z6667,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3025 63),Z7683,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4770 u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u32 Z1411 32),(R Z5500 u120 120),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2343,Z6893,Z2343,Z2343⟩,Z3212⟩,⟨⟨(R u79 Z659 79),(R (R Z4957 u76 76) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1809,Z5687,Z1809,Z1809⟩,⟨(R u113 Z2525 113),Z7107,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3380⟩,⟨⟨(R u79 Z786 79),Z5067,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2002,(R (R Z5974 u24 24) u88 88),Z2002,Z2002⟩,⟨Z2764,(R (R Z7521 u24 24) u88 88),Z2764,Z2764⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3817,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u81 81),(R Z5111 u90 90),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2039,Z6139,Z2039,Z2039⟩,⟨Z2871,(R (R Z7553 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z249,Z4508,Z249,Z249⟩,⟨(R (R Z1282 u81 81) u90 90),Z5297,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u44 Z2191 44),Z6744,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3101,(R Z7733 u98 98),Z3101,Z3101⟩⟩,⟨⟨Z472,(R (R Z4823 u90 90) u120 120),Z472,Z472⟩,⟨Z1495,(R (R Z5529 u90 90) u120 120),Z1495,Z1495⟩,⟨Z2364,Z6985,Z2364,Z2364⟩,(R u63 Z3235 63)⟩,⟨⟨Z709,(R Z4986 u76 76),Z709,Z709⟩,⟨(R u44 (R u36 Z1833 36) 44),(R (R Z5804 u102 102) u120 120),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z7150,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1006,(R Z5160 u102 102),Z1006,Z1006⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z6390 u24 24) u88 88),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u113 Z2955 113),Z7611,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4692,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1310 u18 18),(R Z5424 u90 90),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u44 Z2248 44),(R Z6819 u98 98),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3128 63),(R Z7766 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4888,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u86 Z1534 86),(R Z5567 u90 90),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2390,Z7012,Z2390,Z2390⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z730 15),(R Z5029 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1913,Z5824,Z1913,Z1913⟩,⟨(R u36 Z2653 36),(R (R Z7408 u24 24) u88 88),(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4064 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1069,(R Z5187 u120 120),Z1069,Z1069⟩,⟨Z2135,Z6579,Z2135,Z2135⟩,⟨Z2997,(R Z7650 u98 98),Z2997,Z2997⟩⟩,⟨⟨(R Z377 u24 24),(R Z4746 u76 76),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1394,(R Z5477 u102 102),Z1394,Z1394⟩,⟨Z2300,(R Z6847 u98 98),Z2300,Z2300⟩,Z3195⟩,⟨⟨(R u15 Z621 15),(R (R Z4923 u76 76) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5618 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2454,(R (R (R Z7085 u24 24) u88 88) u98 98),Z2454,Z2454⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z754 79),(R Z5047 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1935,Z5855,Z1935,Z1935⟩,⟨(R u49 Z2719 49),(R (R Z7508 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3637⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4120 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5242,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u44 Z2151 44),Z6707,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3049 127),(R Z7689 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4780,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5505,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2348,(R (R Z6948 u24 24) u88 88),Z2348,Z2348⟩,Z3216⟩,⟨⟨Z688,(R Z4964 u76 76),Z688,Z688⟩,⟨(R Z1814 u100 100),Z5692,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2530 113),Z7115,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3399⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5071,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2009,(R Z5991 u98 98),Z2009,Z2009⟩,⟨(R u86 Z2788 86),(R (R (R Z7525 u24 24) u88 88) u98 98),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z969 u81 81),(R Z5118 u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u36 Z2043 36),(R Z6255 u98 98),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R Z2883 u24 24),(R (R Z7564 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4616 u102 102),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1287 u81 81),Z5303,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2231,(R (R Z6779 u24 24) u88 88),Z2231,Z2231⟩,⟨Z3112,(R Z7742 u98 98),Z3112,Z3112⟩⟩,⟨⟨Z482,Z4842,Z482,Z482⟩,⟨Z1500,(R (R Z5552 u90 90) u102 102),Z1500,Z1500⟩,⟨Z2368,(R Z6993 u98 98),Z2368,Z2368⟩,(R u63 Z3241 63)⟩,⟨⟨Z714,(R Z4990 u76 76),Z714,Z714⟩,⟨(R u36 Z1837 36),(R Z5810 u102 102),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2610 49),Z7162,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3874,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1016,(R Z5164 u102 102),Z1016,Z1016⟩,⟨Z2108,(R Z6495 u98 98),Z2108,Z2108⟩,⟨Z2965,Z7636,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z331 79),Z4720,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1366 u31 31),(R Z5430 u90 90),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u44 Z2252 44),Z6825,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3153 127),Z7801,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4904 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5571 u90 90),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2397,Z7019,Z2397,Z2397⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z739 15),(R Z5035 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1920 u102 102),Z5839,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u36 Z2667 36),(R (R Z7490 u24 24) u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3591⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4072 u76 76),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z5215,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u44 Z2139 44),Z6592,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3008,Z7660,Z3008,Z3008⟩⟩,⟨⟨Z383,(R Z4750 u76 76),Z383,Z383⟩,⟨(R u32 Z1399 32),Z5481,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2327,Z6860,Z2327,Z2327⟩,Z3199⟩,⟨⟨(R u15 Z634 15),(R Z4931 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5623 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2501 u108 108),(R (R Z7091 u24 24) u88 88),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3320⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5052 u76 76),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1939,(R Z5860 u120 120),Z1939,Z1939⟩,⟨(R u113 Z2733 113),(R (R (R Z7512 u24 24) u88 88) u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4176,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1177 u88 88),(R Z5278 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2155,(R Z6721 u98 98),Z2155,Z2155⟩,⟨(R u127 Z3057 127),(R Z7694 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4801,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,(R Z5509 u90 90),Z1452,Z1452⟩,⟨Z2352,(R (R Z6955 u24 24) u88 88),Z2352,Z2352⟩,Z3220⟩,⟨⟨Z692,(R (R (R Z4970 u76 76) u90 90) u102 102),Z692,Z692⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5790 u102 102),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2535 113),Z7122,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3437⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5093 u102 102),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2024,Z6015,Z2024,Z2024⟩,⟨(R u63 Z2808 63),(R (R (R Z7530 u24 24) u88 88) u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3842,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,Z5132,Z980,Z980⟩,⟨(R u36 Z2047 36),(R (R Z6359 u24 24) u88 88),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u49 Z2921 49),(R Z7568 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z284,Z4657,Z284,Z284⟩,⟨Z1294,(R Z5307 u120 120),Z1294,Z1294⟩,⟨(R Z2238 u108 108),(R (R (R Z6796 u24 24) u88 88) u98 98),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3120 u108 108),(R Z7747 u98 98),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z503,(R (R Z4873 u102 102) u120 120),Z503,Z503⟩,⟨Z1506,(R (R Z5557 u90 90) u102 102),Z1506,Z1506⟩,⟨Z2375,(R Z6998 u98 98),Z2375,Z2375⟩,(R u127 Z3249 127)⟩,⟨⟨Z718,(R (R Z5021 u76 76) u102 102),Z718,Z718⟩,⟨Z1885,(R (R Z5814 u102 102) u120 120),Z1885,Z1885⟩,⟨(R u113 Z2624 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1048 u22 22),Z5173,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2115,(R Z6547 u98 98),Z2115,Z2115⟩,⟨Z2983,Z7641,Z2983,Z2983⟩⟩,⟨⟨(R u79 Z341 79),(R Z4736 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1375,Z5447,Z1375,Z1375⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6830,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u127 Z3164 127),Z7815,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4909 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u32 Z1619 32),(R Z5575 u90 90),(R u32 Z1619 32),(R u32 Z1619 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7026,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z744 79),(R (R Z5039 u76 76) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1927,(R Z5844 u120 120),Z1927,Z1927⟩,⟨(R Z2695 u120 120),(R (R Z7497 u24 24) u88 88),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3615⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4088 u76 76) u102 102),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z5222 u90 90),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2143,Z6619,Z2143,Z2143⟩,⟨(R Z3015 u90 90),Z7670,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z394,(R Z4759 u102 102),Z394,Z394⟩,⟨(R u32 Z1405 32),Z5492,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2331,Z6881,Z2331,Z2331⟩,Z3208⟩,⟨⟨(R u79 Z648 79),(R Z4935 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1765,Z5639,Z1765,Z1765⟩,⟨(R Z2505 u108 108),Z7095,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3372⟩,⟨⟨(R u15 Z765 15),(R Z5056 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1943,(R Z5869 u120 120),Z1943,Z1943⟩,⟨(R u113 Z2744 113),(R (R Z7516 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4395 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1235,(R Z5283 u102 102),Z1235,Z1235⟩,⟨Z2172,Z6728,Z2172,Z2172⟩,⟨Z3068,Z7705,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z449 65),(R Z4810 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1471 u31 31),(R (R Z5518 u90 90) u120 120),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2356,(R Z6972 u98 98),Z2356,Z2356⟩,Z3224⟩,⟨⟨Z696,(R (R Z4974 u76 76) u90 90),Z696,Z696⟩,⟨(R u36 Z1824 36),(R Z5796 u102 102),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2544 49),(R Z7129 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3455⟩,⟨⟨Z941,(R Z5099 u120 120),Z941,Z941⟩,⟨Z2030,Z6023,Z2030,Z2030⟩,⟨(R u63 Z2826 63),(R (R Z7542 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3774,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z952,(R Z5107 u90 90),Z952,Z952⟩,⟨(R u36 Z2035 36),(R (R Z6115 u24 24) u88 88),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2852 127),(R (R Z7549 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4464,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1274,Z5294,Z1274,Z1274⟩,⟨(R Z2187 u98 98),Z6737,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u44 Z3091 44),Z7716,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z462,(R (R Z4817 u90 90) u102 102),Z462,Z462⟩,⟨Z1491,(R Z5525 u90 90),Z1491,Z1491⟩,⟨Z2361,(R Z6982 u98 98),Z2361,Z2361⟩,Z3229⟩,⟨⟨Z705,(R (R Z4982 u76 76) u102 102),Z705,Z705⟩,⟨(R u36 Z1830 36),(R Z5801 u102 102),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2569 113),(R Z7135 u98 98),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z1000 82),(R Z5157 u102 102),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R Z6375 u24 24) u88 88),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2947 113),Z7582,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z300,Z4680,Z300,Z300⟩,⟨Z1304,Z5312,Z1304,Z1304⟩,⟨(R u44 Z2245 44),(R (R Z6804 u24 24) u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3125 63),(R Z7758 u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z510 u90 90),Z4885,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u32 Z1516 32),(R (R Z5563 u90 90) u120 120),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2384,Z7007,Z2384,Z2384⟩,(R u127 Z3256 127)⟩,⟨⟨Z723,(R (R (R Z5026 u76 76) u102 102) u120 120),Z723,Z723⟩,⟨Z1897,(R Z5820 u120 120),Z1897,Z1897⟩,⟨(R u113 Z2636 113),(R (R Z7403 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3976 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1058 86),Z5179,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2131,(R Z6563 u98 98),Z2131,Z2131⟩,⟨Z2991,(R Z7646 u98 98),Z2991,Z2991⟩⟩,⟨⟨(R Z374 u24 24),(R Z4743 u76 76),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1390,Z5453,Z1390,Z1390⟩,⟨(R u44 Z2261 44),(R Z6841 u98 98),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3182,Z7842,Z3182,Z3182⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4918 u76 76) u120 120),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),(R (R Z5584 u90 90) u120 120),(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7082 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u79 Z750 79),(R (R Z5044 u76 76) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1932,(R Z5850 u120 120),Z1932,Z1932⟩,⟨Z2700,(R (R Z7503 u24 24) u88 88),Z2700,Z2700⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4108 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1129,(R (R Z5232 u90 90) u120 120),Z1129,Z1129⟩,⟨(R u44 Z2148 44),Z6691,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3031 63),Z7684,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4775 u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u32 Z1412 32),Z5501,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2344,Z6894,Z2344,Z2344⟩,Z3213⟩,⟨⟨(R u79 Z660 79),(R Z4959 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1811,Z5689,Z1811,Z1811⟩,⟨(R u113 Z2526 113),(R Z7108 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3392⟩,⟨⟨(R u79 Z788 79),Z5068,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2004,(R (R Z5975 u24 24) u88 88),Z2004,Z2004⟩,⟨Z2767,(R (R (R Z7522 u24 24) u88 88) u98 98),Z2767,Z2767⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z965 u81 81),(R (R Z5112 u90 90) u120 120),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2040,Z6155,Z2040,Z2040⟩,⟨Z2880,(R (R Z7556 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨Z251,(R Z4593 u102 102),Z251,Z251⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5300 u120 120),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u44 Z2197 44),Z6745,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3106,(R Z7734 u98 98),Z3106,Z3106⟩⟩,⟨⟨Z473,(R Z4824 u90 90),Z473,Z473⟩,⟨Z1496,(R Z5530 u90 90),Z1496,Z1496⟩,⟨Z2365,Z6986,Z2365,Z2365⟩,(R u63 Z3237 63)⟩,⟨⟨Z710,(R Z4987 u76 76),Z710,Z710⟩,⟨(R u36 Z1834 36),(R Z5805 u102 102),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7156,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3866,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1010 82),(R Z5161 u102 102),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R Z6391 u24 24) u88 88),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2956 113),Z7617,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4696,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1311,(R Z5427 u90 90),Z1311,Z1311⟩,⟨(R u44 Z2249 44),Z6820,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3140 63),(R Z7768 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4898 u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u86 Z1535 86),(R Z5568 u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2393,Z7013,Z2393,Z2393⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z731 15),(R Z5031 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1917,Z5828,Z1917,Z1917⟩,⟨(R u36 Z2664 36),(R (R Z7410 u24 24) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3575⟩⟩,⟨⟨⟨Z139,(R (R Z4065 u76 76) u90 90),Z139,Z139⟩,⟨(R Z1075 u81 81),Z5188,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2136,Z6587,Z2136,Z2136⟩,⟨Z3002,(R Z7651 u98 98),Z3002,Z3002⟩⟩,⟨⟨(R Z378 u24 24),(R Z4747 u76 76),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u32 Z1395 32),(R (R Z5478 u102 102) u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2318,Z6849,Z2318,Z2318⟩,Z3196⟩,⟨⟨(R u15 Z622 15),(R Z4924 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5620 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2478,(R (R Z7087 u24 24) u88 88),Z2478,Z2478⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R u79 Z757 79),(R Z5049 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1936,(R Z5857 u120 120),Z1936,Z1936⟩,⟨(R u113 Z2727 113),(R (R Z7509 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3641⟩⟩,⟨⟨⟨Z194,(R Z4153 u102 102),Z194,Z194⟩,⟨Z1168,Z5246,Z1168,Z1168⟩,⟨(R u44 Z2152 44),Z6713,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3050 127),(R Z7690 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4781 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5506 u120 120),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2349,(R (R (R Z6949 u24 24) u88 88) u98 98),Z2349,Z2349⟩,Z3217⟩,⟨⟨Z689,(R Z4965 u76 76),Z689,Z689⟩,⟨(R Z1815 u100 100),Z5694,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2531 113),Z7117,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3417⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5072,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2010,Z5994,Z2010,Z2010⟩,⟨(R u86 Z2797 86),(R (R (R Z7527 u24 24) u88 88) u98 98),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,Z5120,Z970,Z970⟩,⟨Z2044,(R (R Z6295 u24 24) u88 88),Z2044,Z2044⟩,⟨(R Z2884 u24 24),(R (R Z7565 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z275,Z4636,Z275,Z275⟩,⟨Z1289,(R Z5304 u120 120),Z1289,Z1289⟩,⟨Z2235,(R (R Z6793 u24 24) u88 88),Z2235,Z2235⟩,⟨Z3115,(R Z7744 u98 98),Z3115,Z3115⟩⟩,⟨⟨Z483,(R Z4869 u102 102),Z483,Z483⟩,⟨(R u32 Z1501 32),(R (R Z5553 u90 90) u102 102),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2369,(R Z6994 u98 98),Z2369,Z2369⟩,(R u63 Z3244 63)⟩,⟨⟨Z715,(R (R Z4993 u76 76) u102 102),Z715,Z715⟩,⟨(R u44 (R u36 Z1838 36) 44),(R (R Z5811 u102 102) u120 120),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u113 Z2621 113),Z7169,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1021 u88 88),Z5165,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2110,(R Z6534 u98 98),Z2110,Z2110⟩,⟨Z2972,Z7637,Z2972,Z2972⟩⟩,⟨⟨(R u79 Z334 79),Z4732,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1369,(R Z5434 u102 102),Z1369,Z1369⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6826,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u127 Z3154 127),Z7806,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4906 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5572 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2398 u102 102),Z7020,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3266 63)⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5036 u76 76),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1922 u102 102),(R Z5840 u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2682,(R (R (R Z7491 u24 24) u88 88) u98 98),Z2682,Z2682⟩,Z3598⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z4076 u76 76),(R u36 Z154 36),(R u36 Z154 36)⟩,⟨(R u86 Z1110 86),Z5218,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u44 Z2140 44),Z6595,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3012,Z7663,Z3012,Z3012⟩⟩,⟨⟨Z386,Z4751,Z386,Z386⟩,⟨(R u32 Z1400 32),Z5489,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2328,Z6861,Z2328,Z2328⟩,Z3200⟩,⟨⟨(R u79 Z645 79),(R Z4932 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u36 Z1723 36),(R Z5624 u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2502 u108 108),(R (R Z7092 u24 24) u88 88),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3321⟩,⟨⟨(R u15 Z762 15),(R Z5053 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1940,(R Z5863 u120 120),Z1940,Z1940⟩,⟨(R u113 Z2738 113),(R (R Z7513 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4184,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1179 u88 88),(R Z5280 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2156,Z6723,Z2156,Z2156⟩,⟨(R u127 Z3061 127),(R Z7695 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4804 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1455,(R (R Z5512 u90 90) u102 102),Z1455,Z1455⟩,⟨Z2353,(R (R Z6957 u24 24) u88 88),Z2353,Z2353⟩,Z3221⟩,⟨⟨Z693,(R (R Z4971 u76 76) u90 90),Z693,Z693⟩,⟨(R u36 Z1821 36),(R Z5791 u102 102),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2537 113),Z7125,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3451⟩,⟨⟨Z917,Z5095,Z917,Z917⟩,⟨Z2027,Z6018,Z2027,Z2027⟩,⟨(R u63 Z2811 63),(R (R Z7532 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3847,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z995 u24 24),Z5134,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u36 Z2048 36),(R (R (R Z6362 u24 24) u88 88) u98 98),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u49 Z2932 49),Z7571,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z285 86),Z4659,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1295,Z5308,Z1295,Z1295⟩,⟨(R Z2240 u108 108),(R (R Z6797 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3121 u108 108),(R Z7752 u98 98),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4876,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1507,(R (R Z5558 u90 90) u102 102),Z1507,Z1507⟩,⟨Z2377,(R Z6999 u98 98),Z2377,Z2377⟩,(R u127 Z3250 127)⟩,⟨⟨Z719,(R (R Z5022 u76 76) u102 102),Z719,Z719⟩,⟨Z1892,(R (R Z5815 u102 102) u120 120),Z1892,Z1892⟩,⟨(R u113 Z2632 113),(R (R Z7309 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1051 86),Z5174,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2116,(R Z6555 u98 98),Z2116,Z2116⟩,⟨Z2984,Z7642,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4737 u76 76) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1381,Z5449,Z1381,Z1381⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6832,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u127 Z3165 127),Z7817,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z573,(R (R Z4912 u76 76) u102 102),Z573,Z573⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),(R (R Z5578 u90 90) u120 120),(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7032,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z745 79),(R Z5040 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1928,Z5846,Z1928,Z1928⟩,⟨(R (R Z2696 u100 100) u120 120),(R (R Z7498 u24 24) u88 88),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z3616⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4092 u76 76),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z5226 u90 90) u102 102),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2144,Z6623,Z2144,Z2144⟩,⟨(R Z3016 u90 90),Z7671,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z397,Z4760,Z397,Z397⟩,⟨(R u32 Z1406 32),Z5493,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2338,(R (R Z6887 u24 24) u88 88),Z2338,Z2338⟩,Z3209⟩,⟨⟨(R u79 Z656 79),(R Z4936 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u36 Z1770 36),(R Z5675 u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2511 49),Z7096,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3375⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5059 u90 90),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1944,(R Z5870 u120 120),Z1944,Z1944⟩,⟨(R u113 Z2745 113),(R (R Z7518 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4400 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1236,(R Z5284 u102 102),Z1236,Z1236⟩,⟨Z2181,Z6729,Z2181,Z2181⟩,⟨Z3071,Z7706,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z450 65),Z4811,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1478,(R Z5519 u90 90),Z1478,Z1478⟩,⟨Z2357,Z6974,Z2357,Z2357⟩,Z3225⟩,⟨⟨Z697,(R (R Z4975 u76 76) u90 90),Z697,Z697⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5797 u102 102),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u49 Z2546 49),(R Z7130 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3456⟩,⟨⟨Z948,Z5101,Z948,Z948⟩,⟨(R u36 Z2031 36),Z6027,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u127 Z2846 127),(R (R Z7543 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3810,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z961,(R Z5108 u90 90),Z961,Z961⟩,⟨(R u36 Z2036 36),(R Z6131 u98 98),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2855 u120 120),(R (R Z7550 u24 24) u88 88),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z244,Z4492,Z244,Z244⟩,⟨Z1277,(R Z5295 u120 120),Z1277,Z1277⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z6738 u98 98),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3093,Z7717,Z3093,Z3093⟩⟩,⟨⟨Z469,(R Z4819 u90 90),Z469,Z469⟩,⟨Z1492,(R Z5526 u90 90),Z1492,Z1492⟩,⟨Z2362,Z6983,Z2362,Z2362⟩,(R u63 Z3233 63)⟩,⟨⟨Z706,(R Z4984 u76 76),Z706,Z706⟩,⟨(R u36 Z1831 36),(R Z5802 u102 102),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z7136 u98 98),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1004,(R Z5158 u102 102),Z1004,Z1004⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R Z6379 u24 24) u88 88),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2952 113),Z7584,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4684 u120 120),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1307,(R Z5419 u90 90),Z1307,Z1307⟩,⟨(R u44 Z2246 44),(R (R Z6805 u24 24) u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3126 63),(R Z7764 u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4886 u120 120),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1519,(R Z5564 u90 90),Z1519,Z1519⟩,⟨Z2386,Z7009,Z2386,Z2386⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z726 15),(R (R Z5027 u76 76) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1911,Z5821,Z1911,Z1911⟩,⟨Z2645,(R (R Z7404 u24 24) u88 88),Z2645,Z2645⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4036,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1059 86),Z5183,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2133,(R Z6567 u98 98),Z2133,Z2133⟩,⟨Z2992,(R Z7648 u98 98),Z2992,Z2992⟩⟩,⟨⟨Z375,(R Z4744 u76 76),Z375,Z375⟩,⟨Z1392,(R Z5473 u102 102),Z1392,Z1392⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z6844 u98 98),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3185,Z7851,Z3185,Z3185⟩⟩,⟨⟨Z586,(R Z4919 u76 76),Z586,Z586⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5585 u90 90) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7083 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z751 79),(R Z5045 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1933,(R Z5851 u120 120),Z1933,Z1933⟩,⟨(R u49 Z2706 49),(R (R Z7504 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4112 u76 76) u120 120),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1151 u24 24) u31 31),(R Z5233 u90 90),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨(R u44 Z2149 44),Z6695,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3037 63),Z7687,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z405 u88 88),Z4777,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u32 Z1413 32),(R Z5503 u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2345,Z6899,Z2345,Z2345⟩,Z3214⟩,⟨⟨Z669,(R Z4962 u76 76),Z669,Z669⟩,⟨(R Z1812 u100 100),(R Z5690 u120 120),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2527 113),Z7110,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3395⟩,⟨⟨(R u79 Z793 79),Z5069,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2006,(R (R Z5976 u24 24) u88 88),Z2006,Z2006⟩,⟨(R Z2776 u22 22),(R (R (R Z7523 u24 24) u88 88) u98 98),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u81 81),(R Z5113 u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u36 Z2041 36),Z6159,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2881 u24 24),(R (R Z7562 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z262,(R Z4600 u102 102),Z262,Z262⟩,⟨(R (R Z1285 u81 81) u90 90),Z5301,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2229,Z6746,Z2229,Z2229⟩,⟨Z3108,(R Z7739 u98 98),Z3108,Z3108⟩⟩,⟨⟨Z475,(R Z4825 u90 90),Z475,Z475⟩,⟨Z1497,(R Z5531 u90 90),Z1497,Z1497⟩,⟨Z2366,Z6990,Z2366,Z2366⟩,(R u63 Z3238 63)⟩,⟨⟨Z711,(R (R Z4988 u76 76) u120 120),Z711,Z711⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z5807 u102 102),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2594,Z7159,Z2594,Z2594⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1011 82),(R (R Z5162 u102 102) u120 120),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2084,(R Z6411 u98 98),Z2084,Z2084⟩,⟨(R u113 Z2958 113),(R Z7633 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4704,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1314 u18 18),(R (R Z5428 u90 90) u120 120),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6821,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u127 Z3151 127),Z7774,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4900,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1536,(R (R Z5569 u90 90) u120 120),Z1536,Z1536⟩,⟨(R Z2395 u102 102),Z7014,(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z732 15),(R Z5032 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1918 u102 102),(R Z5832 u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2665,(R Z7424 u98 98),Z2665,Z2665⟩,Z3578⟩⟩,⟨⟨⟨Z141,(R (R Z4067 u76 76) u90 90),Z141,Z141⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5189,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u44 Z2137 44),Z6590,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3003,Z7657,Z3003,Z3003⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4748 u76 76) u120 120),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1397,(R Z5479 u102 102),Z1397,Z1397⟩,⟨Z2319,Z6854,Z2319,Z2319⟩,Z3197⟩,⟨⟨(R u15 Z630 15),(R (R Z4928 u76 76) u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5621 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2494,(R (R Z7088 u24 24) u88 88),Z2494,Z2494⟩,Z3317⟩,⟨⟨(R u15 Z759 15),(R Z5050 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1937,Z5858,Z1937,Z1937⟩,⟨(R u113 Z2731 113),(R (R Z7510 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4155 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1174,Z5251,Z1174,Z1174⟩,⟨Z2153,(R (R Z6717 u24 24) u88 88),Z2153,Z2153⟩,⟨(R u127 Z3051 127),(R Z7691 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4782,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5507 u120 120),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2350,(R (R Z6951 u24 24) u88 88),Z2350,Z2350⟩,Z3218⟩,⟨⟨Z690,(R (R Z4966 u76 76) u90 90),Z690,Z690⟩,⟨Z1817,Z5704,Z1817,Z1817⟩,⟨(R u113 Z2532 113),(R Z7118 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3418⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R Z5088 u90 90),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2013,Z5995,Z2013,Z2013⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R (R Z7528 u24 24) u88 88) u98 98),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3831,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z978,(R Z5129 u102 102),Z978,Z978⟩,⟨Z2045,(R Z6311 u98 98),Z2045,Z2045⟩,⟨(R Z2885 u24 24),(R (R Z7566 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u86 Z276 86),Z4644,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1291,Z5305,Z1291,Z1291⟩,⟨(R Z2236 u108 108),(R (R Z6794 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3118 u108 108),(R Z7745 u98 98),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z485,(R Z4871 u102 102),Z485,Z485⟩,⟨(R u32 Z1503 32),(R (R Z5555 u90 90) u102 102),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2370,(R Z6995 u98 98),Z2370,Z2370⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨Z716,(R Z4995 u76 76),Z716,Z716⟩,⟨Z1871,(R Z5812 u102 102),Z1871,Z1871⟩,⟨(R u113 Z2622 113),Z7171,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3877,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1023,Z5168,Z1023,Z1023⟩,⟨Z2112,(R Z6535 u98 98),Z2112,Z2112⟩,⟨Z2978,Z7639,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z335 79),(R Z4733 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1370,(R Z5440 u120 120),Z1370,Z1370⟩,⟨(R u44 Z2254 44),Z6827,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3162 127),Z7812,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4907 u76 76) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5573 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2399 u102 102),Z7021,(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z742 79),(R Z5037 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1923,Z5841,Z1923,Z1923⟩,⟨Z2688,(R (R Z7494 u24 24) u88 88),Z2688,Z2688⟩,Z3613⟩⟩,⟨⟨⟨Z158,(R (R Z4085 u76 76) u102 102),Z158,Z158⟩,⟨(R u86 Z1111 86),Z5220,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2141,Z6615,Z2141,Z2141⟩,⟨(R Z3013 u90 90),Z7665,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z390,Z4753,Z390,Z390⟩,⟨(R u32 Z1401 32),Z5490,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2329,Z6867,Z2329,Z2329⟩,Z3201⟩,⟨⟨(R u79 Z646 79),(R Z4933 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u36 Z1725 36),(R Z5635 u120 120),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R Z2503 u108 108),(R (R Z7093 u24 24) u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3324⟩,⟨⟨(R u15 Z763 15),(R (R Z5054 u76 76) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1941,Z5864,Z1941,Z1941⟩,⟨(R u113 Z2739 113),(R (R Z7514 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4356,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1180 u88 88),(R Z5281 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2168,Z6724,Z2168,Z2168⟩,⟨(R u127 Z3062 127),Z7697,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4806,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1469 u31 31),(R Z5514 u90 90),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2354,(R (R Z6958 u24 24) u88 88),Z2354,Z2354⟩,Z3222⟩,⟨⟨Z694,(R (R Z4972 u76 76) u90 90),Z694,Z694⟩,⟨(R u36 Z1822 36),(R Z5792 u102 102),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z7127,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3452⟩,⟨⟨Z922,Z5096,Z922,Z922⟩,⟨Z2028,Z6019,Z2028,Z2028⟩,⟨(R u63 Z2814 63),(R (R Z7536 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3848,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5135 u120 120),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u36 Z2049 36),(R (R (R Z6363 u24 24) u88 88) u98 98),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2940 113),Z7577,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 Z287 86),Z4660,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1298,Z5309,Z1298,Z1298⟩,⟨Z2241,(R (R Z6799 u24 24) u88 88),Z2241,Z2241⟩,⟨(R Z3122 u108 108),(R Z7753 u98 98),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z507 u76 76),Z4879,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1510,(R Z5559 u90 90),Z1510,Z1510⟩,⟨Z2378,(R Z7000 u98 98),Z2378,Z2378⟩,(R u127 Z3252 127)⟩,⟨⟨Z720,(R (R Z5023 u76 76) u102 102),Z720,Z720⟩,⟨Z1893,Z5817,Z1893,Z1893⟩,⟨(R u113 Z2633 113),(R (R Z7399 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1052 86),(R Z5175 u120 120),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2122,(R Z6558 u98 98),Z2122,Z2122⟩,⟨Z2986,(R Z7643 u98 98),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z344 79),(R Z4738 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1382,Z5450,Z1382,Z1382⟩,⟨(R u44 Z2258 44),Z6836,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3166 127),Z7831,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z579,(R Z4914 u76 76),Z579,Z579⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),(R Z5579 u90 90),(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7034,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u79 Z747 79),(R Z5041 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1929,(R Z5847 u120 120),Z1929,Z1929⟩,⟨(R Z2697 u100 100),(R (R Z7500 u24 24) u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3617⟩⟩,⟨⟨⟨Z173,(R Z4096 u76 76),Z173,Z173⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z5228 u90 90),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2145,Z6643,Z2145,Z2145⟩,⟨(R Z3017 u90 90),Z7672,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z400 u88 88),Z4761,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u32 Z1407 32),(R Z5496 u120 120),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2339,Z6889,Z2339,Z2339⟩,Z3210⟩,⟨⟨(R u79 Z657 79),(R (R Z4952 u76 76) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1791,(R Z5676 u102 102),Z1791,Z1791⟩,⟨(R u49 Z2515 49),(R Z7097 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3376⟩,⟨⟨(R u15 Z767 15),(R Z5064 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1977,Z5955,Z1977,Z1977⟩,⟨Z2750,(R (R Z7519 u24 24) u88 88),Z2750,Z2750⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4408 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1241,Z5288,Z1241,Z1241⟩,⟨(R (R Z2183 u98 98) u108 108),(R (R Z6734 u24 24) u88 88),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u44 Z3085 44),Z7708,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z452 65),Z4812,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1479,(R Z5520 u90 90),Z1479,Z1479⟩,⟨Z2358,Z6975,Z2358,Z2358⟩,Z3226⟩,⟨⟨Z702,(R (R (R Z4976 u76 76) u90 90) u120 120),Z702,Z702⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5798 u102 102),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u49 Z2547 49),(R Z7131 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3458⟩,⟨⟨Z949,(R Z5102 u90 90),Z949,Z949⟩,⟨Z2032,(R (R Z6047 u24 24) u88 88),Z2032,Z2032⟩,⟨(R u127 Z2847 127),(R (R Z7544 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z962,(R Z5109 u90 90),Z962,Z962⟩,⟨Z2038,Z6135,Z2038,Z2038⟩,⟨Z2860,(R (R Z7551 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨Z247,Z4500,Z247,Z247⟩,⟨Z1280,Z5296,Z1280,Z1280⟩,⟨Z2189,Z6740,Z2189,Z2189⟩,⟨Z3099,Z7728,Z3099,Z3099⟩⟩,⟨⟨Z471,(R Z4820 u90 90),Z471,Z471⟩,⟨Z1494,(R Z5528 u90 90),Z1494,Z1494⟩,⟨Z2363,Z6984,Z2363,Z2363⟩,(R u63 Z3234 63)⟩,⟨⟨Z708,(R Z4985 u76 76),Z708,Z708⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5803 u102 102),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2572 113),Z7142,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1005,(R Z5159 u102 102),Z1005,Z1005⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z6387 u24 24) u88 88),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u113 Z2953 113),Z7587,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4688,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1309 u18 18),(R (R Z5422 u90 90) u102 102),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6818,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u63 Z3127 63),(R Z7765 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z512,Z4887,Z512,Z512⟩,⟨(R Z1525 u22 22),(R Z5566 u90 90),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2387,Z7010,Z2387,Z2387⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z728 15),(R (R Z5028 u76 76) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1912,Z5822,Z1912,Z1912⟩,⟨Z2647,(R (R Z7407 u24 24) u88 88),Z2647,Z2647⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4052 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1063,Z5186,Z1063,Z1063⟩,⟨Z2134,Z6575,Z2134,Z2134⟩,⟨Z2994,(R Z7649 u98 98),Z2994,Z2994⟩⟩,⟨⟨(R Z376 u24 24),(R Z4745 u76 76),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1393,(R Z5474 u102 102),Z1393,Z1393⟩,⟨Z2295,(R Z6846 u98 98),Z2295,Z2295⟩,Z3194⟩,⟨⟨Z618,(R Z4920 u76 76),Z618,Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5586 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7084 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z752 79),(R Z5046 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1934,Z5853,Z1934,Z1934⟩,⟨(R u49 Z2707 49),(R (R Z7506 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3635⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4116 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5234 u90 90),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u44 Z2150 44),Z6703,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3045 127),(R Z7688 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4779,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1429,Z5504,Z1429,Z1429⟩,⟨Z2347,(R (R Z6947 u24 24) u88 88),Z2347,Z2347⟩,Z3215⟩,⟨⟨Z671,(R (R Z4963 u76 76) u120 120),Z671,Z671⟩,⟨(R Z1813 u100 100),Z5691,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2528 113),Z7112,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3397⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5070 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2007,(R Z5990 u98 98),Z2007,Z2007⟩,⟨(R Z2778 u22 22),(R (R (R Z7524 u24 24) u88 88) u98 98),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z967 u81 81),(R Z5114 u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u36 Z2042 36),(R (R Z6238 u24 24) u88 88),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z2882 u24 24),(R (R Z7563 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4608 u102 102),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5302,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2230,Z6747,Z2230,Z2230⟩,⟨Z3110,(R Z7741 u98 98),Z3110,Z3110⟩⟩,⟨⟨Z478,Z4831,Z478,Z478⟩,⟨Z1499,(R (R Z5551 u90 90) u102 102),Z1499,Z1499⟩,⟨Z2367,(R Z6992 u98 98),Z2367,Z2367⟩,(R u63 Z3239 63)⟩,⟨⟨Z712,(R Z4989 u76 76),Z712,Z712⟩,⟨(R u44 (R u36 Z1836 36) 44),(R (R Z5808 u102 102) u120 120),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u49 Z2598 49),Z7161,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3873,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1012 82),(R Z5163 u102 102),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2104,(R Z6455 u98 98),Z2104,Z2104⟩,⟨Z2961,Z7635,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z328 79),Z4716,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1364 u31 31),(R Z5429 u90 90),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6822,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 Z3152 127),Z7800,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4902 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1546 86),(R Z5570 u90 90),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2396 u102 102),Z7015,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3264⟩,⟨⟨(R u15 Z735 15),(R (R Z5033 u76 76) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1919 u102 102),Z5833,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u36 Z2666 36),(R (R Z7489 u24 24) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3589⟩⟩,⟨⟨⟨Z147,(R (R Z4068 u76 76) u90 90),Z147,Z147⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5213 u102 102),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u44 Z2138 44),Z6591,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3005,Z7658,Z3005,Z3005⟩⟩,⟨⟨Z380,(R Z4749 u76 76),Z380,Z380⟩,⟨Z1398,(R Z5480 u102 102),Z1398,Z1398⟩,⟨Z2326,Z6859,Z2326,Z2326⟩,Z3198⟩,⟨⟨(R u15 Z632 15),(R Z4930 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5622 u102 102) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2495,(R (R Z7089 u24 24) u88 88),Z2495,Z2495⟩,Z3318⟩,⟨⟨(R u15 Z760 15),(R (R Z5051 u76 76) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1938,Z5859,Z1938,Z1938⟩,⟨(R u113 Z2732 113),(R (R Z7511 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4168,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1176 u88 88),(R Z5277 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2154,Z6719,Z2154,Z2154⟩,⟨(R u127 Z3056 127),(R Z7693 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4783,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,Z5508,Z1447,Z1447⟩,⟨Z2351,(R (R Z6952 u24 24) u88 88),Z2351,Z2351⟩,Z3219⟩,⟨⟨Z691,(R (R Z4967 u76 76) u90 90),Z691,Z691⟩,⟨(R u36 Z1819 36),(R Z5789 u102 102),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2534 113),Z7119,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3434⟩,⟨⟨(R u86 (R u82 Z903 82) 86),Z5090,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2015,Z5999,Z2015,Z2015⟩,⟨Z2806,(R (R (R Z7529 u24 24) u88 88) u98 98),Z2806,Z2806⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3832,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z979,Z5131,Z979,Z979⟩,⟨Z2046,(R (R Z6351 u24 24) u88 88),Z2046,Z2046⟩,⟨(R u49 Z2920 49),Z7567,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z281 86),Z4652,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1292,Z5306,Z1292,Z1292⟩,⟨(R Z2237 u108 108),(R (R Z6795 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3119,(R Z7746 u98 98),Z3119,Z3119⟩⟩,⟨⟨Z492,(R Z4872 u102 102),Z492,Z492⟩,⟨(R u32 Z1504 32),(R (R (R Z5556 u90 90) u102 102) u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2371,(R Z6997 u98 98),Z2371,Z2371⟩,(R u127 Z3248 127)⟩,⟨⟨Z717,(R Z5001 u76 76),Z717,Z717⟩,⟨Z1873,(R Z5813 u102 102),Z1873,Z1873⟩,⟨(R u113 Z2623 113),Z7172,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1046 u22 22),Z5172,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2113,(R Z6539 u98 98),Z2113,Z2113⟩,⟨Z2981,Z7640,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z340 79),(R Z4734 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1371,(R Z5445 u102 102),Z1371,Z1371⟩,⟨(R u44 Z2255 44),(R Z6829 u98 98),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3163 127),Z7813,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4908 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5574 u90 90) u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2400 u102 102),Z7025,(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u79 Z743 79),(R Z5038 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1925,Z5843,Z1925,Z1925⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R Z7495 u24 24) u88 88),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3614⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4087 u76 76) u102 102),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u86 Z1112 86),Z5221,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2142,Z6618,Z2142,Z2142⟩,⟨(R Z3014 u90 90),Z7669,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z392,(R Z4754 u90 90),Z392,Z392⟩,⟨Z1404,(R Z5491 u120 120),Z1404,Z1404⟩,⟨Z2330,Z6879,Z2330,Z2330⟩,Z3203⟩,⟨⟨(R u79 Z647 79),(R (R Z4934 u76 76) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1737,Z5636,Z1737,Z1737⟩,⟨Z2504,(R (R Z7094 u24 24) u88 88),Z2504,Z2504⟩,Z3325⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z5055 u76 76) u120 120),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1942,Z5865,Z1942,Z1942⟩,⟨(R u113 Z2743 113),(R (R Z7515 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4393 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1181,(R (R Z5282 u102 102) u120 120),Z1181,Z1181⟩,⟨Z2169,Z6727,Z2169,Z2169⟩,⟨(R u127 Z3063 127),Z7702,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4809,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1470 u31 31),(R Z5517 u90 90),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2355,Z6971,Z2355,Z2355⟩,Z3223⟩,⟨⟨Z695,(R (R Z4973 u76 76) u90 90),Z695,Z695⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R Z5793 u102 102) u120 120),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2542 49),(R Z7128 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3454⟩,⟨⟨Z940,Z5097,Z940,Z940⟩,⟨Z2029,Z6020,Z2029,Z2029⟩,⟨(R u63 Z2815 63),(R (R Z7539 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z998 82),Z5136,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2050,(R (R (R Z6364 u24 24) u88 88) u98 98),Z2050,Z2050⟩,⟨(R u113 Z2943 113),Z7579,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z290 86),Z4668,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1300,(R Z5310 u120 120),Z1300,Z1300⟩,⟨(R u44 Z2243 44),(R (R Z6802 u24 24) u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3123 u108 108),(R Z7755 u98 98),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4880 u120 120),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u32 Z1512 32),(R Z5560 u90 90),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2380,Z7001,Z2380,Z2380⟩,(R u127 Z3253 127)⟩,⟨⟨Z721,(R (R Z5024 u76 76) u102 102),Z721,Z721⟩,⟨Z1894,Z5818,Z1894,Z1894⟩,⟨(R u113 Z2634 113),(R (R Z7400 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1053 86),Z5176,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2128,(R Z6559 u98 98),Z2128,Z2128⟩,⟨Z2988,(R Z7644 u98 98),Z2988,Z2988⟩⟩,⟨⟨(R u79 Z346 79),(R Z4739 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1388,(R Z5451 u120 120),Z1388,Z1388⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z6839 u98 98),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3175,Z7832,Z3175,Z3175⟩⟩,⟨⟨(R u44 Z580 44),(R Z4915 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z5581 u90 90) u120 120),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7036,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z748 79),(R Z5042 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1930,Z5848,Z1930,Z1930⟩,⟨(R (R Z2698 u100 100) u120 120),(R (R Z7501 u24 24) u88 88),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3618⟩⟩,⟨⟨⟨Z179,(R Z4100 u76 76),Z179,Z179⟩,⟨(R u86 Z1122 86),(R Z5229 u90 90),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2146,Z6663,Z2146,Z2146⟩,⟨Z3018,Z7674,Z3018,Z3018⟩⟩,⟨⟨(R Z402 u88 88),Z4767,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1410,Z5497,Z1410,Z1410⟩,⟨Z2342,(R Z6891 u98 98),Z2342,Z2342⟩,Z3211⟩,⟨⟨(R u79 Z658 79),(R Z4954 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1808,(R Z5679 u102 102),Z1808,Z1808⟩,⟨(R u49 Z2524 49),Z7104,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3378⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5066,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2001,Z5959,Z2001,Z2001⟩,⟨Z2753,(R (R Z7520 u24 24) u88 88),Z2753,Z2753⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4416 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1260,Z5290,Z1260,Z1260⟩,⟨(R (R Z2184 u98 98) u108 108),Z6735,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z3086,Z7710,Z3086,Z3086⟩⟩,⟨⟨Z455,(R Z4813 u90 90),Z455,Z455⟩,⟨Z1480,(R (R Z5523 u90 90) u102 102),Z1480,Z1480⟩,⟨Z2359,Z6978,Z2359,Z2359⟩,Z3227⟩,⟨⟨Z703,(R (R Z4977 u76 76) u90 90),Z703,Z703⟩,⟨(R u36 Z1828 36),(R (R Z5799 u102 102) u120 120),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2549 49),(R Z7133 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3460⟩,⟨⟨Z950,(R Z5103 u90 90),Z950,Z950⟩,⟨Z2033,(R Z6063 u98 98),Z2033,Z2033⟩,⟨(R u127 Z2849 127),(R (R Z7545 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28437 ok28437)
