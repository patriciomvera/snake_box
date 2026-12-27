import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s25302 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89619861930000) (lf 57349) (lf 57349)) (node (lf 15100813457) (lf 9298167911833444024360) (lf 15100813457) (lf 15100813457)) (node (lf 5436432453) (lf 13557555274) (lf 5436432453) (lf 5436432453)) (node (lf 17248952553) (lf 8560136017098110894116) (lf 17248952553) (lf 17248952553))) (node (node (lf 5033271307) (lf 13826023502) (lf 5033271307) (lf 5033271307)) (node (lf 127555698237606) (lf 8855446061760190873654) (lf 127555698237606) (lf 127555698237606)) (node (lf 51132995624981) (lf 945866978798223434) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846250203) (lf 111063291478076) (lf 16846250203) (lf 16846250203))) (node (node (lf 1543675923) (lf 6198808649475800924176) (lf 1543675923) (lf 1543675923)) (node (lf 1089973376620322978) (lf 105015977410568) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725718605853) (lf 14093533192) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326217) (lf 1098981670956695612) (lf 3326217) (lf 3326217))) (node (node (lf 14698373275) (lf 92369446043676) (lf 14698373275) (lf 14698373275)) (node (lf 1135011022429847708) (lf 1004411578487455764) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 6778560549) (lf 7453313345080875483148) (lf 6778560549) (lf 6778560549)) (lf 3162443))) (node (node (node (lf 1335443) (lf 13086818328) (lf 1335443) (lf 1335443)) (node (lf 10773348921001831055364) (lf 11677532206) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405532717199) (lf 1004410480989077554) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007157) (lf 108862791794726) (lf 2007157) (lf 2007157))) (node (node (lf 24740957921293) (lf 963877534855512118) (lf 24740957921293) (lf 24740957921293)) (node (lf 8633913991695816810658) (lf 1080987063388209224) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16443482325) (lf 1098999268176199772) (lf 16443482325) (lf 16443482325)) (node (lf 16980549821) (lf 15570108496) (lf 16980549821) (lf 16980549821))) (node (node (lf 46731190542357) (lf 116557896908816) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617327796375) (lf 134153237331976) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766813) (lf 103359462211592) (lf 139103053766813) (lf 139103053766813)) (node (lf 3359007) (lf 990900775847329862) (lf 3359007) (lf 3359007))) (node (node (lf 121508719730843) (lf 131951865233436) (lf 121508719730843) (lf 121508719730843)) (node (lf 1630403) (lf 11006631972) (lf 1630403) (lf 1630403)) (node (lf 57731273269289) (lf 91269397528596) (lf 57731273269289) (lf 57731273269289)) (lf 3408225))) (node (node (node (lf 13221601413) (lf 13087604776) (lf 13221601413) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 116560715481146) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843434513) (lf 1099000916973879352) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023639) (lf 8117513239619590307878) (lf 2023639) (lf 2023639))) (node (node (lf 774704907479523460) (lf 116561319460936) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11611234445) (lf 9298167936022699835476) (lf 11611234445) (lf 11611234445)) (node (lf 14430036119) (lf 909808493555515400) (lf 14430036119) (lf 14430036119)) (node (lf 2056383) (lf 882806687403638840) (lf 2056383) (lf 2056383))) (node (node (lf 3691192343) (lf 8265105194513416765456) (lf 3691192343) (lf 3691192343)) (node (lf 67624059232299) (lf 846753702135431180) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827035) (lf 127550328799240) (lf 1827035) (lf 1827035)) (lf 3408175)) (node (node (lf 270363) (lf 6715389554328785485864) (lf 270363) (lf 270363)) (node (lf 127008023109831) (lf 1098983323445657636) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943787) (lf 7305793440084505690132) (lf 16040943787) (lf 16040943787)) (lf 3457393))) (node (node (node (lf 891803995751956615) (lf 954857689941966892) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 22542605918217) (lf 138552693194836) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438002440724053245970) (lf 990899676537126980) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007225) (lf 107764085456946) (lf 2007225) (lf 2007225))) (node (node (lf 1187857) (lf 1080980471888609364) (lf 1187857) (lf 1187857)) (node (lf 1071961176664260774) (lf 127556167467103) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003407855819) (lf 1098968476816801800) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105585) (lf 7305793462074738245692) (lf 2105585) (lf 2105585))) (node (node (lf 10330428900450345598984) (lf 12214255640) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4094124077) (lf 1044940126306500620) (lf 4094124077) (lf 4094124077)) (node (lf 106994141370981130044981282) (lf 8560036924712169029644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375425)) (node (node (lf 1564823) (lf 131952670539816) (lf 1564823) (lf 1564823)) (node (lf 57729796874249) (lf 891817740988891178) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449731119) (lf 97867541135396) (lf 7449731119) (lf 7449731119)) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963877532305375248) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 113261241024556) (lf 319523) (lf 319523)) (node (lf 5033730061) (lf 778320) (lf 5033730061) (lf 5033730061)) (node (lf 7852679219) (lf 8117477209723059650596) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476770955) (lf 14362894422) (lf 11476770955) (lf 11476770955)) (node (lf 58827026571307) (lf 954876376337989704) (lf 58827026571307) (lf 58827026571307)) (node (lf 64327672045637) (lf 1044957722653294666) (lf 64327672045637) (lf 64327672045637)) (node (lf 2072701) (lf 108864805060676) (lf 2072701) (lf 2072701))) (node (node (lf 5570453523) (lf 92368640737296) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 108864469516296) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 990889780730806280) (lf 8389402717) (lf 8389402717)) (node (lf 3522833) (lf 9003056046445689634876) (lf 3522833) (lf 3522833))) (node (node (lf 33537051025429) (lf 7895963154052764991516) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564847) (lf 105013293219860) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 8560136003903971360780) (lf 6912794663) (lf 6912794663)) (lf 3457359))) (node (node (node (lf 872488965) (lf 774708756574732316) (lf 872488965) (lf 872488965)) (node (lf 774711505958748292) (lf 954858784151896110) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1071978770998050958) (lf 105015306485810) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1675403390463279188) (lf 120957419880486) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 86321394720907) (lf 1080963977066709046) (lf 86321394720907) (lf 86321394720907)) (node (lf 1417261) (lf 8043744299713359953998) (lf 1417261) (lf 1417261)) (node (lf 16443416725) (lf 747674506507681800) (lf 16443416725) (lf 16443416725)) (node (lf 1056887) (lf 134154512400466) (lf 1056887) (lf 1056887))) (node (node (lf 10182981044251920580612) (lf 927820693310603280) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651925142) (lf 1004384090159480844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053717661) (lf 891820483057057800) (lf 139103053717661) (lf 139103053717661)) (node (lf 3178789) (lf 9003056054142271029322) (lf 3178789) (lf 3178789))) (node (node (lf 103914654638221) (lf 963856087936204828) (lf 103914654638221) (lf 103914654638221)) (node (lf 5704851525) (lf 882795693293994020) (lf 5704851525) (lf 5704851525)) (node (lf 13282128667113555558440) (lf 103364025614356) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3514795))) (node (node (node (lf 882795696851353733) (lf 954870334661230632) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 127005338443943) (lf 138550948364346) (lf 127005338443943) (lf 127005338443943)) (node (lf 7584096337) (lf 1004413780195098684) (lf 7584096337) (lf 7584096337)) (node (lf 16577781975) (lf 97867943788586) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154239499) (lf 123158389325896) (lf 3154239499) (lf 3154239499)) (node (lf 12684992653) (lf 9298167937122211463254) (lf 12684992653) (lf 12684992653)) (node (lf 1761493) (lf 1098959680723648520) (lf 1761493) (lf 1761493)) (node (lf 1958111) (lf 9002893914660080746552) (lf 1958111) (lf 1958111))) (node (node (lf 14429642899) (lf 756690501989793816) (lf 14429642899) (lf 14429642899)) (node (lf 11585104750433446215706) (lf 891817738975625228) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 12987084341976450695248) (lf 1098999263142838280) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3162419)) (node (node (lf 778267) (lf 8264916056523206393896) (lf 778267) (lf 778267)) (node (lf 1035941177349128326) (lf 1004403883113906214) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16980517099) (lf 9002893894868871446548) (lf 16980517099) (lf 16980517099)) (lf 3178869))) (node (node (node (lf 22541666164741) (lf 1080958479508570156) (lf 22541666164741) (lf 22541666164741)) (node (lf 57727112241161) (lf 131956428636256) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605361361107) (lf 1044957722250641476) (lf 133605361361107) (lf 133605361361107)) (node (lf 1908921) (lf 134152364916786) (lf 1908921) (lf 1908921))) (node (node (lf 82209907356971112272592904) (lf 1008926174237950042) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1466419) (lf 122604941836296) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 91264834125832) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3187075) (lf 8560172059089269456956) (lf 3187075) (lf 3187075))) (node (node (lf 3959644179) (lf 16107044888) (lf 3959644179) (lf 3959644179)) (node (lf 4094009373) (lf 860277698713649172) (lf 4094009373) (lf 4094009373)) (node (lf 1892515) (lf 101164465455116) (lf 1892515) (lf 1892515)) (lf 3506497)) (node (node (lf 2214830105) (lf 954855485617012776) (lf 2214830105) (lf 2214830105)) (node (lf 7181295691) (lf 990896932791222314) (lf 7181295691) (lf 7181295691)) (node (lf 16175194287) (lf 111061680865316) (lf 16175194287) (lf 16175194287)) (lf 13086818339)))) (node (node (node (node (lf 1335429) (lf 1080971122617221136) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 123156845821996) (lf 1368227) (lf 1368227)) (node (lf 6241787917) (lf 14765514844) (lf 6241787917) (lf 6241787917)) (node (lf 16443662547) (lf 8560235096289913225252) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476885643) (lf 15033983072) (lf 11476885643) (lf 11476885643)) (node (lf 90068884532266470469812234) (lf 981901273039798344) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14832804051) (lf 127558314950736) (lf 14832804051) (lf 14832804051)) (node (lf 14020102025499227422780) (lf 120959433146436) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14161191059) (lf 8855193839290336739344) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258023) (lf 12818448392) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241820701) (lf 891813885987192840) (lf 6241820701) (lf 6241820701)) (node (lf 3293461) (lf 9002902928456405270596) (lf 3293461) (lf 3293461))) (node (node (lf 51131384569877) (lf 9297915703657241051164) (lf 51131384569877) (lf 51131384569877)) (node (lf 175930450870304) (lf 990896931314827284) (lf 175930450870304) (lf 175930450870304)) (node (lf 15638257831) (lf 8117513225325939146764) (lf 15638257831) (lf 15638257831)) (lf 3293523))) (node (node (node (lf 1409392645) (lf 878301993364799516) (lf 1409392645) (lf 1409392645)) (node (lf 30239724216359) (lf 102266795671606) (lf 30239724216359) (lf 30239724216359)) (node (lf 6510223439) (lf 1098983324385181746) (lf 6510223439) (lf 6510223439)) (node (lf 16443662549) (lf 7305739406784581795878) (lf 16443662549) (lf 16443662549))) (node (node (lf 95117487743109) (lf 954865386523361338) (lf 95117487743109) (lf 95117487743109)) (node (lf 33538124849165) (lf 8855446074954330406990) (lf 33538124849165) (lf 33538124849165)) (node (lf 1761367) (lf 1044912086343319560) (lf 1761367) (lf 1761367)) (node (lf 14093889000144529899614) (lf 990889780731052082) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 117108525670533) (lf 1008885487811231760) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825655849) (lf 1004393985764278284) (lf 3825655849) (lf 3825655849)) (node (lf 1135028616763703452) (lf 1044942872669356040) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3326245) (lf 9003002015344788996178) (lf 3326245) (lf 3326245))) (node (node (lf 121508719730837) (lf 8043735265026314502172) (lf 121508719730837) (lf 121508719730837)) (node (lf 116561454579844) (lf 909832139095752740) (lf 116561454579844) (lf 116561454579844)) (node (lf 131957033582760) (lf 120956211920916) (lf 131957033582760) (lf 131957033582760)) (lf 3309923))) (node (node (node (lf 2617319431) (lf 1080971124227833896) (lf 2617319431) (lf 2617319431)) (node (lf 127005875364007) (lf 15033172040) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750363153) (lf 891820484734795844) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577896633) (lf 111062083518506) (lf 16577896633) (lf 16577896633))) (node (node (lf 11745239183) (lf 963883583041880142) (lf 11745239183) (lf 11745239183)) (node (lf 61026049810471) (lf 12818571272) (lf 61026049810471) (lf 61026049810471)) (node (lf 1794139) (lf 828752495148040200) (lf 1794139) (lf 1794139)) (node (lf 8658067553) (lf 909828285167910968) (lf 8658067553) (lf 8658067553))) (node (node (lf 963870385950048390) (lf 11274616856) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 102816351084699) (lf 909804096918732812) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450596896) (lf 6125057699778824273932) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3506487)) (node (node (lf 1319055) (lf 100066832859176) (lf 1319055) (lf 1319055)) (node (lf 57729259987013) (lf 1004413778718703654) (lf 57729259987013) (lf 57729259987013)) (node (lf 16913400042) (lf 91270471270436) (lf 16913400042) (lf 16913400042)) (lf 3449251))) (node (node (node (lf 40134926082057) (lf 107214061240366) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999369) (lf 954863182198407222) (lf 57728185999369) (lf 57728185999369)) (node (lf 8929206034056162730178) (lf 945864786217418822) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8255332411) (lf 111063023042616) (lf 8255332411) (lf 8255332411))) (node (node (lf 10035389081661512712200) (lf 1080987068958376032) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 11289920815357227327522) (lf 122606552645640) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 6510321755) (lf 1098971775351734280) (lf 6510321755) (lf 6510321755)) (node (lf 3293443) (lf 8560181066288524214332) (lf 3293443) (lf 3293443))) (node (node (lf 10537361555) (lf 963883575726948376) (lf 10537361555) (lf 10537361555)) (node (lf 11658900734477227884572) (lf 14966489108) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1990851) (lf 111060070252556) (lf 1990851) (lf 1990851)) (lf 3195205)) (node (node (lf 2214797329) (lf 8265069178910537269288) (lf 2214797329) (lf 2214797329)) (node (lf 99740291233317385788735498) (lf 12819300408) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 134151425392676) (lf 16040911023) (lf 16040911023)) (lf 878294295977984016)))) (node (node (node (node (lf 1597575) (lf 107214061027352) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 954857684640268332) (lf 55528357437477) (lf 55528357437477)) (node (lf 100949364644900102929465358) (lf 16375513183) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315731) (lf 97867675353126) (lf 16846315731) (lf 16846315731))) (node (node (lf 1155085) (lf 16913031292) (lf 1155085) (lf 1155085)) (node (lf 102815948431499) (lf 981902372551442504) (lf 102815948431499) (lf 102815948431499)) (node (lf 121510330785989) (lf 1098993770618060882) (lf 121510330785989) (lf 121510330785989)) (node (lf 17249050869) (lf 13556645962) (lf 17249050869) (lf 17249050869))) (node (node (lf 14161240211) (lf 8264916043329066860560) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 120959097602056) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218715) (lf 1044936275599491080) (lf 139103322218715) (lf 139103322218715)) (node (lf 3490073) (lf 8117513256112264724548) (lf 3490073) (lf 3490073))) (node (node (lf 86322065875085) (lf 102265050841116) (lf 86322065875085) (lf 86322065875085)) (node (lf 581699) (lf 1044916484390510612) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 90169885884436) (lf 16577781927) (lf 16577781927)) (lf 3391835))) (node (node (node (lf 4630683653) (lf 1008895937198424092) (lf 4630683653) (lf 4630683653)) (node (lf 30239724199943) (lf 131953610063926) (lf 30239724199943) (lf 30239724199943)) (node (lf 62127843434569) (lf 1004418177973239864) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023543) (lf 8560172046994641551398) (lf 2023543) (lf 2023543))) (node (node (lf 702640716170477700) (lf 1080966176089964602) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 95119232770189) (lf 8855401042256591503444) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134471) (lf 9932275720) (lf 14430134471) (lf 14430134471)) (node (lf 2105567) (lf 7453331383668640809016) (lf 2105567) (lf 2105567))) (node (node (lf 116558232961156) (lf 8265069165716397735952) (lf 116558232961156) (lf 116558232961156)) (node (lf 12416639145) (lf 14966423564) (lf 12416639145) (lf 12416639145)) (node (lf 778331) (lf 990900775847247880) (lf 778331) (lf 778331)) (lf 3309867)) (node (node (lf 8117414157133615939732) (lf 8265123215508996046876) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 47834057990151) (lf 990896932388569124) (lf 47834057990151) (lf 47834057990151)) (node (lf 2056427) (lf 828743700665794580) (lf 2056427) (lf 2056427)) (lf 3309929))) (node (node (node (lf 13355835527) (lf 837764099630121004) (lf 13355835527) (lf 13355835527)) (node (lf 8486322021408760414342) (lf 123159127523406) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 50033618231379) (lf 122608700489796) (lf 50033618231379) (lf 50033618231379)) (node (lf 2105589) (lf 134151828045866) (lf 2105589) (lf 2105589))) (node (node (lf 11745222791) (lf 1080977173353726030) (lf 11745222791) (lf 11745222791)) (node (lf 131403384971431) (lf 105015709261880) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510733439179) (lf 909817289648668680) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056865) (lf 1098979471933440056) (lf 1056865) (lf 1056865))) (node (node (lf 31337759285257) (lf 11543085080) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150620029082) (lf 945832893937762316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 8560027917512914272268) (lf 843877) (lf 843877)) (lf 3359035)) (node (node (lf 1269903) (lf 116559507521576) (lf 1269903) (lf 1269903)) (node (lf 57729259986953) (lf 12819185706) (lf 57729259986953) (lf 57729259986953)) (node (lf 16913399980) (lf 8117315080136474017828) (lf 16913399980) (lf 16913399980)) (lf 3416479))) (node (node (node (lf 79791760605869320014209030) (lf 12483584058) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128105521160357) (lf 7896134305132256542774) (lf 128105521160357) (lf 128105521160357)) (node (lf 8929206034056095482002) (lf 1044943972181205062) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599003) (lf 127555697705016) (lf 16980599003) (lf 16980599003))) (node (node (lf 87970662170764) (lf 774698303697911824) (lf 87970662170764) (lf 87970662170764)) (node (lf 133603213631667) (lf 1826824) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718605909) (lf 13153894408) (lf 68725718605909) (lf 68725718605909)) (node (lf 3178761) (lf 9002920938456868274236) (lf 3178761) (lf 3178761))) (node (node (lf 12550627475) (lf 1080980466318344216) (lf 12550627475) (lf 12550627475)) (node (lf 139100905906333) (lf 882810540257738772) (lf 139100905906333) (lf 139100905906333)) (node (lf 7047258181) (lf 127552744914956) (lf 7047258181) (lf 7047258181)) (lf 3162439)) (node (node (lf 6509830161) (lf 9298113868637915480104) (lf 6509830161) (lf 6509830161)) (node (lf 981897982089117834) (lf 13154115652) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657395039200723048) (lf 8117396144929766834212) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 13087408144))))) (node (node (node (node (node (lf 155653) (lf 107212047974416) (lf 155653) (lf 155653)) (node (lf 123156108116112) (lf 9298239969427482083368) (lf 123156108116112) (lf 123156108116112)) (node (lf 6241787979) (lf 13556768842) (lf 6241787979) (lf 6241787979)) (node (lf 140753663541480) (lf 7305793448880598712356) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5033517067) (lf 14228414548) (lf 5033517067) (lf 5033517067)) (node (lf 127555698237604) (lf 963872580610621498) (lf 127555698237604) (lf 127555698237604)) (node (lf 64327135158341) (lf 1004418179181199434) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846250171) (lf 12617121852) (lf 16846250171) (lf 16846250171))) (node (node (lf 1812111379) (lf 702640711539064848) (lf 1812111379) (lf 1812111379)) (node (lf 1089971177395601554) (lf 107764957872136) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510321749) (lf 14764703752) (lf 6510321749) (lf 6510321749)) (node (lf 3375377) (lf 8117513251714218213436) (lf 3375377) (lf 3375377))) (node (node (lf 8043618171440365453450) (lf 756690504137375772) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138551150084252) (lf 909832138022010900) (lf 138551150084252) (lf 138551150084252)) (node (lf 1892455) (lf 828739302619283468) (lf 1892455) (lf 1892455)) (lf 3359055))) (node (node (node (lf 1597587) (lf 113262784528408) (lf 1597587) (lf 1597587)) (node (lf 10773348923200854310916) (lf 116559910174766) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 131405532684431) (lf 891817741525762098) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724936101522781798484) (lf 111061815083046) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1946296333) (lf 981891933365026870) (lf 1946296333) (lf 1946296333)) (node (lf 8633859947400709554314) (lf 1135030259721961544) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14832803989) (lf 1099005865245966440) (lf 14832803989) (lf 14832803989)) (node (lf 139104664395965) (lf 16375513168) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10182728842672787832836) (lf 123154966773776) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135801968418983) (lf 134155384815624) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218709) (lf 990895278289027080) (lf 139103322218709) (lf 139103322218709)) (node (lf 3473695) (lf 1044943972181082182) (lf 3473695) (lf 3473695))) (node (node (lf 88521223348365) (lf 138548935098396) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663171) (lf 14966620196) (lf 1663171) (lf 1663171)) (node (lf 62129453998121) (lf 93468420816916) (lf 62129453998121) (lf 62129453998121)) (lf 3440993))) (node (node (node (lf 11074183301) (lf 878301994170105896) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 119859250413626) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6510223433) (lf 1004410481660166204) (lf 6510223433) (lf 6510223433)) (node (lf 2023607) (lf 8560235097389424853030) (lf 2023607) (lf 2023607))) (node (node (lf 1171471) (lf 117660831105096) (lf 1171471) (lf 1171471)) (node (lf 103915460010125) (lf 8265123247394833252438) (lf 103915460010125) (lf 103915460010125)) (node (lf 16577650839) (lf 81369229328392) (lf 16577650839) (lf 16577650839)) (node (lf 2023663) (lf 7748515317645549535288) (lf 2023663) (lf 2023663))) (node (node (lf 5838675991) (lf 9298122862643030704144) (lf 5838675991) (lf 5838675991)) (node (lf 32439015923739) (lf 882810539720867852) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827031) (lf 134148203872264) (lf 1827031) (lf 1827031)) (lf 3440943)) (node (node (lf 270351) (lf 774711499716657192) (lf 270351) (lf 270351)) (node (lf 118211393151111) (lf 1099000915631702052) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250187) (lf 882786896194338836) (lf 16846250187) (lf 16846250187)) (lf 3482023))) (node (node (node (lf 13745036271623) (lf 963864889196724268) (lf 13745036271623) (lf 13745036271623)) (node (lf 57727112241189) (lf 123159664394326) (lf 57727112241189) (lf 57727112241189)) (node (lf 102158438020455122562727954) (lf 1004423676336767044) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2105577) (lf 11946033202) (lf 2105577) (lf 2105577))) (node (node (lf 9346855575561) (lf 981902379597906006) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071961176664260750) (lf 134153237332063) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956933029675210) (lf 11140382728) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105569) (lf 7453367414664683094076) (lf 2105569) (lf 2105569))) (node (node (lf 1269787) (lf 589848) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 1044912086343999500) (lf 4094124061) (lf 4094124061)) (node (lf 1925351) (lf 93467883945996) (lf 1925351) (lf 1925351)) (lf 3408193)) (node (node (lf 1564815) (lf 138549740404776) (lf 1564815) (lf 1564815)) (node (lf 12101424440460528091144) (lf 909832139498405930) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16175194347) (lf 101166076067876) (lf 16175194347) (lf 16175194347)) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 1008895936393117712) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 116559775957036) (lf 352291) (lf 352291)) (node (lf 6241738765) (lf 14094426194) (lf 6241738765) (lf 6241738765)) (node (lf 7718199347) (lf 1044925280483409956) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624254603) (lf 14631067738) (lf 13624254603) (lf 13624254603)) (node (lf 32438613270539) (lf 963883575726948424) (lf 32438613270539) (lf 32438613270539)) (node (lf 51132995510293) (lf 1098989372571549770) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926889558077) (lf 111063828348996) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10134659219) (lf 756683907067609104) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 122608834625544) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321693) (lf 1098976173398310920) (lf 6510321693) (lf 6510321693)) (node (lf 3178773) (lf 891820483728162884) (lf 3178773) (lf 3178773))) (node (node (lf 33537319477269) (lf 8043537106642709839900) (lf 33537319477269) (lf 33537319477269)) (node (lf 175925887434784) (lf 945860935041040404) (lf 175925887434784) (lf 175925887434784)) (node (lf 16040927463) (lf 9002857861673805905932) (lf 16040927463) (lf 16040927463)) (lf 3490127))) (node (node (node (lf 1409359877) (lf 10940022812) (lf 1409359877) (lf 1409359877)) (node (lf 92370051022980) (lf 1008901980485648430) (lf 92370051022980) (lf 92370051022980)) (node (lf 1071978770998018190) (lf 945860937054306354) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724936101522781798484) (lf 127554489745446) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 95117487743115) (lf 107214866546746) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538124898341) (lf 8265105228598277226574) (lf 33538124898341) (lf 33538124898341)) (node (lf 121510330671253) (lf 9395339272) (lf 121510330671253) (lf 121510330671253)) (node (lf 1056879) (lf 127558113624156) (lf 1056879) (lf 1056879))) (node (node (lf 10182981046450943836164) (lf 954842291477479440) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651826838) (lf 860277698176778252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232520916) (lf 107757508788232) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3195173) (lf 990907372917112912) (lf 3195173) (lf 3195173))) (node (node (lf 121508719763613) (lf 1008892084880998428) (lf 121508719763613) (lf 121508719763613)) (node (lf 97926681115941660810297348) (lf 1004410480049553444) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175145191) (lf 107762072190996) (lf 16175145191) (lf 16175145191)) (lf 3539297))) (node (node (node (lf 1105927) (lf 963877533915988008) (lf 1105927) (lf 1105927)) (node (lf 100616656707719) (lf 13825065032) (lf 100616656707719) (lf 100616656707719)) (node (lf 6510223377) (lf 1044940129527726140) (lf 6510223377) (lf 6510223377)) (node (lf 16577781943) (lf 101166478721066) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301985295) (lf 131952334995528) (lf 5301985295) (lf 5301985295)) (node (lf 846771849111306380) (lf 9298239994716249522262) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1843415) (lf 747687700647411720) (lf 1843415) (lf 1843415)) (node (lf 1958079) (lf 891813886658396216) (lf 1958079) (lf 1958079))) (node (node (lf 12282159239) (lf 85766739034136) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 891789698409218060) (lf 103916399648939) (lf 103916399648939)) (node (lf 12986944728738600452128) (lf 6051198665889813790732) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3309875)) (node (node (lf 10551960966120767406094) (lf 95668786282536) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1035945575395639430) (lf 1004406082137194534) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175161517) (lf 8117513229723985657876) (lf 16175161517) (lf 16175161517)) (lf 3277173))) (node (node (node (lf 22541666230281) (lf 1080971124496269356) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833158153) (lf 138553498501216) (lf 31338833158153) (lf 31338833158153)) (node (lf 133605361377491) (lf 1098986074036666436) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153056760913526968) (lf 103366441533496) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10035389073414974177288) (lf 1080983768276009050) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 63225878470707) (lf 105013292728328) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956382669815962) (lf 1044926379994693640) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195139) (lf 9002893916859104002108) (lf 3195139) (lf 3195139))) (node (node (lf 6107127827) (lf 116553870278680) (lf 6107127827) (lf 6107127827)) (node (lf 8389107757) (lf 1004393986301149204) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 103363488743436) (lf 1990891) (lf 1990891)) (lf 3522881)) (node (node (lf 2214830097) (lf 1008898681950765096) (lf 2214830097) (lf 2214830097)) (node (lf 5302214667) (lf 1044940128319766570) (lf 5302214667) (lf 5302214667)) (node (lf 16040943823) (lf 11006509092) (lf 16040943823) (lf 16040943823)) (lf 89619861536784)))) (node (node (node (node (lf 1597573) (lf 89620666875928) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 138550008840236) (lf 1400995) (lf 1400995)) (node (lf 6241689613) (lf 14764728412) (lf 6241689613) (lf 6241689613)) (node (lf 16443662515) (lf 8560280132286187012132) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624369291) (lf 16107462768) (lf 13624369291) (lf 13624369291)) (node (lf 102816082665643) (lf 1008922871206674504) (lf 102816082665643) (lf 102816082665643)) (node (lf 14295916741) (lf 990907373118521426) (lf 14295916741) (lf 14295916741)) (node (lf 16980599029) (lf 127556503011396) (lf 16980599029) (lf 16980599029))) (node (node (lf 12013723795) (lf 9297915697060171284496) (lf 12013723795) (lf 12013723795)) (node (lf 11437512781245968695318) (lf 14965932040) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 68725718556701) (lf 909828284765110280) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326229) (lf 990899676335702084) (lf 3326229) (lf 3326229))) (node (node (lf 51131384569869) (lf 94568469331996) (lf 51131384569869) (lf 51131384569869)) (node (lf 175930450837536) (lf 990873288258060308) (lf 175930450837536) (lf 175930450837536)) (node (lf 16040911047) (lf 8560280119092047478796) (lf 16040911047) (lf 16040911047)) (lf 3342675))) (node (node (node (lf 2483134469) (lf 837759151358033948) (lf 2483134469) (lf 2483134469)) (node (lf 56628003282983) (lf 12214403126) (lf 56628003282983) (lf 56628003282983)) (node (lf 7583965263) (lf 1004410481391730744) (lf 7583965263) (lf 7583965263)) (node (lf 139104664576213) (lf 828753596270444582) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 95118293082253) (lf 963872585778118714) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351112876580225036) (lf 9298167932724164952142) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 12617996332616565440534) (lf 1098955282677071880) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2105595) (lf 8117513246216660074546) (lf 2105595) (lf 2105595))) (node (node (lf 85771907383428) (lf 1080943082922901520) (lf 85771907383428) (lf 85771907383428)) (node (lf 3825655833) (lf 860280996711710732) (lf 3825655833) (lf 3825655833)) (node (lf 1135030266232471708) (lf 1098986069003108360) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3162407) (lf 9003056058540317540434) (lf 3162407) (lf 3162407))) (node (node (lf 121508719730829) (lf 8265096193911231774748) (lf 121508719730829) (lf 121508719730829)) (node (lf 116561454579844) (lf 909817291058266148) (lf 116561454579844) (lf 116561454579844)) (node (lf 1925227) (lf 127553281785876) (lf 1925227) (lf 1925227)) (lf 3342691))) (node (node (node (lf 4764803079) (lf 11544059948) (lf 4764803079) (lf 4764803079)) (node (lf 6715398561535624495238) (lf 16107044936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62127843385361) (lf 1004411581708681284) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023657) (lf 11409162282) (lf 2023657) (lf 2023657))) (node (node (lf 13892722831) (lf 1008919577168183374) (lf 13892722831) (lf 13892722831)) (node (lf 1360147563759878158) (lf 105012756471820) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 51133398278219) (lf 846766893925957640) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056893) (lf 945857082321141816) (lf 1056893) (lf 1056893))) (node (node (lf 13745439023113) (lf 819747494782369816) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001260109995) (lf 1004413776973873164) (lf 138001260109995) (lf 138001260109995)) (node (lf 17248821469) (lf 90169349013516) (lf 17248821469) (lf 17248821469)) (lf 3178809)) (node (node (lf 1564833) (lf 102265856147496) (lf 1564833) (lf 1564833)) (node (lf 40136939708425) (lf 1004418176765280294) (lf 40136939708425) (lf 40136939708425)) (node (lf 138554573144236) (lf 6789149506826970382372) (lf 138554573144236) (lf 138554573144236)) (lf 3187075))) (node (node (node (lf 79790579942186610048679940) (lf 1080971124630487086) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716168335525) (lf 963870381587365942) (lf 101716168335525) (lf 101716168335525)) (node (lf 8043744303020015894674) (lf 1004418178912763974) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8255135803) (lf 12348686392) (lf 8255135803) (lf 8255135803))) (node (node (lf 87970662170764) (lf 1135030262339436640) (lf 87970662170764) (lf 87970662170764)) (node (lf 11289920813158002606098) (lf 122606686879752) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725987057755) (lf 11945787400) (lf 68725987057755) (lf 68725987057755)) (node (lf 3326211) (lf 909830484191166524) (lf 3326211) (lf 3326211))) (node (node (lf 10537361547) (lf 1008919572671741976) (lf 10537361547) (lf 10537361547)) (node (lf 103916399599773) (lf 860285395295158292) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990819) (lf 9395896332) (lf 1990819) (lf 1990819)) (lf 3260741)) (node (node (lf 270361) (lf 8855364989270316662824) (lf 270361) (lf 270361)) (node (lf 129207314800843) (lf 12819333180) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040714415) (lf 7231952429390097743908) (lf 16040714415) (lf 16040714415)) (lf 774708755769425936)))) (node (node (node (node (lf 1204363) (lf 1335320) (lf 1204363) (lf 1204363)) (node (lf 10773096719422698307588) (lf 1135001672419442732) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 100949364644900102929432590) (lf 16376389748) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315699) (lf 101166210285606) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944059559947) (lf 878304194132918326) (lf 15944059559947) (lf 15944059559947)) (node (lf 129205167038635) (lf 1008923970718318664) (lf 129205167038635) (lf 129205167038635)) (node (lf 134705007206611) (lf 1044956072647655516) (lf 134705007206611) (lf 134705007206611)) (node (lf 17249050845) (lf 120959835799626) (lf 17249050845) (lf 17249050845))) (node (node (lf 14161436819) (lf 8855211853688846254096) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 120952655151112) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709890977949) (lf 1098979471933243400) (lf 123709890977949) (lf 123709890977949)) (node (lf 3391773) (lf 9002956971651933814852) (lf 3391773) (lf 3391773))) (node (node (lf 103914386186389) (lf 10469572636) (lf 103914386186389) (lf 103914386186389)) (node (lf 614467) (lf 1098983322371915796) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 738671708118220820) (lf 15503777959) (lf 15503777959)) (lf 3490139))) (node (node (node (lf 4630814725) (lf 1080953531236483100) (lf 4630814725) (lf 4630814725)) (node (lf 56628540203047) (lf 138550679928886) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535523123217) (lf 990896933730746424) (lf 44535523123217) (lf 44535523123217)) (node (lf 7986667575) (lf 9002893904764476096550) (lf 7986667575) (lf 7986667575))) (node (node (lf 774698310208405636) (lf 1080971125435793466) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11611234469) (lf 8265123246295321624660) (lf 11611234469) (lf 11611234469)) (node (lf 16577650899) (lf 846758097832804360) (lf 16577650899) (lf 16577650899)) (node (lf 2105535) (lf 846777890384609336) (lf 2105535) (lf 2105535))) (node (node (lf 954848892909928580) (lf 7896161305839299887120) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416630952) (lf 860285394758287372) (lf 12416630952) (lf 12416630952)) (node (lf 778327) (lf 1044943972181000200) (lf 778327) (lf 778327)) (lf 3375405)) (node (node (lf 8117414157133615939724) (lf 9298140883638609985564) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 56630687883271) (lf 990882084351082532) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925323) (lf 7748461254658811691028) (lf 1925323) (lf 1925323)) (lf 3342697))) (node (node (node (lf 11208417415) (lf 94568939323436) (lf 11208417415) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 119860995244116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033618214931) (lf 945863686705791044) (lf 50033618214931) (lf 50033618214931)) (node (lf 17248985273) (lf 990885382684540970) (lf 17248985273) (lf 17248985273))) (node (node (lf 13892706439) (lf 1008922875703066708) (lf 13892706439) (lf 13892706439)) (node (lf 131403384971407) (lf 105015977697340) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003542139091) (lf 90165322481672) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105597) (lf 8117513249515194957880) (lf 2105597) (lf 2105597))) (node (node (lf 31338296188937) (lf 819749693805658136) (lf 31338296188937) (lf 31338296188937)) (node (lf 9224227824150619963546) (lf 990896930777956364) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942181) (lf 9002749775282748817420) (lf 942181) (lf 942181)) (lf 3391803)) (node (node (lf 1564827) (lf 117659019165736) (lf 1564827) (lf 1564827)) (node (lf 57729796874309) (lf 860285396771553322) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 8560036937906308562980) (lf 1957999) (lf 1957999)) (lf 3506557))) (node (node (node (lf 79791760605869320014209028) (lf 13087752250) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 101166412513444) (lf 8265069186607118663734) (lf 101166412513444) (lf 101166412513444)) (node (lf 1744981) (lf 1098987173548294214) (lf 1744981) (lf 1744981)) (node (lf 16980598971) (lf 134152767569976) (lf 16980598971) (lf 16980598971))) (node (node (lf 10738606222) (lf 9663873040) (lf 10738606222) (lf 10738606222)) (node (lf 133602945163411) (lf 105015306240008) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398294557) (lf 13288128520) (lf 51133398294557) (lf 51133398294557)) (node (lf 3211529) (lf 945859281344397372) (lf 3211529) (lf 3211529))) (node (node (lf 14698111123) (lf 1080981565829988376) (lf 14698111123) (lf 14698111123)) (node (lf 103916332482716) (lf 882786897200971796) (lf 103916332482716) (lf 103916332482716)) (node (lf 7047258149) (lf 134149814779916) (lf 7047258149) (lf 7047258149)) (lf 3293511)) (node (node (lf 794657) (lf 8265123222106065813544) (lf 794657) (lf 794657)) (node (lf 1053955576127045770) (lf 14966882372) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657395039200723024) (lf 8560118002699601379364) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 878301992559493136))))) (node (node (node (node (node (lf 286725) (lf 927831143100301328) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 102266124582956) (lf 1335331) (lf 1335331)) (node (lf 5436432397) (lf 14966931530) (lf 5436432397) (lf 5436432397)) (node (lf 1990771) (lf 882795692287361060) (lf 1990771) (lf 1990771))) (node (node (lf 9597722763) (lf 14228676692) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 1008908577555415098) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 990902975072010314) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846119099) (lf 120958896275516) (lf 16846119099) (lf 16846119099))) (node (node (lf 3422724115) (lf 7895909104260166680592) (lf 3422724115) (lf 3422724115)) (node (lf 1089973376418857106) (lf 107758515421192) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725987057749) (lf 15570108424) (lf 68725987057749) (lf 68725987057749)) (node (lf 3457297) (lf 8560280145480326545468) (lf 3457297) (lf 3457297))) (node (node (lf 1286173) (lf 7600815248872875294748) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 909808494965243924) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 8117396131735627300876) (lf 7047274567) (lf 7047274567)) (lf 3408207))) (node (node (node (lf 7158066364012550996100) (lf 131954482479128) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119098552453) (lf 7822239238048180518958) (lf 95119098552453) (lf 95119098552453)) (node (lf 1071978770998051014) (lf 1004411580500721714) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1675407238955417700) (lf 11140726822) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 3020038157) (lf 1008906383028650038) (lf 3020038157) (lf 3020038157)) (node (lf 8633913990596238000266) (lf 7896161339924160348238) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16443416773) (lf 666609712007053320) (lf 16443416773) (lf 16443416773)) (node (lf 16980353213) (lf 120960372670546) (lf 16980353213) (lf 16980353213))) (node (node (lf 83418980732527781374738436) (lf 131951059927056) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135801968320663) (lf 860268902083624972) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709890928797) (lf 1044938474622779400) (lf 123709890928797) (lf 123709890928797)) (node (lf 3490079) (lf 1098987168514834502) (lf 3490079) (lf 3490079))) (node (node (lf 103914654638229) (lf 837755297430192156) (lf 103914654638229) (lf 103914654638229)) (node (lf 1728707) (lf 1004400584444756004) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040712) (lf 97866467393556) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3473761))) (node (node (node (lf 13221666949) (lf 107213658587176) (lf 13221666949) (lf 13221666949)) (node (lf 100617059377319) (lf 123157785346106) (lf 100617059377319) (lf 100617059377319)) (node (lf 7583965257) (lf 891817742196850748) (lf 7583965257) (lf 7583965257)) (node (lf 16577880279) (lf 9002956955159259398182) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154255887) (lf 119859854393416) (lf 3154255887) (lf 3154255887)) (node (lf 12684992677) (lf 8855419057754612645974) (lf 12684992677) (lf 12684992677)) (node (lf 9076798001593970114710) (lf 945837291111350280) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023647) (lf 8117450199120411656248) (lf 2023647) (lf 2023647))) (node (node (lf 5838921751) (lf 8265123208911926280208) (lf 5838921751) (lf 5838921751)) (node (lf 67623924949035) (lf 882782499154460684) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827023) (lf 990907372917112840) (lf 1827023) (lf 1827023)) (lf 3457327)) (node (node (lf 778273) (lf 7600833269868454576168) (lf 778273) (lf 778273)) (node (lf 1035945575865442498) (lf 12819152934) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846250155) (lf 7748515297854340235284) (lf 16846250155) (lf 16846250155)) (lf 3506545))) (node (node (node (lf 22541666164743) (lf 981879287706239020) (lf 22541666164743) (lf 22541666164743)) (node (lf 31338833174537) (lf 123159932829786) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410953392339) (lf 1044942878508122180) (lf 120410953392339) (lf 120410953392339)) (node (lf 17248886969) (lf 120958225186866) (lf 17248886969) (lf 17248886969))) (node (node (lf 18143082815497) (lf 1008923975214694486) (lf 18143082815497) (lf 18143082815497)) (node (lf 1071961176664227982) (lf 105012755791880) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8191345281055680184474) (lf 828753594659684360) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17248952545) (lf 882808886426894396) (lf 17248952545) (lf 17248952545))) (node (node (lf 3959660571) (lf 14227767320) (lf 3959660571) (lf 3959660571)) (node (lf 8389107771) (lf 1044957718492545036) (lf 8389107771) (lf 8389107771)) (node (lf 1990887) (lf 765688907835981836) (lf 1990887) (lf 1990887)) (lf 3440961)) (node (node (lf 8191210140627507527822) (lf 837761894499958824) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 105014769614890) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 103365099356196) (lf 16175194343) (lf 16175194343)) (lf 1597475)))) (node (node (node (node (lf 1138821) (lf 1008913528579162128) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 117659287601196) (lf 417827) (lf 417827)) (node (lf 6241787973) (lf 14093639762) (lf 6241787973) (lf 6241787973)) (node (lf 16577896691) (lf 1098968476817162276) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476787339) (lf 14631329882) (lf 11476787339) (lf 11476787339)) (node (lf 58827831877675) (lf 1008919572671742024) (lf 58827831877675) (lf 58827831877675)) (node (lf 64327672045589) (lf 115461539381328) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329235005) (lf 13153992772) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10403094675) (lf 7600815242275805528080) (lf 10403094675) (lf 10403094675)) (node (lf 65424767508519) (lf 111063492804616) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725987057693) (lf 846777889042399240) (lf 68725987057693) (lf 68725987057693)) (node (lf 3195157) (lf 7748524331441874059332) (lf 3195157) (lf 3195157))) (node (node (lf 33537050976269) (lf 8264898035527627112476) (lf 33537050976269) (lf 33537050976269)) (node (lf 175930450870328) (lf 945837291984273428) (lf 175930450870328) (lf 175930450870328)) (node (lf 16577798375) (lf 7748542315054057996300) (lf 16577798375) (lf 16577798375)) (lf 3162451))) (node (node (node (lf 2483101701) (lf 13087506460) (lf 2483101701) (lf 2483101701)) (node (lf 94569074278532) (lf 7822347324439237607470) (lf 94569074278532) (lf 94569074278532)) (node (lf 8781650092016033906830) (lf 990896933328093234) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1675407238955302996) (lf 134151559610406) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 95118293049483) (lf 927843788759089210) (lf 95118293049483) (lf 95118293049483)) (node (lf 24741897609229) (lf 9298122896727891165262) (lf 24741897609229) (lf 24741897609229)) (node (lf 134704470204565) (lf 846753699786227720) (lf 134704470204565) (lf 134704470204565)) (node (lf 1056863) (lf 134155183489116) (lf 1056863) (lf 1056863))) (node (node (lf 10182981046451145187332) (lf 963849490866438160) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 9076653868811560468630) (lf 738667311078342668) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008927827197329564) (lf 945863679390810120) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3260709) (lf 1044956066809086032) (lf 3260709) (lf 3260709))) (node (node (lf 103914386137229) (lf 1134992876326420508) (lf 103914386137229) (lf 103914386137229)) (node (lf 14228693186) (lf 891817740586237988) (lf 14228693186) (lf 14228693186)) (node (lf 15638257833) (lf 9932767252) (lf 15638257833) (lf 15638257833)) (lf 3162467))) (node (node (node (lf 1006706695) (lf 1008898686447255592) (lf 1006706695) (lf 1006706695)) (node (lf 127005875314855) (lf 14227767368) (lf 127005875314855) (lf 127005875314855)) (node (lf 7583965201) (lf 1098983325056270396) (lf 7583965201) (lf 7583965201)) (node (lf 16577650871) (lf 103365502009386) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956875) (lf 131954482479176) (lf 9731956875) (lf 9731956875)) (node (lf 1433647) (lf 8855446081551400173658) (lf 1433647) (lf 1433647)) (node (lf 1843413) (lf 765702099425329160) (lf 1843413) (lf 1843413)) (node (lf 9445859000902036996286) (lf 7748524324844804292664) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14429642887) (lf 1008892084880637976) (lf 14429642887) (lf 14429642887)) (node (lf 103916399583387) (lf 1004411577950584844) (lf 103916399583387) (lf 103916399583387)) (node (lf 12987084341976450695200) (lf 81373255860236) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3326259)) (node (node (lf 1319067) (lf 783718698971414568) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 1004410480183771174) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980467885) (lf 9002956945263654748180) (lf 16980467885) (lf 16980467885)) (lf 3309941))) (node (node (node (lf 40133852274697) (lf 11678277678) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728185999397) (lf 7822257256844736544822) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605092909203) (lf 1099000917779185732) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615707) (lf 107764488110136) (lf 8389615707) (lf 8389615707))) (node (node (lf 10035389081661512728588) (lf 1080983770423492698) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 63225878437907) (lf 122605478772744) (lf 63225878437907) (lf 63225878437907)) (node (lf 1810525) (lf 11408850952) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 891816085681651772) (lf 3219847) (lf 3219847))) (node (node (lf 6107127819) (lf 117653516124184) (lf 6107127819) (lf 6107127819)) (node (lf 8389107741) (lf 860280997248581652) (lf 8389107741) (lf 8389107741)) (node (lf 1925315) (lf 107761535320076) (lf 1925315) (lf 1925315)) (lf 3547567)) (node (node (lf 270365) (lf 1080956277062434856) (lf 270365) (lf 270365)) (node (lf 7181393995) (lf 1098983323848310826) (lf 7181393995) (lf 7181393995)) (node (lf 16040943791) (lf 120957285662756) (lf 16040943791) (lf 16040943791)) (lf 107212047581200)))) (node (node (node (node (lf 1138823) (lf 107213658325016) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 7822239236948668891180) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 15570821224) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 9003001990056021557284) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624500363) (lf 16107724912) (lf 13624500363) (lf 13624500363)) (node (lf 96218878664843) (lf 1080980466318344264) (lf 96218878664843) (lf 96218878664843)) (node (lf 16443416787) (lf 1044950575089516626) (lf 16443416787) (lf 16443416787)) (node (lf 16980599005) (lf 134153572876356) (lf 16980599005) (lf 16980599005))) (node (node (lf 14161207443) (lf 94567664025616) (lf 14161207443) (lf 14161207443)) (node (lf 11437512781245968597014) (lf 115455096930312) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 8389369885) (lf 101160438923272) (lf 8389369885) (lf 8389369885)) (node (lf 3375385) (lf 1044942872669454404) (lf 3375385) (lf 3375385))) (node (node (lf 85837127663781805736280084) (lf 774704902646890524) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1597507) (lf 1004423673115541524) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 9003001976861882023948) (lf 16040911015) (lf 16040911015)) (lf 3359063))) (node (node (node (lf 4630618117) (lf 107212853280796) (lf 4630618117) (lf 4630618117)) (node (lf 30239321546759) (lf 116560447045686) (lf 30239321546759) (lf 30239321546759)) (node (lf 5436465169) (lf 1004411580903374904) (lf 5436465169) (lf 5436465169)) (node (lf 16980549845) (lf 8560118003799113007142) (lf 16980549845) (lf 16980549845))) (node (node (lf 95118293049477) (lf 981886984287633466) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351112876580175884) (lf 8043744303011894837332) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 12618104422856248672278) (lf 738671705165299720) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105591) (lf 7231970454783723536440) (lf 2105591) (lf 2105591))) (node (node (lf 954848892909928580) (lf 1134986279256653840) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3825541145) (lf 12818939916) (lf 3825541145) (lf 3825541145)) (node (lf 1826911) (lf 909835981346619400) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 9003056064037875679324) (lf 3326247) (lf 3326247))) (node (node (lf 6936696433977169445004) (lf 9298113862040845713436) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630279) (lf 122606553006116) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 134150351650836) (lf 7181262891) (lf 7181262891)) (lf 3178857))) (node (node (node (lf 4765048839) (lf 13087637548) (lf 4765048839) (lf 4765048839)) (node (lf 8486322024707362447522) (lf 16912449608) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 62128917192721) (lf 909834889686761540) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577798329) (lf 120957688315946) (lf 16577798329) (lf 16577798329))) (node (node (lf 11745222795) (lf 1008919579315667022) (lf 11745222795) (lf 11745222795)) (node (lf 1360147563759845390) (lf 105014769737770) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 104576584825608357357961242) (lf 882795691481792520) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8657969249) (lf 990893079265935416) (lf 8657969249) (lf 8657969249))) (node (node (lf 31337759301641) (lf 92363808899096) (lf 31337759301641) (lf 31337759301641)) (node (lf 7010609527555859234970) (lf 122604942393356) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101304993) (lf 6936714439023520940044) (lf 15101304993) (lf 15101304993)) (lf 3211577)) (node (node (lf 1826977) (lf 11274879016) (lf 1826977) (lf 1826977)) (node (lf 57729796874311) (lf 1004423674323501094) (lf 57729796874311) (lf 57729796874311)) (node (lf 16108044460) (lf 6936723459416915230756) (lf 16108044460) (lf 16108044460)) (lf 3219847))) (node (node (node (lf 79791760605864921497911300) (lf 12215148598) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402149) (lf 1008906378532159542) (lf 128104447402149) (lf 128104447402149)) (node (lf 8929188018558074372242) (lf 990900782491205702) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980599027) (lf 115461069619256) (lf 16980599027) (lf 16980599027))) (node (node (lf 87970662170764) (lf 1135039058432458864) (lf 87970662170764) (lf 87970662170764)) (node (lf 11289920815357025861650) (lf 105014769303560) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332555816989) (lf 12348489736) (lf 53332555816989) (lf 53332555816989)) (node (lf 3350935) (lf 7748542341442337062972) (lf 3350935) (lf 3350935))) (node (node (lf 12550643867) (lf 1080977167783411736) (lf 12550643867) (lf 12550643867)) (node (lf 139100906021037) (lf 860288693830090772) (lf 139100906021037) (lf 139100906021037)) (node (lf 1089999768120737954) (lf 115458116829196) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3293509)) (node (node (lf 6509830169) (lf 8043735271623384268840) (lf 6509830169) (lf 6509830169)) (node (lf 120410416439435) (lf 12617244732) (lf 120410416439435) (lf 120410416439435)) (node (lf 8855513644349823500462) (lf 7305739405685070168100) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 878297594512916496)))) (node (node (node (node (lf 1335435) (lf 1597464) (lf 1335435) (lf 1335435)) (node (lf 10773348923201055662114) (lf 8855446056262632734764) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 131405532717255) (lf 860290894866645042) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 103365233573926) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140957195) (lf 107214598111286) (lf 1140957195) (lf 1140957195)) (node (lf 102816082649227) (lf 1135024762163740744) (lf 102816082649227) (lf 102816082649227)) (node (lf 121510330785941) (lf 1044956066809110620) (lf 121510330785941) (lf 121510330785941)) (node (lf 17249050813) (lf 14093533264) (lf 17249050813) (lf 17249050813))) (node (node (lf 1220629) (lf 102264245534736) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 127556167467016) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766869) (lf 882808885621522440) (lf 139103053766869) (lf 139103053766869)) (node (lf 3490077) (lf 9003002007648207601732) (lf 3490077) (lf 3490077))) (node (node (lf 121506572230805) (lf 116558702215196) (lf 121506572230805) (lf 121506572230805)) (node (lf 680003) (lf 1004393987374891044) (lf 680003) (lf 680003)) (node (lf 9076870068535266164902) (lf 8117306064141126238228) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3318163))) (node (node (node (lf 10000375941) (lf 1134996726765027356) (lf 10000375941) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 12482838586) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 62128917192783) (lf 1044940129259290680) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023667) (lf 9002920926362240368678) (lf 2023667) (lf 2023667))) (node (node (lf 774704907479523466) (lf 113260637044808) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 103915460059277) (lf 9298140914424935563348) (lf 103915460059277) (lf 103915460059277)) (node (lf 14430134423) (lf 882786895388639240) (lf 14430134423) (lf 14430134423)) (node (lf 2056439) (lf 7305793459875714990136) (lf 2056439) (lf 2056439))) (node (node (lf 116558702747780) (lf 8265096187314162008080) (lf 116558702747780) (lf 116558702747780)) (node (lf 1531963) (lf 860288693293219852) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 1098989367538040840) (lf 778319) (lf 778319)) (lf 3457325)) (node (node (lf 8117414155484147122316) (lf 9298167905236374257692) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217785703672605851654) (lf 1044940127917113380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925291) (lf 9002839851673342902292) (lf 1925291) (lf 1925291)) (lf 3285391))) (node (node (node (lf 13355901063) (lf 107213927022636) (lf 13355901063) (lf 13355901063)) (node (lf 1384489) (lf 123159530176596) (lf 1384489) (lf 1384489)) (node (lf 63227757748243) (lf 945863680263340100) (lf 63227757748243) (lf 63227757748243)) (node (lf 2007273) (lf 101167015591986) (lf 2007273) (lf 2007273))) (node (node (lf 13892968591) (lf 1008922877850550356) (lf 13892968591) (lf 13892968591)) (node (lf 131403384938639) (lf 107764958093380) (lf 131403384938639) (lf 131403384938639)) (node (lf 138003542139083) (lf 990882084149297160) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249050865) (lf 9002956965054864048184) (lf 17249050865) (lf 17249050865))) (node (node (lf 10330320810210796666888) (lf 94562832187416) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9224227823600260169882) (lf 990868890211549196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942183) (lf 91268860657676) (lf 942183) (lf 942183)) (lf 3277117)) (node (node (lf 1826971) (lf 119858042454056) (lf 1826971) (lf 1826971)) (node (lf 44535120437257) (lf 846770194809847850) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584211023) (lf 93469494558756) (lf 7584211023) (lf 7584211023)) (lf 3539325))) (node (node (node (lf 1138699) (lf 589859) (lf 1138699) (lf 1138699)) (node (lf 1044936279962468516) (lf 8855364996966898057270) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 51132995625029) (lf 1099000917913403462) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315739) (lf 107764756545596) (lf 16846315739) (lf 16846315739))) (node (node (lf 10738606220) (lf 963849490866044944) (lf 10738606220) (lf 10738606220)) (node (lf 133603213598867) (lf 105015708942344) (lf 133603213598867) (lf 133603213598867)) (node (lf 8389369947) (lf 13556596744) (lf 8389369947) (lf 8389369947)) (node (lf 3260681) (lf 990895278289190972) (lf 3260681) (lf 3260681))) (node (node (lf 12550627467) (lf 1080987063388209176) (lf 12550627467) (lf 12550627467)) (node (lf 138551150198956) (lf 1004410478975811604) (lf 138551150198956) (lf 138551150198956)) (node (lf 7852564549) (lf 6936777489418304241676) (lf 7852564549) (lf 7852564549)) (lf 3342663)) (node (node (lf 10805813393) (lf 9298140890235679752232) (lf 10805813393) (lf 10805813393)) (node (lf 1053962173196812426) (lf 13289119814) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132323209296) (lf 846766895268331556) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 837759150552727568))))) (node (node (node (node (node (lf 155655) (lf 927848735286345744) (lf 155655) (lf 155655)) (node (lf 303139) (lf 11543314476) (lf 303139) (lf 303139)) (node (lf 6241738821) (lf 1564752) (lf 6241738821) (lf 6241738821)) (node (lf 7852679251) (lf 891802891542118436) (lf 7852679251) (lf 7852679251))) (node (node (lf 10403029131) (lf 14362632278) (lf 10403029131) (lf 10403029131)) (node (lf 32438747504683) (lf 8265096210403906191418) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327135158293) (lf 1004423676739420234) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298289549712696230074) (lf 127555966140476) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570207763) (lf 6346436645261274316816) (lf 5570207763) (lf 5570207763)) (node (lf 8929061901273685835922) (lf 122608700391432) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555767837) (lf 16375513096) (lf 53332555767837) (lf 53332555767837)) (node (lf 3490065) (lf 9003002003250161090620) (lf 3490065) (lf 3490065))) (node (node (lf 15944730714125) (lf 7822176177757792567324) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564855) (lf 1004413777510744084) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 7231970430594467725324) (lf 7047274535) (lf 7047274535)) (lf 3440975))) (node (node (node (lf 1089541) (lf 756694358065217564) (lf 1089541) (lf 1089541)) (node (lf 94569275629730) (lf 7822257252446690033710) (lf 94569275629730) (lf 94569275629730)) (node (lf 999912930287337614) (lf 909832140035276850) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1675407238955417684) (lf 115459861659686) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 3020136461) (lf 1008913531129298998) (lf 3020136461) (lf 3020136461)) (node (lf 8633913991695749628042) (lf 8265096221399022469198) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14295802005) (lf 738667307118723080) (lf 14295802005) (lf 14295802005)) (node (lf 9445872513900345000124) (lf 127557442535506) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10182981046451145187346) (lf 837748700360425488) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 9076653869361651925158) (lf 666609717040283660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218653) (lf 1098981670956531720) (lf 139103322218653) (lf 139103322218653)) (node (lf 3522847) (lf 990902974870585418) (lf 3522847) (lf 3522847))) (node (node (lf 121506840682645) (lf 954848888547246108) (lf 121506840682645) (lf 121506840682645)) (node (lf 1613893) (lf 882810541331480612) (lf 1613893) (lf 1613893)) (node (lf 108807456308923179341512744) (lf 101165002326036) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3490145))) (node (node (node (lf 13221798021) (lf 927848736896958504) (lf 13221798021) (lf 13221798021)) (node (lf 96218610196615) (lf 131953878499386) (lf 96218610196615) (lf 96218610196615)) (node (lf 5436416017) (lf 1004411581171810364) (lf 5436416017) (lf 5436416017)) (node (lf 16577880247) (lf 9003056034351061729318) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301739535) (lf 123156241842248) (lf 5301739535) (lf 5301739535)) (node (lf 11611185293) (lf 8855446079352376918102) (lf 11611185293) (lf 11611185293)) (node (lf 15101255893) (lf 990873288056143880) (lf 15101255893) (lf 15101255893)) (node (lf 2023615) (lf 8560172056890246201400) (lf 2023615) (lf 2023615))) (node (node (lf 12282159251) (lf 8855446040869469945872) (lf 12282159251) (lf 12282159251)) (node (lf 11585104750433446281242) (lf 1004410478438940684) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1843297) (lf 1098993765584617480) (lf 1843297) (lf 1843297)) (lf 3506479)) (node (node (lf 221207) (lf 7895981175048344272936) (lf 221207) (lf 221207)) (node (lf 963883583311200390) (lf 1004400584578973734) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15772246187) (lf 8117450179329202356244) (lf 15772246187) (lf 15772246187)) (lf 3539313))) (node (node (node (lf 13745036271621) (lf 1008900885470511148) (lf 13745036271621) (lf 13745036271621)) (node (lf 57728185999399) (lf 138553095848026) (lf 57728185999399) (lf 57728185999399)) (node (lf 133605092925651) (lf 1044942872669577284) (lf 133605092925651) (lf 133605092925651)) (node (lf 2105529) (lf 127555295051826) (lf 2105529) (lf 2105529))) (node (node (lf 44531361882121) (lf 1080981571400237142) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781505959233624260750) (lf 76972189384712) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029675162) (lf 846767993437601800) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162371) (lf 8117450201319434911804) (lf 3162371) (lf 3162371))) (node (node (lf 6107144219) (lf 15033171992) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860061) (lf 1098983321835044876) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 97865930522636) (lf 1892547) (lf 1892547)) (lf 3473729)) (node (node (lf 1318945) (lf 927833887450136616) (lf 1318945) (lf 1318945)) (node (lf 6107553867) (lf 945860936517435434) (lf 6107553867) (lf 6107553867)) (node (lf 16175194319) (lf 107763145932836) (lf 16175194319) (lf 16175194319)) (lf 1335363)))) (node (node (node (node (lf 1204357) (lf 1080953530431176720) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 119858310889516) (lf 1351843) (lf 1351843)) (node (lf 5436383245) (lf 14966997074) (lf 5436383245) (lf 5436383245)) (node (lf 16846332147) (lf 8117513238520078680100) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624270987) (lf 15033720928) (lf 13624270987) (lf 13624270987)) (node (lf 32438747488267) (lf 963886874261880904) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327135043605) (lf 122610311200848) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852675792889672658288700) (lf 115461874925636) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12013707411) (lf 8264898028930557345808) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 122609103093768) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369941) (lf 882806686598234120) (lf 8389369941) (lf 8389369941)) (node (lf 3277077) (lf 8560181070686570725444) (lf 3277077) (lf 3277077))) (node (node (lf 51129237020685) (lf 8855193845887406506012) (lf 51129237020685) (lf 51129237020685)) (node (lf 1441222253529727008) (lf 1004418175557320724) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 15638257863) (lf 9002920912068589207564) (lf 15638257863) (lf 15638257863)) (lf 3277139))) (node (node (node (lf 4630585349) (lf 819744752848519196) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 8855392014166615818286) (lf 1368103) (lf 1368103)) (node (lf 5436465225) (lf 1044940128856637490) (lf 5436465225) (lf 5436465225)) (node (lf 16980549875) (lf 7231952430489609371686) (lf 16980549875) (lf 16980549875))) (node (node (lf 86321394720901) (lf 927848738104918074) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538124898317) (lf 8265123242996786741326) (lf 33538124898317) (lf 33538124898317)) (node (lf 9003002017000365523092) (lf 990868890009567240) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007711) (lf 134155988795496) (lf 1007711) (lf 1007711))) (node (node (lf 117108525670547) (lf 981863889644355600) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515577) (lf 1004392886252634124) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520860) (lf 990899676335603720) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3309861) (lf 8560280157574954451026) (lf 3309861) (lf 3309861))) (node (node (lf 121506572181645) (lf 7896134290838605381660) (lf 121506572181645) (lf 121506572181645)) (node (lf 13222035588) (lf 1004411579561197604) (lf 13222035588) (lf 13222035588)) (node (lf 16175145129) (lf 115458653700116) (lf 16175145129) (lf 16175145129)) (lf 3260771))) (node (node (node (lf 1543577607) (lf 1008913530189774888) (lf 1543577607) (lf 1543577607)) (node (lf 100617059360903) (lf 14630469704) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192777) (lf 891820491177246788) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023669) (lf 107763548586026) (lf 2023669) (lf 2023669))) (node (node (lf 9731956871) (lf 138551552344136) (lf 9731956871) (lf 9731956871)) (node (lf 25841409253391) (lf 9298167939321234718810) (lf 25841409253391) (lf 25841409253391)) (node (lf 15034138836) (lf 11006148616) (lf 15034138836) (lf 15034138836)) (node (lf 8658067569) (lf 9002902921859335503928) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429905047) (lf 774711497837576216) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393259) (lf 909832137485139980) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471084095471648) (lf 8559955859918876213260) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3424567)) (node (node (lf 1319063) (lf 8264925063722461151272) (lf 1319063) (lf 1319063)) (node (lf 44535120453701) (lf 1004411579695415334) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980517037) (lf 9003001981259928535060) (lf 16980517037) (lf 16980517037)) (lf 3342709))) (node (node (node (lf 40134926016521) (lf 13087653934) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112224777) (lf 927841584031531062) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605361344659) (lf 909835989198389318) (lf 133605361344659) (lf 133605361344659)) (node (lf 8389615675) (lf 108863999754296) (lf 8389615675) (lf 8389615675))) (node (node (lf 10035389081661512728584) (lf 1080987066810892384) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11289668611578869858322) (lf 105014366601224) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53332555817045) (lf 990885382684229640) (lf 53332555817045) (lf 53332555817045)) (node (lf 3285391) (lf 8117459208518689669180) (lf 3285391) (lf 3285391))) (node (node (lf 6107389979) (lf 123151745351704) (lf 6107389979) (lf 6107389979)) (node (lf 68723570745373) (lf 12819005460) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925283) (lf 108861046964236) (lf 1925283) (lf 1925283)) (lf 3178821)) (node (node (lf 6509830173) (lf 1134999473396187176) (lf 6509830173) (lf 6509830173)) (node (lf 50033081278475) (lf 12819251250) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911055) (lf 127554355527716) (lf 16040911055) (lf 16040911055)) (lf 734172510832263184)))) (node (node (node (node (lf 1204359) (lf 94568939094040) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 837764093523214380) (lf 1351717) (lf 1351717)) (node (lf 44535523139655) (lf 16376127604) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880243) (lf 93469628776486) (lf 16577880243) (lf 16577880243))) (node (node (lf 7453250302387237781643) (lf 16912769148) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129204361732267) (lf 1135023662652096584) (lf 129204361732267) (lf 129204361732267)) (node (lf 14295916693) (lf 1044950569250971730) (lf 14295916693) (lf 14295916693)) (node (lf 16980598973) (lf 13288210502) (lf 16980598973) (lf 16980598973))) (node (node (lf 12013756563) (lf 774698305577123856) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 122609640030216) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709890978005) (lf 945857082320945160) (lf 123709890978005) (lf 123709890978005)) (node (lf 3424537) (lf 1098986069003206724) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663781805736280076) (lf 100066027552796) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 565315) (lf 1044940126843371540) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 9003056020057410568204) (lf 16577781959) (lf 16577781959)) (lf 3424599))) (node (node (node (lf 2483200005) (lf 981874339434151964) (lf 2483200005) (lf 2483200005)) (node (lf 56628540153895) (lf 123157516910646) (lf 56628540153895) (lf 56628540153895)) (node (lf 53331750412361) (lf 945860937456959544) (lf 53331750412361) (lf 53331750412361)) (node (lf 138554908754132) (lf 8560136018197622521894) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 6346382602072256233604) (lf 1008908582051905594) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460059301) (lf 8265105231896812109908) (lf 103915460059301) (lf 103915460059301)) (node (lf 12618104422856248573974) (lf 765693303332175880) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2105583) (lf 7305757431078695960632) (lf 2105583) (lf 2105583))) (node (node (lf 116558702747794) (lf 7896134284241535614992) (lf 116558702747794) (lf 116558702747794)) (node (lf 1405154423445192728) (lf 9396019212) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 794719) (lf 108857020432392) (lf 794719) (lf 794719)) (lf 3162411)) (node (node (lf 8117288054694580748428) (lf 8855401011470265925660) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 47834058006599) (lf 1004418176631062564) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958123) (lf 7231952420594004721684) (lf 1958123) (lf 1958123)) (lf 3211625))) (node (node (node (lf 11208351879) (lf 819749701120606252) (lf 11208351879) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 116562057658446) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728595) (lf 1004413780731969604) (lf 1728595) (lf 1728595)) (node (lf 2023609) (lf 127554758180906) (lf 2023609) (lf 2023609))) (node (node (lf 13892706443) (lf 1080977171206242382) (lf 13892706443) (lf 13892706443)) (node (lf 96218744414351) (lf 105015306608690) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357895706) (lf 891802890870751240) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056881) (lf 1044936275599687736) (lf 1056881) (lf 1056881))) (node (node (lf 18143619751945) (lf 1134999473395925016) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227824150620029098) (lf 945860934504169484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564941984) (lf 8117306059743079727116) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3277113)) (node (node (lf 1269911) (lf 113260972589096) (lf 1269911) (lf 1269911)) (node (lf 44535120453641) (lf 1099000915765919782) (lf 44535120453641) (lf 44535120453641)) (node (lf 16913350828) (lf 747687703466000420) (lf 16913350828) (lf 16913350828)) (lf 3391869))) (node (node (node (lf 79791760605869319544422404) (lf 13087719478) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128105521160359) (lf 1080963973643829302) (lf 128105521160359) (lf 128105521160359)) (node (lf 8929206032956583854226) (lf 1044943978019749958) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980599019) (lf 120958627840056) (lf 16980599019) (lf 16980599019))) (node (node (lf 9731948684) (lf 702640708586242064) (lf 9731948684) (lf 9731948684)) (node (lf 102816619585683) (lf 1564680) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241869909) (lf 12616957960) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 8117477222917199183932) (lf 3482023) (lf 3482023))) (node (node (lf 14698127515) (lf 1008922871206674456) (lf 14698127515) (lf 14698127515)) (node (lf 139100906021021) (lf 1004403881905946644) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852597349) (lf 120955675049996) (lf 7852597349) (lf 7852597349)) (lf 3342661)) (node (node (lf 270353) (lf 8265096200508301541416) (lf 270353) (lf 270353)) (node (lf 1053962173398212802) (lf 13154902084) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974385) (lf 828752496758816804) (lf 1974385) (lf 1974385)) (lf 10939924496)))) (node (node (node (node (lf 1597579) (lf 107214597963800) (lf 1597579) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 102266258800686) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 113813078204559) (lf 882810542271004722) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 107763280150566) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 24740957888523) (lf 927848737836482614) (lf 24740957888523) (lf 24740957888523)) (node (lf 6862972516324592599178) (lf 1008926169741606984) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832804037) (lf 1044957723861254236) (lf 14832804037) (lf 14832804037)) (node (lf 16980549853) (lf 14764703824) (lf 16980549853) (lf 16980549853))) (node (node (lf 46731190509587) (lf 9664266256) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669479) (lf 127550328922120) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733455517) (lf 891816085010481160) (lf 121510733455517) (lf 121510733455517)) (node (lf 3522845) (lf 909835981749305414) (lf 3522845) (lf 3522845))) (node (node (lf 103914386186381) (lf 123155772080156) (lf 103914386186381) (lf 103914386186381)) (node (lf 1614019) (lf 12819136548) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 8560027921910960783380) (lf 1908841) (lf 1908841)) (lf 3375457))) (node (node (node (lf 11074117765) (lf 11275624488) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952419553314) (lf 113262180548666) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 53331750412305) (lf 1098983324787834936) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023655) (lf 1044926379995037734) (lf 2023655) (lf 2023655))) (node (node (lf 774704907278172292) (lf 113262784528456) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12684992683) (lf 8855446078252865290324) (lf 12684992683) (lf 12684992683)) (node (lf 16577650887) (lf 891794094777597960) (lf 16577650887) (lf 16577650887)) (node (lf 2056431) (lf 7453367412465659838520) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 8043744265628499492880) (lf 1237015) (lf 1237015)) (node (lf 33539064487979) (lf 860290892316508172) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 120952453726216) (lf 1843423) (lf 1843423)) (lf 3359023)) (node (node (lf 8117414157133615890572) (lf 94569274638376) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98531217821732469624815622) (lf 1044925280483532836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943819) (lf 846758099175309332) (lf 16040943819) (lf 16040943819)) (lf 3375473))) (node (node (node (lf 13356032135) (lf 927836092177694764) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174565) (lf 131955623329876) (lf 31338833174565) (lf 31338833174565)) (node (lf 102158438020456222141603906) (lf 1004418178778546244) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443580601) (lf 103366038880306) (lf 16443580601) (lf 16443580601))) (node (node (lf 7600842263877932630150) (lf 1080980469741125716) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 855780147877691534) (lf 115461539487826) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510733373595) (lf 1044925280483049480) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249050849) (lf 9003002001051137835064) (lf 17249050849) (lf 17249050849))) (node (node (lf 10330428900450345598996) (lf 954858784151683096) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1548349) (lf 1004423672578670604) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 6936723446222775697420) (lf 942187) (lf 942187)) (lf 3350935)) (node (node (lf 1237135) (lf 123156577386536) (lf 1237135) (lf 1237135)) (node (lf 57729259970569) (lf 882810541734133802) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584210991) (lf 765702101975515172) (lf 7584210991) (lf 7584210991)) (lf 3359103))) (node (node (node (lf 2885787659) (lf 1597512) (lf 2885787659) (lf 2885787659)) (node (lf 127554691580068) (lf 8265096208204882935862) (lf 127554691580068) (lf 127554691580068)) (node (lf 64327672045651) (lf 122609103142986) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315707) (lf 108864268189756) (lf 16846315707) (lf 16846315707))) (node (node (lf 1204243) (lf 1008885487810838544) (lf 1204243) (lf 1204243)) (node (lf 837769598262853778) (lf 122607894986760) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241869853) (lf 655368) (lf 6241869853) (lf 6241869853)) (node (lf 3293449) (lf 1044938474622943292) (lf 3293449) (lf 3293449))) (node (node (lf 14698111115) (lf 6420223628153316507676) (lf 14698111115) (lf 14698111115)) (node (lf 138551150198940) (lf 891817739512496148) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852564517) (lf 7231952416195958210572) (lf 7852564517) (lf 7852564517)) (lf 3424585)) (node (node (lf 15100813469) (lf 8855446054063609479208) (lf 15100813469) (lf 15100813469)) (node (lf 8634058124478159274122) (lf 14966898758) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194345) (lf 8117414159328276348964) (lf 16175194345) (lf 16175194345)) (lf 878304191582781456))))))
set_option maxRecDepth 524288 in
private def p25302 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe1465d413d8a8204f21d9c39f07653fee1c28ffaa00b0e948024fb98b363ee2116c20f04593f1e0fc8fc69f3b1b647ce4fd98b6a3f627dac3a31f693ef630e8fbc9f4f0e8c7d34fa987463ea27c6c3991f1911a62a084689edb0e247b64f518a423d427aec0451eb90b861c482e085cf0e24173422b841e08aa113c20f044d10b62a2842c853f084c14f42a384260a8a150c2130541138e2a084e2875b0e7c1d643ff87460ffa1fcc3a307f10fde1d183f69e9708547a544278a8a109a212c545084910ae2a2842a864f0e1c193432b870e0caa196c387065911c61d2847086bb0e141ae4357870a0d5a1aac38506a90966108825884ab084412a425b8422096a152c21305490bfe10a82fe860708541814479874a11e2239c3a508e5094e108825287970e841e544c58a861312194c38706510c1e10a8306860308541804305842a0c12153c213054d0f261d083c8878b0e841e243c787420f1a1fdc3a307f50ff61d183fc88ef0e9423b44eb8a8213aa273c54109cd13962a084e489d3150427445578a7e155a1e6c3a10799400e1d290029fd3084c7f44fd5841e3f520dfc215037d3dfe1c38f7ea07f01041d74f6784223d9a1d8c045076140f62f486029f8b04141798fc5025540ee07d805704ad40e60af90378f461c5e3e88716a06b044409d503380720eaa3a7c7d10e9d40c602b81e4a05f05d40da502d84a6002c115502b8c520eac814c7750f99409e082900ca04b128c09b50238e221f32810c5990b2219aa80fc5c90ae9407636682dd03c90f3602f859b0799406e06c80d500490eae1cb83aaa033004c06050178ace006412b50158a6e1b642a650138cf214843534475874a11d2808c38901a23db278cc4871e31403e0bf80cd03c91c7e3b6871ea01307ec80444d582de19cc22c84d4997719ec1ab45518a6e1542656c5e50bc615d20c9ccad197606440c98ca49977331c0c68cae995b32ec656818f1a453c766e78f1d090a3cc2806c397007204a47e883aa88eb187423a500b9d2a36d42428ea888eb046c23a50098a6e1b642a68fa10721401e01f82c701810d661c28358a00b044423b50038a82150c23850018b3216543664fff85260d5a179c20d05e53ff61d2811108e93fee33d83589f2f1b747cb4ff9874a11d27fbc5cd0ae93fd62c280530b5201dc7f9c7b90dff1e7437f4ff18742163c1e447818422164412a473f8f021cfa7f7c0c505a90d6e1c2835a9fdb0e1433d835a9fd705d40dd4fe98b8e02541524fe783fa02cc07c42e587120b927f2c5790b513f8e1708fe18be217b42ba4fdf841601fc1484fdd87be15e41d54fdb99ea039c6b44e1f9c3e09a47494fd98416020c1484fd7841e0b0c11647758f3a1dd27eac04704551c463ce87109fa715fc3c687d30f9218a2116c03f04593f463bb87138ebe1c4a697cd451a92120c6974f4d8b363d327e7c5911f5d10a629f80d308513f362ef80c505a53f2e1b583909f931b4c1c74fc78a6e1b5422a854e9e7702cc0568f3b00ae00927e2c0fd0e151d267d786db0d9919961008fac8cab195433286cc81fb1f4c3a440f781fa074407b4fc3841e010c1154fc181a603d27dfc5750c5e17427dec11b08f13eee37d87709f730c647a642fb804a3d4c17d83289f6f00fc0604fb581160fe27d9c7e10e7d3ec60e981e301e91c6e3d087d90e353ebe33b86750ae93eb606880fa9f5737ac712826119fd08a62df85f48183083c11440bd817a003406042578422095a7d4c08b07f53d361088f4c9ecb151406e8f649f4f022c1fe44698cfa11a42734fa58b7617527d1c53703f63e742a78fa18ed21e9e3d487a69f3f0cc47cec1fb07253e6e01e810b00493e66339816f068d3e5e2f186cc9f2b15041c286850d993e4e31a86a6837f187408d8302837b06f40e681be9f23123c082812a9f1f15ec1104f8d8b1201541df4f8b84c2087c7c4c0751f0f1cac37dc7d50df53e1633d86cc9f071e543f087149f0309bc10f46ef8dde1f2c3154f7f8c9a053c1944f7d8c0217fc3664f7b890e041c0954f798afe088a7bbc12b1eeb1cb4387c7bd0e1d3dce34485cd0c4a18142ba4f71895204da7b7c1d1039e0b94361832a9edb17a4172413d8cf2139a09bc13d001e04da7b5c6531ed3198c366410d874604327b3c59104ee0c7402d82589ec3042c099410d8b8e02541fd4005800a000c7b0410b821a042c0f24f658be610a2171c38905c53d8e2a285f308593cee0cc81a3015a07940858211017200940cc81a31e753d2610a8f489ec3182417947358a8a10a237ac6f50e691dee3ce877a8f031f843df47798fa61e02374c6e90ef13d7e3bc87d30f690ec61cf83b08e6f1f4c39b478f8dde1e3a3dbc58507791bb62d484ad8dda1eda1d8c4ad07610b7e1c482de9ebb129c7adc39f07611cce3e98732875f0e7c1d74f59841e08b27abc7a50e0b1f0c3824f55829205340124f538296051c0124f518cf205dc2734f4f818a03ba7a6c05f04b11bde3d286f70f8217ea7a5c10f06053d26087861306053d1e0e781d703753d160e881d90375087e103821e9e8708442b282f904b524ce7a089391542112c49949398886111c21789389e83111479fc44908662a3279ec0571e77016c0f243b380820eca79ccf391e7600a40168d4a9e773ce465a803319493ce60158031006e329a79bc1fb071d) (q (ReplayFast.packedGroup 6 0x44f60dd8feb02e60a9281bc1f5206d44ee0058015017d1d8e369866d09fa1d8a89cc38502ea079289bc51b0aad44d60ba835aa26719fc3418574a26317cc06e842aa05340a4311512f855a2e7a896cde51ad60ab4726508586c20a1c842473d81121cee2de82a28567177c1b0828705661cec39e8fb30ece0b4c0e19066a1d70ddc875506183f64182895c28706c20acc39d873d1f661d9c16986ab072144a6218844b088624a2893c1751ff544960fb8fcd0dae3ecc3b083928ce702846a943498ce60d223dfc7af0f7d3d5e7ab80eca1e31b540fc90f08627051431d81cb0ea20c4a876d0ed01d9448e0288242a22317cc888512185be077c196511f80da058288ec5c50549106620c911b8f121e9288cc10f05fd445e1d283a309c9444606e82e486930a1c7e69111069144567b28fe92039411e82380eea227076439a471f8e3e065a888c75b0e811a460b2866f0d22065a887c0510b0e3f3a347c71f0d1d443614a82e2a21707642744347848a0b8416f86c303be0caa0b4c169068d407606e901ca21317a416082e2a18307fc860510783fa03ea882c10b0271435e1c290d69f8308047e0505b83f6416a881c10f0271440605980f6a1ff0ea40908dc2a1fb16f42eb50fb83b203ea17bc29905ed1e8e3cb87a28f43350466d826319d11e663cc87a089af1d7c26b50f98722065c38e8768a1ef031c07650f58b7a1752879d0b3075543c62ee80c71f3d422e35f908aa1df093c17bc2f7004905c60b881730049153e36a86f70a9d43b638287228f0b1e643c247bf8f7e17ea875c1751fd943a6369836b0f65439e2548138a1cb1b4c1b29090a1c7044424b8138a1c335dc6b684071ae11e0e3c18418a1bf0a1c72650dd8c8a1b3286dc3e721b3178420c50d78cfe0d6486ac6170d99434e2f082d2a1a3010c7ac50cf8b524336256872aa197432c209840b1d15432e74884091d35432637387290445431e06285df1f3d431606280eca1871afc1ad50c18dca155a85fc5bd054142f60fd86d90aa142ee3698762a1731b4c33687638ec60e423d9c1f7014a42423b1c7b30ec542de122832b03be3db2825c6df2095428e28481fb214542d60fc806d206f154481b8160a1671cc43bb50b180da03c47ab8550a15f031414380ed1f9a3ecc38150ad8ce60f9c26b50ab816203da854c38f0e320582853cf5306554296065841aa1470d7c82d50a18d0a13aa84fc5cb0ae9427605880ab0049426e0a284b6a133115482d5097818e106c1ec85fca12b03148485093807a02e2848c39120ca03b2847c2c901ed0bf633f817905fa0d72837c5df20dd4236068908b85260b8a837d06f0fbb1f1c2fd46918d221c7e38f87dca1130804843c0d301f542160b786730691420e1af90818db207ec836507f8cde1a4283ec16f09ad41ee0688fe6a0f3164412b507782ee13a283ac59b079503d60ec80f4a0e71d7c3ed504da09a17ea838c121032941be0f69066a0db4184835c7690f4e1542834c35f03de142c82d50678dae0e42832c7070ed1418e06882e2a097149c82542b587220ad439e8766a0c31b641c8505f8e36065a82ec0d12085416e36c839120b33e842a750578f7a17f282ace91081e35da829c08b017d41462ee83b708351f1e3b587c6a09f08042ab504da092154238cc7190ed1412e0ff8556a0931e9c3e250478f061c0a822c0d10526410e2f482e2a03b17cc171500f8bc20b52384c0ef0e1217f23c7c78f0ee53ffe7ab80ee9feb09a46f747b38f661a427f1c7690f4e40527eec66d0d211c963ba87249f9f1bc439246b183961ac27cfc0ed0bf61c2638487c69f2f179c2154f938afa40aa7c8c5e70c053e3e6f3857d1be13e2e2418daa9ef317a41704f6f823618741824f4f8016005c09d4f3b807a3cea3f1c38920390bee1c382fa8fc30e247f147df87b23fd23ecc02d1f151f5e2a0900e89ab14e426a47d5805e3f7233bc6771f2d1f4e1c48ffe8fa308447e747cb83a63dba3dbc3990f6d1f0e01b8f788f83081c7c747a98db23e7a3cec0391f211e6e36d8f9285df0834177421b840e086a148c20b05210fc61cd83f08edb07dc7a7454f8a6e153a1dfc399077d090e1048242847f082411f42418412090211ec209047908861038220843b081c10e4223840e088a17ac20d05e90bc610682f088c30e7423043bd87320ef222fc39d08bd135e29c84d6883314f420c47218eda1c823b5c76d0ed51c263b6870883971ea40e5471d8f521c723c5c7a90f151d7e3d4879a8e0f1ea438347198f521c62004c75f00111cc63af87308e031d7c380474d8ebe1d32378c79d0de11e463ce87908f7b1f0c3e047898f861e223a2c7c30e891cf63e1873c8f2f1f443cb477f8fa21dfa3d9c7d90fad1e663ec87988eb71f643ad47af8fc21eba379c7e10de51e563f087948f071f843c147598fc21d623d8c7bd0f951d763de875c8eaf1ef43ab47558faa1d523d6c7d30f591b9e3e986e68f1b1f4c3c646b18fc61ac23d7c7df0d6115863d785608f5b1eb42b047278f661582392c7b10ac1072e39281ca8e471c8c0e547218e4e072a379c7210395002637980088de31bc400446eb8dd60022373c6e70011410602284ab1eb512d629d84b4896714ec25944b78a7612da20dc53d0835118e1ce84628a9b14dc2a645498a6e15222a5c5370a9540560fd90149977) (ReplayFast.packedGroup 6 0x15f45758bad15de2da41e9802f02b2123c8db8fbb07552bae5848aeb02b22dfc1e99176961315f401d82210e5e1bfc57a8aeb95d6123c58447bb97ee0e1c1c4859104b6005c005878104ba09d48da8b010afa2c2401787bb07561ddc3988221173d2c262be8aef161200ec110872f0eea2c441d54ba7805e0eac7dd8074963b2c24588c3cf16212c0623d813895fb0b2c2de82a695eb01dc3ddc3d317f91ee61c383890f0209dc5f8409d84362f1457e809d185e09cc5f8409d84220e1c1c4809d205908361388c4a813b46d460a8bf717d61eec8dd809d15f60aec1628af51f0e2c0204ec7bb237646d460a8bf717d6027461182bb058a2f847c38c44813b46ec5f78bf7163a305412e87bb174e0834163802f236a2fac63283ab013a1ee2632c58518971dc42568fe48f7311ec0298585005e0e5c1c3838923021f7c3da81590dd22c941de8139082a03fc00d80170dce096c1f5856307f62d3a04ec585236a2fac7f28053005e0e5c3da87b90dfe1dd48db80750756056404e847b16de1b9c07f8138985f08441c3838920592e9e1c383890016089412947bb982a2fdc3dd8af71eb200bc8da8beb174e09cc12e804317e22dbc8de8bfc97d70f441ef8b088f7746d45d3825d0e021eec8c08bfc977b158c2eb4ba7870e0e24129800b01812c765d38b1d17d60aec8d04b1d974e31942be8ca3236a31dc58e83d3070a46ec6178f8718960b148b44ba78af22fda57ec21b15fa2ef42bd8579174d2ef6632858117792bf610d8afd178931c62b185d0989f16ec7d44b0389b211c257ecafd173d27468b389d095fb46d41c3838915fa2c0c63b8c4f18f60e5c01d8b0904de0f7c110872f0e561dd425687d51fca11ec241848f0b0631c45bf825b0222002c09c4b039606470460a5027891e409a8e0c38718de470412e833aa36f014c03b4c6f8d761b1c3354b19806e0564135915095fb2c6457e8c6f182a00ec8e24c6f8c4246dc01d8397236a31dc13783df04421cbc3ba87d508f631bc5f08661236a0e1c1c48f87188a1a8431b82830aca09527c3c385067e28f2637d1a105823e1c5a4840918dd2bf68da8b1d16122c648e0826d0cc22bf28e0c03b2382088258cd1b5189e2c0e6328b030b0a09bc0168b18a38b16141378b1987b22c628e1c00b002e04e28dbd1bb236a30c48db8c2f238609bc57d51c3a38600ec8e0821ea3870e1415491a117b60aac8b48c1ca3831cac2569180a37f43cc11051bd80a6056403b51bb870a0e1c1c491b986020bfc2b2801704b546de1c28387236d307e1c2838718d6467460f51b79846467463d512981120a9a7c3c3850712326e2e38095054d31d601687c09773002c1d74bb184e63f0a5b0c00f1eb52a3637387290441086e5e28a8d075a086c1d74b2b8af62c6686787c0961b15fc1104ae59f0e01da10dc47b236a0e141c38389001600340078027008a011c020825304b609742b185650b061644153830715ca086c63b8be116fe2eb4611857b055a041410f872f0e2204ac0c7849f18e9086e5c48385070e0c1c1c482a708f62c345778af515f60ab4082821b0e5e1c44095818f093e2c62586c385070e0c1c1c482a7236e0ff4586840b01022cac5b083d9093e326a5b0c20700a60e641c28387060e2ec437486e7077e041c08284b108f230aa595c49f17712b961c28389054e2d845a48ae5165646e41ec805307f61f0420a8c278e521ba43db4be38f221cba5d8c6f90e5201d4052915a951b2a341d64b0d970631bc5f18b0d1762309c1cc820b055a01fc02981052252456a8dccb61164a2d2459d8b4f15ca2cac5998399041a041402980830f8244a6378872e951b078c36591b508561aec0e983af00823ec449c849f0aad24e68948939151a10d449851b78d82076c249849f09cd46d61c383892367166c02f825aa31300dc0ac9188a36316ec7d351af802a02e28d6c4d91f4d0e060c28689070146ae24f8f5aa3531cb43d88624a34f0e141c3811b0c3a0c1a8d2c5bb0ba10a7e1c28389053d468e0238f5aa3430e141c490bea33f04a48118628a33b184c180519b858e08b28ccc3631491465e19f8a48a32b006c09c519388f60eb28c8d1710441463e308918d8d3e18da8c5c99906ca268a14fc089053d46260948f750f81461e1ec8585230b014c1df5183806e04a47ba8220a3030f442c28fe4a2ff12e47fe517d897245ee2c783caa2f3182c0848460a2ef0e1c8baca330666258a8b9c22322e318a48b7c7b10e5945b6007822aa2d7182431451698d420df28b3c331066625428b2c6bb070e1b1c19d866aa2c7177c2fd51618cde1eba8afc3651479424636b81f7212142ce859821e88db15941e4846ca2bb084c10882e088db11b426250d58c364352886c025203644328adc03704354566372904ea2af0b8c1728297049215d28aac5bd0ba1436606590d8883307e406384190aa1454e016826b0afe454603b914f9f0e08828a6c1810d0a139a066c0cd019e0092832d0650725452e1ba8fec9e4f13c41f384311e4d452636c9148a1ef07e421f90f6a29307e42288550862b18ec0a28314832f14340cb41e983d21a4628a8690a28f09ac6f7469186ce1a428a2ccf51cf209bc6f14f9b8112084c7cd5143811202fa560c50109f62b0282fd05f0a9945060a784c48233046408a81e4a27f142428584f11375))) (q (q (ReplayFast.packedGroup 6 0x1c443ba87b10eba0eac11c828d932e28c40dc852906ca28ea11cc239183a11ec1b2862c847330745b9847b070a074c0ed8a0504720404146812d13320dc419981b90a4a02cc3458a45123a0d9e22190b4851b2dcc0838c2b03220a3211cc12b06da18b2064c581007611ec04e838507120d9c5cd8c4d15c604145f0872f0e221dd409583ab030a06440c58189132e32841878363143e0db411c8a490192148c3908a450f56110c2a5436796de2fcc08286090b0200ec1b38be087e3160401d8b3b164a2cfc5f38b67020a088c30483678e521cbc39680fd0e221ec417a879d06ce18aa1c0c4a118590a3e23d812b020e1254615428b88f612542508c37187613fc393421b966a2e7c5fb804b08f616d41478235043630b42068c2884370b241458c17020a0b2404e860904360bae1308af6851f0b245128b8308022e22146c49118590a2e1c291688097012c5fb423f803602ea11dc57f0c12088417980fd0e5108d60d9828c843700dc2bf828b0441012e10d8b9f0b6a027401d8581046a2cec5928105047e2ccc11d8b3d0616097c11087290e6603f4179855d0c0a182c1218b57009601545a48385071212e41e58ff90ac6006c153423b8476123c5f6423b8b6a2cec11f8b33020a160401d8397013a0e141c38389146a290451182eb046208843948731047508fe082823f051d0bbe3798760851f02741c28387071228d45208a6d144508fe082858100761214245848f16ae2d6c5b38611047e198459e423f813a0c2c12f82210e521ccc07e877905e60bbc2af855d047e090c147804b00aa2d2425c83c708e2105426884d907e22d3a11ac23516de122c14681b318210a361c28bc4846f07b487c4235846a08dc5ec428b870a1cbc39687110f6204ac1c0862a846f0af414f423597de2dbc11a8b8b182d08d6082858100760e5c04e8209070a0e243048a8d0f8608841548a15046a08dc1188a2705160a347e74a8d8c1245c2536c28f047128962dd85d70d4a2e445c442398b0200ec1cb8209046208e45464a15870a0e1c1c48a6d144a0a1c50a4b438d420b245f247278212182c231421b97e62e7c2da81d303b62db45a18b3b164a06d401d858117ce088c394872f0e22086a11dc09d04120e141c4823a8437041404e899706162cf45f58c1f06c60e5c04e8209070a0e2450f82390dce01f410d423b847608e439386e70b6601f41534c1f8f3a2fb63308b6697d70e145f4ca0506c6264a5f3c2a9055646845994b6d973e16d45b68bf697b70aa4155829f17b52e462068b9097cb16ec2eb4be184460aa4155829f17b12db61c28be117ca2dcc520833f16d92f962c0803b070a074c0ed8a4106c20d8c1b2822314162674530872f037202cc29387110eea248452e812d075607dc22586d921612f865f08b73091e30c42428c2b0c22122c8c68c2c97c32f845b68485091e122c57a8bed17ce463c5f44b6d95ea2db25f0c33f070a0ea451e4bdf8e9a1c9a5e2c2c906f52e2e1c28b8a932f0e141c38a3106c6265a5e0c4d308c52e2e3508b8a975b128c2984b9783ee439237ac6f50eed254e0ac895296f3157417945b58b6a2de45cf4b8b85920df25bac15916e92dfe15c829e96f3466c59a4b7587be40322dac2e90b6a16042bf8c1e96d3005405d4b09801e006c05c45b597ee00ec58491a7013a16d412f8b6917162dfc5cd84830c0e46425b4c09d0b6a097c5fb803b04421cb43d88b79091e2da4302862896d30e141c383008b6b2fdc58485b516d200ec8d38b75175a2f045cb866919292f065bf866919452eb601d8c3d186e2e5c32e8c3e972f2c741104b75972e19a45ba4b7f870a0e1c8ce4b79870a0e1c8ce8c1696d30974590c38706762fc258ec607090e45c2588c7b10c512c261c28387223116d61c28387223216d257dc4830c5116d65b78afb0076027413191a70f821cbc39687750f6216d424783ab07b63234580c6070c5116d61c283870b6a46745b345b58076027413187c10e5e1dd42da8b01070a0e1c1c48089054e15ac1804b01a34e2f9c24283ab07b62f922dac03b013a098c3e091a7070a0e1c2da919d193116d604e8587070a0e1c0838485060218143098397013a0824394878d0f5a118c2da84d12362322a57dd1a718b60e745a1809d0b0e098c1748209070a0e1c1c482ff22320c0460f80ff00362de4302856b006e121c15387c117be1ca43c687ad08c616d426891b118a92bd61c283890b7a44a2575c05315d52bbe03a8ff30b4d2bae20b83bc8f7716142d347b98c223fe2183c1071ef618ac280846284370e141c48afc813b2f141c38389043602743c082750f760c1c3dc8aeb007600bc5774aeb870e0e243c08275173e16041c383890f020974110872f0eea0e1c1c4859104b6005c0058aeb21ce2c82575c3870712164412d8017001646d45758c7b07a62c041d54aeb870e0e242c8825b002e002c87347b9860e1eec1c383890b22096c00b800b21ce31aa183c7bb0f720c1c32e8c6a860f0e1c1c487810b22096c00b804b04ba46d457583070cba2e6a183c03b0b02088439787110dfe1dd458483ab162204a40828107060e2bd457d4b1182b22c72183c385070e469c183861319312c262c08b0907522c62584c65d16412bae1c383890f0209d432e8bc08f771ee41c383890b22096c025878104ba09d48da87bb17ee) (ReplayFast.packedGroup 6 0x2c4613782208b4316142c385a1184a11ec247848517ae2c445e94c258f9a16142c38c250cc22f5a612c5850b0e30941ef8af2984b168401c85590aba40aa2d0c5850b0e1f342ac855d187e2dc46178b250cc200ec5e98bd7090640ac2ac855d0b4246425e5d16f04412f1e62383cd17952dae61283cd178d1f362c38585179214fc2a18b6b14da2bcc632802b17a6041c3e64bd38a8615145e983cd18e531966328b7096d716146328b6b18d631dc0158b0a98ef31945b585850b0e2f246358c25020a14fc2a18af30f9b133c0ac85850b0e15642ae847b16ea04a46158711094a1f343148bd698d7160c634c5430a8a0f12579c5430a8a2c2c1e68af298cb14fc2a18c650952133a632c59f0d721b143354bc98a86151461a83cd179126c62a185451361316e2b585d698ab00ec8df4ba3987e2e8a617c5430a8a30ba629c089054531361378af88efb1c043be4c4b80a2454261fd19b187d31160d7853f0a82128c2964b29965230fc0d7853f0a8214b42518b28987f116c59c4b47a0822d1a594c45b187e466c5944c3f987e466c5af4c3f987e101c8cd8f5d168d30fe3c8919b16a530f624a8b108937126c58847d9803604ea2b0c0510fb1116e3c8845b0ac2128c5e242418b0e01441348240987715ec7c04c378af6087a106c3df041930c62de82a4985f161c2c28b9d973a0f345d74c2d873a120c3ea4b9583f61b647f18392970f127c5c44b318a861514598456188b62e1c04c81d503ba2e540da8c2d093e15825cacb95185b10245be4b958a7e150424f852c88b7116c5ca4b6b8a8615142c3858516d60f345c04b9189262e4222dc45b1853129c5e2445b9852104c61643b988b60ee43734c2d8816315a615c5430a8a161c2c28bcd979a0f346294bd78a8615145eb83cd18f930a66438bc5094e10246314c23808a3d6a60fc5bd0ba52e565ca840b170d30762bd803304452fb63098beb821e0c12145c58105152f9e2a085451f690ef602a858907792d963038b4d1ef52d265a48c690f2232242008c90969332445f38b65080a2d225f3c5410a8a3ed46448403193e2f9602091aa97c314fc2a1849f099d2f6e23d8bc58a7e2e6e2a184ce96db06145b64b25892e2c925c8cb6108e52e2e30185d0971314fc0ea81dd0a8214b42b081b49707003c2394b73893e0eb25b6c6890a5d2d9e02383ae92eb11244ba4b5b8f86466c0db4a6d8a8615045364b578a8615042a283c5078e158c00a83fe969f01142538138969b408c3154b498f22322259fc0cb21a52cf681f80f296672ccc1c94b3ba09217f2599d0570ecd2cc65dc83c6964b150c2a08a8c962318448014a8d822211ca536c3a51f7926d6162822693632d341e68b308f870b1486847918a821514393c5bb07ed158629f85410d4a14aa22bc9b509e626c21ddc68503020d6a1a5d0cb21c10bd602f907483271b747c240f5839a03d2004c047075a002424f8cdd0822336a04fc3191e860c0a004c4570c0e0eb423d82070afe1c9c00482ad013d002622b857f075a11ec39382070c0e027c17a80270ac2115c1d6847b0e4e00243038041008a0034154879107761c447bd8a6d054a0d2c24f8192877715fc3e683ba85eb009c2b084570afe0eb423d87270012181c00687c305520ab417a8791855215fc303818f0256175c38886890f9a18aa17ac47b0f2229b4152833d05ea03f43e483ba8f8715fc23d82070c0e027a3c8c49f1a111c9e0228cb88ac30eb40228107093e331c2088cc2877718ac34485d680130eb402285bb0012041c660840b093e331a004c3ad08ae16ec303847b008e0114013800b001232d466082070afe02041dd87290ac10eee2b185b3073a1e343d686e708c212c41dd87908ac3088c15685bd196d002622b80090759027e8b887c280130024393857f0c0e11ec3e786288013009c393857f08f6011c59285b30c0e0e7438987311ef61f0c0c7809f00122a345888560951b158c303847b00163f4c23084b107760f2c5464727808e16ec3934b25840e082c2de8ccc8e4f33642058726951b127c69c4a6d893e33ba393c49f19b9115e5928d3d008e33840228cc9020e0eb423d8027001e003422b85bb07fa134459987370f1a118c393855f0ab618146858a1f1a4e29b45468cf11fbe0cf41824b33875a01146648107004e1c2c23d8b3302552c961d6840b16492cce0c78b25893e3522546c2a9055a33c42de8a8c943f0ac450f4aeb8256118c3c6870a8f230f2c65f474b8f221d2a571c2b1044529b62de82bf14da45341524a8d86960a92536c6a5144d29260c68f7a947719e42714a278b7a0afc2eb4a258c9215d250fc18d1eee088a50ac5bb07f5265e2e383fc923b1d743bcc6e10d991d7632084ce8e430ddc182468b8b0a0f6457543f18b0e448a1c0c58507b216a21b8c4b1099d0a3e18c8302851b19348a0428b8076088a11cc29902fa0d5210dc03d0276032600d80be80972e7c2da804b08f62fdc01d85810436032411c8b3b164a2cfc5f3810504461ca439780fd0e2204ac0c8836316b60bd424d860b16ad08e65f9828d0b0200ec23d809d17c21ca4397878d0e2208e41858b6f020a04ac330828a851b160401d8b73183a2f843978711051e06441c04239870a074c0ed8387051903262c0803b08f60e140e981db070e0fc40648c1d17b630c45f0872f0e5a)) (q (ReplayFast.packedGroup 6 0x155a05cc011003a02e287dc00b235d43e60dd84a3036940b635f86c320590e3e36b838ea1e3184c18150ef81a6109a837c05b21b52f6e2c983c494e7050c0a08a7285f72f6c17d4a47839e41ba4cfc99f148926864d08363148d436e36586bf0d921adc86d50e78b7e0fea043c087010a0792872c059079143862e082a2a1b7400412d50d3839a43ea865c1d906b9152e218854aa16b149c8ac50b18a464562079c1cf01e51e5e2f185d68a9b04fc19641978a1a15340cb4787824227623bfc32f064d12ce1098211042a44821f1d0a922b1057603683b7028642943c387170efe1e5c0ae83e3090a12ca856c437076e42b42a8458b8b1616c2856d11b214942a634f85d6a133121c7694fc983f210fc2a84a098aca15ac2fa471d94120f9c507415f824207cc1b685131f921d943b487170e3a057a84bc51d08d142567db80f682970ca4193814b04ad33be1ab8cef06b141d60be82a2a0df077c07d50598d7e1b0c17c905906591dee61d877b230d41660eb835ca0af00f40994c538422085419341958b82314a0afc19502bd41462db85d496d717bc5b55049848a0ce414047cb848a1f2a81cc213042234da819c08d05451e1664f8785194140b627581d709893fce0fa81411fe540ae08389b2a047148483b501581462652801c01b002e037a7f9d0390a953f960a7832c896b13ac2488532828b051425a471b9342048452f454d8e3615327f1c053230e1df403a4f839f0605827efc50d06da34f2375c0750df61baa645c6d920b2322a7eec6d50aa13f4e36a85489f9f14642744fc7829a096a039d14f00e53ef60298d390f753eee08581509f471b5459d85509f0f1b6481b4f85829e0caa7c0c03b04413dde7608d1507a63b2a38fc1ed06da3f220e3c1670e3e3f720cac1c703292446787805f0be63092486c911121a3d5e21e890e9ea307cc8544f3b811602ea79bc18106b93c3e02f82569c0f016c7874e0599b6381c7024df580ba13041e54df39be637d46684f238dea2bca78ac141206d3c3e18e82589e171d3c18a4e0787a6381a6fac3d31be927164e28f0b13850d361a682a49e170edc4e34d4983f634ea079c1df01e534f680a8fa1191534ee36c906b191534e67f980749a6f034416f4d3181a2441a685c089017534260d7821a8183010c0604cf183fa03ca677c0910545338616c82a099bb084479d4b9d88a62e720e0c6d303812d962438b6496eb15e45ba4cd9a2ba4432666cfe122ad0c4e29d8312998f085487742fb8ae20bea26ac4ef09a931962408c64943f00cc50f4cc184e2462220cc43f083132fe22090f0832f07bc0cb4cb78dae41ba65ac1f7212930ae2c58c2a96af07e45ab4b118af62c42651c03704412bce2bc8af283270e140c94a4980622922560c4f51581328606590da993f05bc8564c998872414264ac1f921312f6e0a58bda987700b461d43f184d20fc2648c49722fd32360ff91368fab0e5c3ea4c8b8db23cda39ec2c10e792ca608e8b289913034c7cb4c7b8a823d42598c487166131de26c83fc98eb042c09d4c6b8b1616343664c478a36430261ec089010a0b8a617c6c30d7e187c656446d83ae073c0db4149802e05242364c2b8b6e15d2612c59307912ffe02c81e4928f110c2238445128d2f6e125832a97ab09c48a34bd383fa033c0f24bd197b62f445ea83d917a52f465ed8bd11a560f546984bdb97fe2f545ed8bd297ff2f446944bdb97aa0f847854bd397a63c525eac3dd17a92f5e08289b297ab0f7c1e98f2297a70f841eb8f0e97a32f446a083d11a6d2f461ed83cf1a750bae175809c979f43541824bc98a8a034c0f24bc784220e842cd8fae91ef07b40fb81f311ed267e1b1899e9783171c04a852107f92e762ee80c70ed21d9c383878b0f7a425c0774b6b8bd615d25abc0c508aa3d5c7e347db8db23e8a20dc0c70882177420d47998126137c1fe44d781120a9207cc20101f1070627e866d1fba1d8c3ed81c109ad135626a87990a952cc601b8b64964b18241794af387a240ca4d9c0371eee088222bc457136526c6149914a8ef71dec39747cd805646f22d0caf30b422c9461f8b9d0f9a05645e48b3118491f365e28b9d09262f4c24f839f178e2f5c3e6847b15e6167c2d08b25187e00ac35c86c51faa26c4139866a9363011c5b58bcf17aa26c45ab870b17a21e345e04bc7973a12945e249b196d604940c8818f1eb22f1c16189b0973b16845928bff0a8a150c1e68bcd23361e444d8840917a12d863528382964b150c2a28b9c8b432f142d08bd3164a2f5c3038af3005a09bc2bd847b23212c96579826f0b3e2c945b88bdb042e12a4330828313b12c965ed8af304de2dac8c48661179116862d08c3d17ad16862a18541074a3ef42d08b25185611ec247847316c22f32615caf304de31d439687b10c1215ec3144b25964a2dc2614c3770d4d2f362a1854517992dae083810516d62f4c30e85a0978f150c2a28bc6972309bc2bd9189000e2c625b5c5430a8203fc083847917a51f362a185410c0e18245e98fbd0b43150c2a28b6a8ab316142c385a118562bcc2ac8c2916e115662c28587188e2f5c2d08c2b0ab215742a1854100561f346178b110e5a1ec46348b9117a531a624386288f9b161c2c287cd0b4230ac2c18c69184b30945e74c6583221a345b24c478cc21f32612c2731fa9) (ReplayFast.packedGroup 6 0x3fd45c244298bce10a2512c5d50bae179c36e86790d9a191451252298ac61752913c3db07c22c1458ac3af207e0eb4573800909262c52912c41f21c9488e23f848d24463172179c03d05e5488e6488b7a85e3182417852218a722a4224ec49d20092c96082830b16491e3e24183ab0f1e117e29c853b0c0e117a90fc3e1160940d60d790248c17069c81a4085810a022c39a42f3835a414a03ac60b05e500a60148074841b161c10647a3808e3d6225bcfdd0f4612da645c1fb191548761c386430d99486e2f491d2932f02544cb521180be484290cc5ab0ae9485e320866a847f003c11f4f3d9e7a096a80ac0a520294856484806d12a1484e4b1806b123d48462cd83c891f701c403788fa869f0d3c88e52078bd23db490382e0a2e715fc8b9516fa2de088a907c01501aa09647b646158c321854366520d8c8a1b3430c84c4a4172854086920981aa0b8a24cc4990759481e06a82a4a40b164412c460d8c1e18343665203899a18da900c67b06b947fe7d386830b8e0d6a7e5c1f71f95403e065900e9fdf17841188feea3fb18fc31e8574a3f71b8480f863d0c5e19aa832c1f720c91c260fb80c70dae17742208708a0cb419407751f98bce47de3728602a23f07c488f47198e320e4a8fac6d503f211542a851f38d4a06da8f8c0d3220d47be33c8fa688df06dc04c804a80f711bc275407980f6000403c51ed8afa1e743048b4ca3d70f145ed8ecf8b2e1b3268dcd1b1d9d47a617a82e50be62f6a8f3c21105cd3cce0fb8dbc9e5307dc1c844d39e523cd42698f329eeb00dc1108f75024547967468e9f091636b28f1ca0b06c229028f0ca0710bb0dac52a485b90b6217401251df8aca43927c5cf8b1d223ab42478db0a123110484851dd8796016439a51db8b860fda8ecc5b90ba5475e2ee84390bf941ae0fd906aa3ab16ac7d750d9967e43643eec78b0e8d0e3636b87dd0719474e2d7812d8dc2180a093c581090a041c8c14003825a000c09351d18b1e16c28e7c9e506c6260a8e6c48f1b6d395e6bc82ad1cad2cc62bf8b309feb06bc7fa51898dbe46227e7c6791f9d42962f090a499c3170467041498c8a0522588c02d1621408e33c90229f0b19347c24f0f8b363c3a893c377224d0ee61cc83b8a39739e473683d11cdd24462ca8910a39317fc2c551c7882610346c151c58196029c89551c1881a100c74548ed91ce23b422c88e0a37f16fc1fb517793da11244f550f3888a27fa806c445157d402e2228443085e2ac237bc4490ded36be8bb8daf20153f4e2088f8f88263a327c5cf8b1b6a12246d54f8b891a122c74a46f78daa1bdc7e94f898b2a09522fcc5f9072535866b083929c6b124c7ad4dfb99ea39e41348e1a9bb715ec1ec80531f111f1e4f389eb087a27b22fcc7c70bf1374e4e18369130536f66b090669b7739e473683df19e935863e38f8a9a8f122423e8d46996335641308d60995332a41318cb09aa335641348d509b6f0a2c2c0803b21e533ae24f86a699cb36dc6de84831b75338e1358ce299bf041c242900c99a3120c7c94ccb9ba6339466f8ccb04ce3342672cce504da097c6754ce599ca34626e9cdd304e209941358dda9ba738d46e982691bf538d613782611c693b762ca825699cb098c6724ec9805e3e4a664cf8f0afe160474a4cc5998a123c2428edc998b3b242438ec2997b46fc65e8cc5090633228dfd1bf091e12146a351bf9a66121c69651bd84c246028ddc6090c553fd601e849d20693a267fa8d051d12333a7fad1bb1fea37428ddc26f04c238aa8dacd0504da333a8bbd00b090e123c74740c9801e0322744c26f04c6338a71bc6070c5538067008d2519a6098c6734e019c6e38041348dd49c6f09841378e3699f733ec7468e8919f133ee8bb8e89079e33ea8bbd17719fd3a261eb83dd1d1146be54a8a89087a2a4a8d5ce1b19ea09846f1518f93ce10c44f5518d9cae3a1c1558dee9c7f38fc67f8ea107be3a3271fce3f07b60f8467c4e3f9a0a0f747494e33948e434c07d8bc921c908de1b182369baf110c22288ee99d338cc6eb8ce919b5375e132826b1bad38ce7198df704c234523d0ce3f0f4133a612f8ce8a313148c2ab4e3f9c7e09a41378dd69c7f382c1308e3e9dd33ba46928d1d07b63482774cee907c20f7c7724ee99dd20f7477f518180a23e22870c2d921c13e260168f89044108a620e8228a2ff00e42478f929e2f187478b517787a63a5a8b8ce6d1cde0f4c67a4a178972133a4d2c9a506d20d8c50b49a5932a0d844d2423782ca08da364c6cb0d9245a608c8472a2cf004400e80bea09b1124826515783f607cc4b751519e822a826e3cdcb0906371a1c9c6d70725453e082823a9f171b5c2fd4a6f94ee10f45374daf9f1636ba8a3c3a9157d2a06540833312f941ae8358f9ca0db1b6483645f98dae17e283accbb20ea3fea77bcef7081a100c7714ef79dee1004773494d83f607cc0f6894ca2830a4c0ba837306b5327e27e8c9ea26f0264165507f8222187a839c4091da1328624f91a2993f1b4c1b28c9f20e641fa2a5cca12236152a894c4bd02a1090e109820f0595015602a8242a0e3144c83851218a461a9a83bc51b20ed41be2db85d0a0af0b1c14150318d961b24837903104b53c9658490569e2f046c23b4d1b9a360f4c7644d439e2e3c941e98d428a4b1494860510d839a)))) (q (q (ReplayFast.packedGroup 6 0x2aac54d84290e6a034c2238940885314ec29b853d1556179c2cb4235808e14f429d84cb099a24fc3058235154a2a3c22284bd08522ae2305c9370a7a14ec54e8aad088a111c5658429128508d6371893f191a133426580470c16306429e853b11fa07340e781d10aaa13a427282350d7a1afc23a86690e6a0ca44b889af14f20ccc0af48fd8996011c29e853b125a25b44b88445088e25ec21488fc925b1b8c2ab8047099624fc646892d0a7a14ec4d489af088a111c4db8429120924b6266893f075a30643718c8d008e0484812892d16f524fe2658047127d24de36f8936927f14e429d8a990a7614e429e8aa9088a111c5628429127d24de28c910d1f9d24b62068483081e10045c2491d884a1cd425c83c103b219f42754779a05a109233ec67d0d0215d22a9c5e720dd03e62f38734808f154c60c80f9081a1044023903f17f10bce16482f288bf15fc23f868d1c6d011e1d18535168a2b4c1d785bb075a00340088027008e0ff41fd847b09262cb45128b590afe0aa422f8be3044503e607c8c128aa7154c29b853b125a2adc3bc853915860fcc47280f90746182c60c85351536137c1d6823523fa0ea420e8c6115ba198c48e9222925b1de429c85370a76154c56183f311ca03e41d1860b1536137c2238941125a15d42c78c9d081a1044633903f16c524b686984688aa714ec2a9892d099a2a3a496c77901f2154c29d8445125a413c26684bc925b14e429d86e50dbe2b141f985d08aa71de407c8c1908f60eb42a983f4923b19f436643f58a7214ec3718557209e07fc48e8a99125a26a41fa80a30a222d748498b92923b14ec22383a9120a1444630477981f2163629d85370a7a2aac371904f1516111c49b4553891e1234630441f81a610aa11acc9d091212346338c23173103e611a853d0a7214ec07c84df083e2aa454c8445088e2b14644893e89bf14f429d853715562a6c2228447158e32244a0441f81f208d429e853b0a2e0eb420f8aa515160ea462883d71609107e11a80f909b2145c1d6841f09ba154c28c83f309be179c2e844df8a6a10ac0f186530d9912f654784471275107e3058c190a76325c63c8c6709060f3c54740f9846a0e8c29e853b0a6e03e426c84dd097a107c5558a9b083a137c2c68597888a2b1a2c6c53b0a6e239429a91fd0ef1137e60c8b731239107e26f84dd09b208d43058c190a6a145c2aa8553075a163420f841d0b2e37d40f2891d95ba24740178ad08b2f14d42c7859715c21b322c6c535078a47ac2c78ae0897b158c1f983c481f308d429c853b1532111c49f85bb0a7614e429e8aa9083e14dc5618fa701f108d61d1860b0a7214d429b85bb046a12f456a83f707fa003400e808f075e319c56e858d15be10ac5588555153e11142238acd128a07f47be86950a5d2b7e29c85370bce132c54f8adb888a2b3256ac235152316ec56a44bd846a16ec54884bd15ab024c1fe4a918a6e08d42aa8a878a7229923c7c6c3083a131225ec2350b760fdc3c784b9097a078c365842a897b1e3c25e85bb0a6a07940478c768f1f08d42dd8c190a7214d43c784a31f4e0fdc5438483081e2a4456983cf16962ac6260841f03c91e3e60c82350b763e9c1fe808f150e103c2be8535164e2b4c01c81e50f1e13041e78b4a846b132c11a491d8afa2b7c56883dd0f1d1e4e1ee8b1e846b132455883f51832182c2dd891d09ba136411a848f09062e3464b8adf0f262a1e2078b588f2714d429b81af007a14cc82985cf17762eca11acab11832182c2dd891d074e13641d185350a6e236c207823518062d8c64b845f144a1e4c15482c70e620a2c5df42358a6e0e145698af50b6a2b5456b8a87046a0cfc56d4c03874616ec26e853711b6163429a8f7d17432afc2228a929563306430585bb123a137426c83a30a7a14d429b83fb1f5200742078b6315a62d642c684831efa174428e8519154d2476265891c8fb300343ec491d923a2ac448e8c190c1613645d08b7318ba121c5bd8add18ce13742dd83a30a6a14dc1fa8bbb17522eca5ddcdd7118d2ece1d1858d1eaa131420e8f6897532b743058c67183214d4008802700862ea42bf85d1144a1a6c1548c6b22de3dca558c53d0a6e3d04558491d974211ec26e85bb0c160eb46338bb315ba14d42f3891c97672b741d1853d0a6a14dc469858d1ef92e8626e8ba109922eca2c6c58d0c8a15d25d9c60b0a7a14d429b8aa70c820eb45498c6715ba111433186cd0bce2afa5d0c4c7075a2fe25a8ca9f166f111c4a24ae78972124426c8c770ad611c2305cae70c152c6e2dd857495cf464c60c8ae7075e011c1d6849f09262c6c5dd8c9316222f8c22f4ae7875e30640208ae708be10445ac8b1589260eb2573c04700822c543c9873116221044596460ba44e2fe460c8b37081e1034305840116a20b1c57385bb182646b46064ae78aee1e3c01d8ba08c1710045a885bb0aee2d743058b590f1e00bc573460b89b231dc006801b011e024c569853509224884239848f097a2c9c30581e496a32ecc2078b5097671034154857701320b1c5d9803b0f1e36dc5c2c48f17092cde60c840f081a100459b8c030aee14d41d185bb23623ea42eb8c810022009c01f803d0f1e012c5128c85235a304a642c53b0a6e324c5c685190a3a123c55b4c81a0a6022c7d491f101752e165a88c851902) (q (ReplayFast.packedGroup 6 0x1a5c5de4acb8db619ac31a84ce9593142428189f8958f16dc2dc86cc956316045584ac58bd22a7a4b4cfe10aea16f4171471b8e3625a2561c5b70b7a418a55cc4f51a792ad688890e7156927ce4f9843f13fd2ade31d81431f06426a55ac10d05c128e651c833312d12ac601d8ab0956729a42258924956342cc1d54aafa2220432556c36d23151a8e35186369557190c1964aa98dc2071254dc5bd15352a9e15f873a954b07441724a9f8dba180a54ec6b50d86180a54dcc31054202341724a998b023152547cf0f1e9a40747bf83cc95171a7c2e84a8781a20b92541c0d301f125760638c99223647d248bc5bd0582135a47cc91712ba241c03888f892bb01bc036894e922f270c48b806b12b919363268fe488bb014c1ce86e90dce11748c34a79a02a245a1fcc997203a0fe2531c2590f02015c1714a3b83d6028c8634a25866635820e3c501038d285e2b58636936f0e140e981db058a0dec8f9837c935f2dfc02549a98a8643724bec47b026e3e2a4bdc4411b7925d63038107233d25ce2bf8ae2838700341d740f1820e287c2ad8aea81d703ac0e180f092e325c44be843312e525c6218897492db031c848441b83ee031c823841a928b466c07b49438af20f7c5d349419f121e04301493f8aca18da49dc25f04c233d2498cce31c3524b62ef86d523ea115459d491d998a3392482c5630ad60c140a548ff9e2e0a3203ac10900e923f62dd83fc8f2716b42ba478f9f7607923bcce7d1ad6103c74146af8ade175a356c6ad1afe360c2008d808d5b1ab476084051d7d1ab6207907283830f9c0e0468f8ade1742307c21323cd182e32183288be305c40da45ef80360034099459783e607dc47f458d866208c470d407f841601fc37345538a8615140e445358a6a154c81f8c628aa7151429a85410aa63ed464345538802323a29acb5f0f22321c2028c8e89d715fc5e58e3689bf041c243860708c512f62bd826f187643341c0446ba3ea3e841c94465a24e05d47f581b9084300f488143c38c6215d21e0c3890be21b3211ac1fd016606ea0e2ccad0c0504f60f7905e808f14ec29c853d027a071402384cb155107262c783c4808f011c0e2813d09961632023c1c5027a011c29e853b0a2e0eb4265865d09be2a2a0bfc17f0469071649f813d808e196402383c30942011c0e2813d039214dc1e085e717410f0630985350a6e18341c3809d15ae29fc185866115b107161e181c5027a072402385370aa6108425088db16d624741f985750c920f042754421874a0e8c1d08778878704f449681c50786251425c89708787071409e83c303b210841e086bd0976139a1e1c3f3038a04f4023853709d611943078679078623f447985d71fce20e428a8c1288cb14d402381c508d613ac09e81c90a6e0f0c23288da88d7184427381d703b61e3c3064465838a14d423284e703ae076c3c786cd097e10aa0e2c97b027b011c09e84a10996072429d81c5211224ea0e2c53b0392132c07084bc827b132c0e485390a7604f42668ab4827b413c0e4813d0a76133449d413d8aae07340e4904f03fe11ac29d84bd0146111c02381c50d5a14ec24a813d229a2a743488a8288d714ec482844713510fd60c0868506b10726235897b08d6154c64681c9008e11ec1d6865d09bd0726023847b075a188435781c9038a1ab429d89a912da04842cb860b153a14641fa459786da165a2a9c46b0a7214ec54c853908d614ec023865d1f221114562446b88d6034c2a984cb0a7214dc5a844df89be1e4c63345538996154c235864107811386498844d15410f0606981e303be14d436684e107420f0429b88fd0cf9138626284e10849154e23580d303be011c3618423098a0e9430884cb0bce14dc4d7446b899611ac2758553084e17bc2154553808e11ac2a984b9097e1a3c20e869f12891a3e33c80470a6a1b3434f81db09cd154e265846b09d6011c2a983f30cba2e2c2f7c3f30746011c29b85e717763efa2a9c5530e69165e289868f20e113ae2f783c10855137e1ed921e88d714e429b84cb14c90f0e1d18b1a846b05ec0124047808e08d429e85390a6e0f0c5578a9f08d61cd40698b3688d714dc1e182350a7214f45578a9f0bce2b6a214c1d909d50f0e4a18047046a0f0c2cb85e7074a14dc21484df177611aa214c235078610a423d8a168b2f14ec29b8735084a034c25c8941088e2a6a1e1c597128608d40238537136e1de41d083c30e6a24740ec88f30cf213aa1e1c943008e08d42cb89b70ef20f0c1d085350a6e1afc36585eb0bce13ac0bf817b1476231c5508025089a24c48558a249477111402386bf09d605ec0bf89430bce17ac11a8597136e1de41e183a1128a10a423d8c190a6e23bc01283ad228e2ea462e848716f526de29d853715922a6c33c84eb03b2111439a85e7158d26be5b588c71016114c477497b8a7614dc5314971884a109c35f910a928b138c27286bf2225250e11a893f8a7a14dc52c48dd83024282214c235008e14f429d8537127e250c2148aab154e2acc232851d147510a62148943046a011c29b84c911b62a4c46e891d0bce40324a1c235125924fe11a85390a6e165c532492d8a6e2a1a2cbc2350a7a14dc52c8047046a10a429b85970e6a109406983a1123a23f646384471015165e344855288d711ac5b544298a7614dc11a80470a7a) (ReplayFast.packedGroup 6 0x20d44558363086234ea2a8c3a1073e018c8b843e386ce0e84031839f07c645c4031839f074a39d47368cf51cf600bc28fc60719a11196031839f07423af41ee8eca87c70aa432e901900c6451442043678c860e841d2828d00c60e7c1b382a9112a16bc20d846507c6147c56591cb15be233a28fc2a900c60e7c1d083e3239623221f1c56d07c511961548063003e0e7c00983a301761ab222cc06307420e8c6888d13082e34521b3c45906ce2eec46c8459104a23341d083a5051a239c1b3846511e21b6443581f3170a21cc1228b37068d11961d083a5051a239c0318023073e004c2668bbb119a238446c8419076e23b46888ebd15d60f74242846486cf11644088459104a0e841d2828d11ce050c031851f11e21b641b388cc8a3f20941d083a5051a018c011839f0026133446688e1083201b44768d0f1a222bac24283cf08cb04d46dc44598b5e018c1cf83a1239621fa1e8cd1107a23462228c3cf1a291066031839f07420e947668ec307a6345a0b1c0c721d1056e2cf8bd080c7018c40e40e9900607dc22886d90aa2056c3d288bf0e0a2b8c3b6887080c703a40b18bbb0996018c197857100460c146018b4b045e0cd4420888910fe2204122886f0196106444a8c990fba403a20cc39f074216bc5e84163865e15c40318023060a300c30581df16960e841d2828d01d207cc19a8841112221ec12286d908320e841d18163087a2fe20b1c16320da21541b18fe71059106e37085af0cd510661d0887f112a2244444886f19122e14440416b87420e8c21c844f21de23520b1c36120d9057690b84ce82b7031c21f8fff1f91055605082871ac503be49d893081d303a419a884081d3018c19785710046055419980e902b62bca074c3a1074a03a440480ef051a21da077cae31142234432190b711ce057438440e981de2b8c07487ff113622bc32190b708760edc20d88ba81d303bc0f98ae3073e0e841d1816b113e1fec063843b076e058c6948d35081203a20b5c5710046056e122816a81df07cc57183a1074a22ac44e8803117e0a3432190b70a7a031c4618459119a050c379844101dd055643f815518062c1432e830900c615c4011839f074a0c146798d0119f21d34683415582aa1fd4036887082ab056c0aa42d38d7e1a9a0adc06d0ff10556169822f02aa056c1d083a518060a3403188ab1006230c062853b0832233422c81cb0e8e403c59388be88b305bc0b288c5106a147c57584ce883303142ef82d50e8e1e9c0e591f502de059446488c515d620d2169cc0300c60cbc2b8802302d70c145a540ef8e0603ba0b1c1f30e061c143d29149114e132c450853b02861bcc0b7816511462bac4184063866621dc03187f9177622041d083a5051a21fc44483a507462374033c3b7111a0e841d183e7085e3c7a031cbe3066a0cbc6068063082a190c1d083a5051a222442090b7112a116436b844100ce1f142fe815d8b3e4122033c78b193221fa031cc0d17c60cd419783a1074a0a340f9886f111221042f080630db22244266887f110a10ec0ae406383e60e941d188dd07420a3447185e11112050c0b1888d0c860b4c0b3816b02da20b40318b3f0e8e3ecc3d3878b0ec23f24794889106be07fc26687230a4e1192031c33d00460e7c00983a5050a43ac03187a51f92304c4484063913217843f283950e0a1e24391889108321b4421f8fd90eda1ce403180670de11c8e3718b3b0cd616bc43f8c9911290b4e2f083a503e6008c1cf80130de61c8c3cf87610e8a3f2479482d311220d7c1428fed1827133459d8885027221fc0368cbc82c7058c0eb872317961d1411782d4981b2f8c19a832f181a2104437888107420e94146888902860e8c46e88e31826077c5e5822f074a0e8c46e888d03e615b460c87470f4e072c0b3882d164e22548fa88912096174260cc39f07420b542ef88950b5e2e2a609c3a30742109a606cae311012f8e5f18c03866621da5f1c33517c60cbc0098841068e09141498f5904f52f8e1d183a117c621bc3fc80cb17f343bc4404be3818a21ba5e5c643065511462288b98977f103c2418d8e97770e8c1d090ee97673b9c2418f0297531af43534459912a1774440414588b205125d0c431165917ee22a85fa95e7227403687fa8e4b15e457985850e492e662258802972714a42574b8d9c96378c1568d6897172f4443f46d18da23f2c7d08fc895bf0dac80484ed09e614344628adf10692e162f090ac8a3f147c56f48e38a7614e44714b7b9046050c468480987420e944044b638aee2d924bdc5dd12f52d7e1d083a3087a43bc45f4b5d88123be251dc44d1475153e2ef854e96b3028c8764b5190ee0a344444afb8b023e023a6c57d0c1201d43a687cf15f52d2e3218326968b05d41aa4ad9840e00cc04090c8955b2ab456c4b3b8ae2480a0cbc6d1032d2cce42583b7108d087e2c0821e8b131b5c40387ed0bba07cc59940558b12015259bc2bb04f52cb627887848a9713dc2a54b2787420e8c5704b1f863e096258dcd5104de32c2404c7fb051a2022582c39f07422f4257ace491ace0ab46f04aeb8a362b7a571c5f307420e8c06e842c89ab07e426a4ae18bce109256fc177222d2b7606e8f6295b70ecc61181b68a9f11242a74ad9a332462a56bc94722ed2b568888c2505c92b4e34d86950d992b461b9902e959b))) (q (q (ReplayFast.packedGroup 6 0x14f405c454d8966071c2e780b903f6142c29ec83b0bbe11246de45398b9e071a259c45310a510f629b821504221b6483087690ec2072c21e87ae88a7085410981c7197611ac8b383d087d312cc10983e910720d8c72643e98966071c22985cf0a720d8c41d844907d114e61098e4c896712cc10a8213038e32ec42c8833116e147e0f782150426071c65d80b90b9e22e4285854e89e7177c36a8fcd0e7e17ea259c2a908a7085410981c7197611ac72641c7838e0aa435742ef88a614341774453906e13cc41c42ef8a0223a20f6c2ef0715071e4298897038e0e8c2298243038e1a3c05983a3013202e443c87f7018a07dc5cb87630896222c623888e838f1b4c1218099096620ac0f681c71116019c348887889670db4415446583ee07cc3f580b3102510fe10a8e5e887b18e42a64311816e0f42061c01d0ade0fec278850b0a1223ac41d902311e902e643680b9018640e421e8311087e147c40740c390da030c81c87f6818702e40fc906d01860fa610a82131cc60cfc72940c390da02e406182150422084c8ae8f7905be1afc86588b886230fa410882131ef2235a061c1f920da0fa41af8465115a030c42c8243013232fa061ccbf041e084c15782b11bbd02e605c886d07d2234c28f88ef0bba14f410a8211042640e48ae82df101610f436186bf01860764259835d114a22dc10a821104261b5c0fb8e631ca638941a1830f868a0c3c18886b08a3f08441098f788a3748041bd45138c720cb221ec0b910da0fa4289843d1015144e05c886d07d2115422088d28a0f20e41b188b689f71ff41b187ee887b10f4402446b88d620a41b1885888d70d841b4883288cb0854109835506ae076435f860e88bb2c6c6548ca688b315cc9014453912e0d9443c445183fe41dc28d86b30aad10ee33784fd07ce41f220cc1f712f50fae1b28f2887d303742f9860e8173084c108886d05be45740e886b71ef2155c05c85230d1d02e6436821104263de48ae86b705be07442ab80b90a321a3a05cc86d207208441098f7922ba1adc16f81d107d2155c05c8531041e15bc10985d50d4a0b2a0b3c53902ce07ac5ac43e9a0961a3a1f1c56f0ba90f4610782132259071e1078213059602640e343bf8892322a1d5c21504260dd465d43a58cf21a9a1d1c21504260dcc5a243a18166090a033c18100cd0e7e2c083dd23790e5625c82f486e3193c32c86cc862b16042bc8dee85ab18fc2ce416b8dc219a4301415b82b6470474d84011d21056e74c8e9f080e3a32078c0130cfe1a0c90c40e989f6144c2838ace8197179c0964067842a084c342835c80c702e4121402394c20db44ce4019831a03c2009c81d0196224443f806309962eec00c801315d622040338888803313344424013804613340098135105a018c5dd887f00320e7c440843921fd018e43f80e915c6006436b80cb00c6056c40688d503ee2e741c9415b81d22b8c00c8063073e0e840b588070872056c2c4416b8996006436b806303ee0e4c3b28b9d0e2e2dec88f882281d3006436b806310fe1fe44378453018a20740369064819703a440e85470196006436a806307420e9481b8f1502862d42074c87f0a8e032c07441618afa0eaa065c1610032032c46441618032113c229816b10190516568830481d3018c1cf83a117a219a423283d31d81032e5af8b9880e307e4235406588aa431a00fc47b06e1006644a80190b5e0e841cf8b8a803303a4038839500ca006400f856704b20e8c03183a1113a200c6449011117e21c406585e104620b543a18fb30e9e1d8418a87a91186132c46440e98ace16c458288cc80e3019400f839f074201c444e856d00c633d2038c065003e018c0388cf50cc2004c070806300460e7c1d280e903ee232426584cd1042230c4608a7302c218ec65e8715026a1e545758145118901c600c8395003e159c12c80710aa10e8e031839f07422f443348d0f08a234421cac065003e214442183950fe221141d1843b164e211a1d1c84500c620540a081f10746213c2658b2710962ccc55b43a380c63e1a1cac3a11912211c1cf884517a219a422c4071802619a4037c22b1d1101a628187da80cb007c037806507a201a423280190ace0964808839500e210641d08c8900c60e7c1e983d707b22ccc76384cb0cba0f8c68d439580c60e7c1d08e3107a638ba034c0190ace09648088845113a1634438406580de006400f856704b20e8433086690ae223344228821113a4044034806510e208c471088cd202221c41d08c89117e007c44e82310fd20e7c1ca83bf1c7215dc1d143bf803e227411883a50afa0e8c28f8e42874708c403185850b4a1ed480786e90e863c2c1df4395872a0e7c1d183a51c7a39147238e3b07d20fac2c285790b4a1ed422e87ac80e301c440c8231103d0f8e03188151666213c42184c91092140c2438ff280df0f8c40a806f1041007e2fe801f0672004c11586690cce21147449017207a23322fec01f0ae30e841cf856d8cd22f421f1c3e3100601ac42243e380e201b43f843678db241aa00fc367003e0f46428882500c60e7c2b383a1119a16c403883d11a1d007e1b3801f07c501be03787ec87c7018c1cf83a122e233d4401884500d6208200fc36707c60e846448a471796405c2f486650aa2034403180230032007c009885b117e23248ab8fe7211a) (ReplayFast.packedGroup 6 0xa1c86c8b3f07ca1d04811875b210a23a20f3c1e70682428c031434180c60d7c05c82150422234c45286d30c9a3ca447287690f1642941db88c683cf018c1af80b90282234c3698f290ec23ecc7f7884d041e08440b3c5af04fd0506841806281870084477806306be030c82d4021912600841a085cf003a004405b86e500c608542b782130d2e1a941fd8557126e079c0e6835d028202e40b387ef100a47143fe416780c60d7c05c8213014a359414388ad018e22d20a0c0b90fe620a443280c50282059a1a0c0210fee20ac0f5889700c60d7c1bf80671116140485c40218cb20d0403183790a8e311c01043418ade0074031865906f20fec1b9880f11ae22e447a83410ed21d7c228843b11d5196682586ae88df076c0e9846e80bb01745ff418183021a148a6847506b10f9e04a85c70545031e06381f7014a1ecc1f380ed0d561e0c381463b9e1e3d94908444188823d5a307c2791f8500060008007025117f601d826b15ca2bea2b4c10708c501862b485910b1e018401245f18d861adc33545e186f206f22eec5931d9d004e0098aa88b4b004c4b4459780261e4a1e1c013078516260098ff68aeb004c33e417f802605fa2b9c0130be1071600981c482e3004c0b84571802647522b6c01323f5159e00991fc8aa3004c853454f802648622a6c013213d0bde00982f68a97004c5b5453d802630ba29cc013185514de0098cd8819b004c066451f80263332289c0131f35141e0098fe089ff004c89944fb8026331a259c013213911ae009901e88cb004c656445980261f82229c01319b910fe00987d0887b004c3a4443180263efa1fcc0131f5d0fae0098f5287d3004c7aa4025802600921e8c0130ae90e8608683f9237e48221c5c06307560de441943498c1245ca1a2c6bf0c0507be10a82111555065e0f7819686831b4c1f54311a33626da11bc573046d087e01d821e85d70bac5cf430f806625ca186c4a5075905ee0fd859680f705ec03d4047808e302217dc013059a02e480d42cfa016454211bc64705f5071e1ec8fe2838309bc6ed41658b2a40c2077c0ef1ba2378c1328cce8043018c1af802111e6234c0e088e88043018c2b9802100224304292845903623d6c23b8daf110504d60318379042a449c09a80b910f20a1c4294135841e08441098ddd1c2e01961308cec80c702e41098065026a437c11b816500c60e841f1416f82de0d220b2c20f0426059403182cb00ca071c05c82111c9a387416882cf101e0c346de84492096202a186c063030a1192167c1f70422019470e82131c9a10fc5fa8099059e1b5c03286d911de133481f88df11960ea473e42cf81720b3c09a834505a20d0c0328063038e0c3c18688a9087a412c477430d889a3e7a0b2c065087e059409a80b9042a084410987f310d203142ef81f70dae419c7268e1d17ea1d841a183450de60c3c3d7813f0a26215a0b2c13500ca02e410990de80cb018c10a8213038e32ec032816520960c341b091f1116e10c4456430d80c6071c0b2904b061a219c032843123e2217a0b2c1650bee0c341f1416580c6085410981c71976412c0b2831106c207ec45b431182ca018c0e3904b00ca08541098cbb017200742b791f107f6408c1b088b7115a22d4793854b0a5222c20b2c30d00ca018c10a8213038e32ec05c801d0ade216443490b523e2219c42f83fb20462cb40b2430d80ca0e8403142438a4208d2032c065026a0d8411bc53910a5059629c8864827b358c1558d5280cb018c0e3904b00c904d610a8213038e32ec43c4065842a084c0e38cbb10f202e41b0888f0fee214c449823703f6090c04c806480c720ac0b28063061a04f410081c7004200448c481351b52206c0908882861b071c10a821319760c320f6c5690b6105960b282150426071c65d801d002207b43f984fb062107b609e82150426071c65d80b90ae6008400e856f0022459c229885908d63f0442f83fb07c642c48ac88611eb613b428c886508ee1a7c1f387851dc62efc77a4141842a08440a088570c9a13fa0b2c34101c20074008838b0a9a02dc1e884b302ca215c0a0c141102d05962598165071602e41a081eb018a038410a801d0422004405b8857014635f46af8b41061607b21c5c34103d6038410a8213038e32ec05c801d042200443268063016e0fa4283838b0a762f74459828710c5141e1e884b309ff218c0a18816896707ac05c80c5014244aa1e8c1c7042a084c65d83d087d3071c10a8213197605941e8c3d110b10e2e05c80c5042a0844379876107160cbc5a54341842a084c0e38cbb01c2018c235430d86c621e209ec2150426071c65d813d0a0e12cc18683630a3d0c3610a8213038e32ec09e85070db207ec29b84ff0a7a0fa405c8211106620ec224833f0682177c70c87bf061a35822a6c0e100c514f609e83e9042a084c0e38cbb01720844283853703f61b6427f853d106620bc41d83410bbe11247ee879f0f561ebc3b586390efe3e7229ec2150426071c65d813d0a0e13fc36c81fb01720d8c45c85df209913fe29c84b2846f1b54449413d8966084c107813d107214e447786d7226e085410981c7197622dc11b84ed0a2213fc46d88e90cf21e6a09ec13d09660fa429e8343087d14f610a8213038e32ec28f8832827b12cc0e385cf0a9a12cc29e86d90486026409e453d83f6)) (q (ReplayFast.packedGroup 6 0xc40c78f7a8cb30564015807686a30d440f24655891e1e747e881608c9b193432a8dcd0912371232ac47d08fe3722326cdc71b9d185604881e48c1b3abc1378d068bbb10fc2e84135887e476202ec13500b9168609a85dc86e304d41b8458d826a2b1a2b7c13515a5156609a878e8aa704d48824545826a3daa1e0c1350781150e09a91688a8304d4906453f826a2f3a043c135010d14ee09a86148a6b04d43064513826a47aa27ac1351e7912ae09a921c893704d463a445b826a2f4a229c13518d5064e09a819288a304d486a443d826a44e221dc1350a25046609a8118885f04d486b4403826a1f8a1f2c1350ced0ede09a9000874704d42294313826a1952168c13508790a2609a8f7c84c304d47b0410b826a042a102c1350d99079609a81e483f32f548da41dd894e468a0c3c103030e04aa0eac45513e105562b285b0826b2be40ea8289065e055429a86b90d8a00b413581dd03f22f1423d849f092219ac2a982d10afe464409a860707a631ca0fcc53f1736077414481d504d6055429a847b0946127c54c8b7d18da056414481d504d611ec54c81550a6a15fc8a98261000e07e4029918316922f342a984ab170107560ea8af10512055429a8ba302b22f845d583e51692154c32e8baf17860f4c102917e851307541d1828917560c4c597845b023a0eda144c31303aa0e8c5978af1051219a43308b4908b62f0c1ef8205091e3b221d1c2890746100c01686691692156421744038626055429a840308b62d1c5b84403862604745fd83b782aa2e1c29a43a38626055429a83b7023a0e8c5c38b0687470c4c1d18ae8876f0c4c22d8ae8874710243c88b0e862707540aa85350a7e15045f283b715e22c1c2c0803b08062bb421d8bc5094212445918b17020e0c4c397872d0e221ec41d1812a86270edc0aa853517ca2c1c0ea8af105122bec62683128877055429a848f090a2c8c24d8b16876f0edc0aa853517ca0a240ea86691692156462c8bb5007610be1ef826f1655100e0aa8c450a690f960aa8535175615e41ef8cdf176e126c5368bc304622e921dbc3b717ce30121dbc1550a6a2f942008bfa87571cac25687ba87472db471b4373805a2caa144caff02aa14d429f8543099e12841444261805a098462542318afa409a0eac1dd03aa08c45e28aff051331040aa85350d721b1424884a318722ddc24f866b0c0e30cc2a9917f07a630d2118cbc508f607740ea81550a6a1ae43628231093e124425182890cd6154c60d837316fa2e3c5c0860707a63e4a1b9cbfb0afa019c607423183ba075435c86c50cd6077459181550a6a2f142488b170c0e127c2a98b0b09460a2423d82310755077629f854306e6133a0eac1d504ba09e461f81dd169215e401c855915f20f7c3308c1b091e05841a0c6ed0ee107761d18bfa83ab19a461f8b491652055429a85410a8a1c9c4da900719420a2459c81d503ba11ec24883b70faa1ddc38983410a8a1504393818d0256041c2048c82876f102458741dd9652401c0aa8b890a6907560ea81dd036a2d241448b39188606340aa85350a7e15045c4852f094212443448c6d16c6317a1d5cb071f262c8a1d1c155194214d2189c669169105b60b6831287173c8c02a437382aa128429a4343805a014413080768683102462442f1858a1e8a168cb2318da0f4c63e4289851200e40178aec85132df40158b06846716442d84231846231641e98b1284630f3c1eb8b06843315fc8dd42058c0e18245db8a6d1749030e3d28705018507be2b585d482ab1e440aa81ef18fe40fc2088b5283f3014402985a083df315c2068c7e82ab101c205840318b240fc5aa414180162da209ac6070c12317c5368c20818f18fc31e854c816f1424645406782b225d2032c107090a1182010c50909fa299200ec56f003a175c00e8897004202e43fb825d00c60d7c10881f70da63ca43b4876100ce21e4032830906761632032c01d112e008405c87f7018a085410888750c9a221c29d80b700ca0b448b08639065a04fc0e5881b068601ac67940658042083c10980651bb902de108821510ea1934443853b017203141098e171c320d0c379813f03dd019e03383a311160504415401d8042007409a882a803b1fdc063802101721fdc3f3818500c60854107801d040a08441098011016e214c33980a102aa1a8410c8d631aba359c6bd8289046208cc3048bdf05e1031e2e7889300c60de40fc882a80431fdc41f8021018e179c8e940c7818e113444940c7818e224a177c3cb17a107e636b806306be02e422680a3196907ae8678c3a83cf01b467a40ed8d42018a061c1f901d9008601080c3086a111c45e41418a02018c1af90b881872014010842f1001008605c87f701860082063c0b90187177c031835f1e650086031835f0042050406187f7018e079c45b883900ce0eac0f588e911e619b417790ba83cf079c834806283cf018c1af88330716019c41e82ef20b5031e05c87f7018a030c0a0802100c60d7c06381e710521b643d941e783f2018c1af80b90682079c05090c50e0a1d9c830434180c60d7c27a905a818f018c1af88d310ce22dc03380c711d1079e42c806710c9030e19e814100c60dfc0f385cf0185079e0a08063067a0dea0a0c0c30042018c1af81412102202a0a0c0630172079c0a088f311a60ddc1bc88b710ce) (ReplayFast.packedGroup 6 0x19fc71f4829866a0cc44ad482586da264a410ca1b06da26523a6c74d04d609946ea474d99a6097c673451b8a360e0a38bc3d71c051c261178255076f02741db46af892614f2217c3c307590e7e154882d044e1abc03180f7073e172481f87170e9a17fc21781e30e7e1cf42c78709055d1d3638b80f7207e0e7c36e86031c7e1d342f38829055d1c5e07b903f073e172436e86af00c62fcc38b85ff0e7e163c2298823191219e48ed471781ee40fc357882d0bee038474388650e2d1c266448828873f03dc357885d207e10bc39e839f104a03dc357885d085e1cf41cf81e321a6163c719870903fa20ca217c60120221644217439f8d5e03dc81f8e7d1d063794416905d073e32246278820873f33dc74180e11e1e0e7c70e485d81ee217439e88658dc240f242ec0f7207e1abc41685f701c241748c6871701ee40fc71f885c8e2f3ba46f28cf70e9e15ec0168f0f0e2e3872431c2f90675105e20b8e8090c3102474044e5881e35aa0bfc17f09c9217e6ff8d2304de3c1204bc1d7012e0faa42dc36b13452166278850b1315213e284884e9073290c5228f27147d0d861b08369133101ee0128a1500f5206e29784cd0a611ace6aa8dfd082237fa357c2a90d66316c357881b00251ace07b86a522b21a5c2e487e90dc2206c1af882d0552078c8698a470c06116c2f38edd0d663a2433f883890af142c2818986907320b46448bd1231e20e242ac1f92289214674489d4909f14544c6484d93a6275c4ef89cb17422772425d1c71daa103c6c248499cda39c42038e76908f35ec6f882ad1cb121166b48e73081e39b2421cd731d1a104c74f481b83c6206a420c56701e1206e2ff82a91036151241ecd6d1bce0ab47274073805a01ca277c4ef13751c5e134871680cf00ac033483b870e0f443258451029520e684089ea906f0d9c4f544c1a102280202ec05d098207921a8c387029e0d447bf48359d0e33dc1348e1c90670da48c5474f9bca3a1c67b826f0e9d20c66f28e8704de33da416c82d01ed20be5fb8af707be3052416d19b055203dc2d7828304fe0ce4117809d21a6291c8e9921b08b6436a415d21b23651d363a6873c8e9f37947438cf71cfe15ec016874e9053313c4148de90802379a414c2ab1ca21004727482599f62172411ce831cfa20862008e80855f37ac1558e52827b44b409e82b1055e3772408c2a92342204240fce6b1ad20ac46f1481d8b920fe43f8481b8d2e16e42eb48198c82054240bc99b0a16294240ac1b316c1204e36e81c490232f648978b34901f1a0420784011ae12036228854e901719a4305434d997a0f7465e83d71e2237042438f0c812302441a642a5854a481c2c8920e895f14d42574809900a09ea403c091054920162c884f4900716342ea412782b2049a400c2d904f51d2e3a5917888d71b7423582048ba716342e947ffa04219ac321825a8d0b1a1479b4087810e02fa3d9c0150f6511ae2d083cb0c8a11aa3fecf7f05e90c6e18d86aa8f2f1e5c30146b38fa22b341e443458d660d12191c67304a50c6e191831b05011fee1db84f48c931a9432447f98926468a3fbc49f0a611fd62f482cd01720e243f9c5c90dba1a5c3f8c64b0409015e1c482e105c6015c3f347ef80ae09623f6cd4913d51fae36d84aa85cb0b3405c8389040a0b94325859904b11fa62f482cd01720e24370856704091f9e1db82588fcb327c497448b891619323f1c64d091e3c72324c1d103b22d6a233c9a90c920f4205bca61016e297208cc61f0232119c0a844af8a7612ba3f0c53b02323fe23eec55504051f462d083c88c97192c32383d08f8b170c10247bf95360b823dac5bd07a11ece00d81508f5f112449147ad812230c23d4c6970d3a08123cfc6570cce08123a0c7410f3e347c1e78d1c8f3f0f5c1ee8ee08f3b2b0c2eb47959a1a3ad41e98eb683c7074c0f180fa8f2703ec0f18e328f2316342eb478f969a04aa3c2c5d70cea0f421eac7851a4a0f5469047858f0a3bc41eb8efe8f0b1e141eac3d507c2347a3c5c5670cd51e2605380a512051e161ec8eec8f073ad475c84011d751dfe2c6856f0bad1db60498a148ecb166458f4763845e027422883230b1a0f423a1cef70e863b923afc25902e20fac0f244fb86d6298221ec36b06d226b2217c06301a210bc2d2419383263e54295442f8bd24174869842f122d0fa60688389015e05d4893843d09f619cc1f4855e8eb712e41e6474f87b23ef23a6cac510b91d262de87488e873bdc3a147498e8a174a3a3c1ef01920a3a3a2c38905b2164439f47439dfa101c77947419dda34841e98ee48e7f159c16847398e72414461e4739808202ea384c0630e11130626083c68e470c648d9471780a2161c5774715941214e2384c4ff06b51c161db825a8e07021c05d46f185521762368c10f00491b366f58d7305623a0a21bc44f086d1b162ba84e28d7313242afc11302a110de21b8a7c88c715fc65143ff8abe16cc23184d107fd1ac66b98deb055a394a355c45106051a0e80586828d1f15d427441838cf2060a078c38501e20812341cf3f14a5116e22d913a8d0335b474684051d1519fe81f80f68cfb113c85e46778b1e37d2214c3f30d0210a4216429d853a05f486182e28ce7016c02b81e48237046c30e828e8cdf0f7c1378a9880cb181c032465980a609c41ec86588cdb))))) (q (q (q (ReplayFast.packedGroup 6 0x22be29d8470915b0cc44e848aba3ba072236bc6d7147522a648589e7083227b2050c90b0142260a343c5c50d0d20ce1db8832914f06bc05e48a5999e36dc67c48a38856036c83c48a19bd633fc1358e72913f3f6c739432b8c960caa053c0a7014a2402173c5f305cd227635085d69137242c22589ea85cf0374173462d8b22298a313c00f075d156e0a587808a5f18b42ad8626879b14bc1e648999dae34541378df686630cd41988960912f19cc83c484ba0f2005c48242a5854a212c76047af889a1eba282c54b084913be074850509dd2256321850704a1224e4f7836513c90b468af8a5484a3094416848919dc63b942028d868e2b075c38a41ab835606840f2479d888643ca08bc44314d1044e08981168c9b1a642ec448b8f3a1934246848a85ab1a4c1db843084a3094416a488f86ce277a446c36714a1222e19a89649113256419a89be8b7f16fc1fe48879bca2ac473e47c58db619aa2dfc5bf0f89220e4418f8a910b2e5452e45c38b7e170c3cf488389b236ba440c4d908e521fe4f0843313ad213642689d490f7285c2e848799d1a37ac75191cd1b590f061e08e07080521de10c8e5c90eb0d24731487385a21ea4031465b870e190c2c643c38cb60f0a433c86707cd102e6b98e9908163a7a438c5630ba121be36d878a90db2a544b58a290bf629c2435c58d0ba11fc636d86a68ca30e1c3f845c78b8e0a9c1fa8996852f0a5c3284869a03a3fa456e4035807600d22b1c5630b61219e898810c90530d9c550481b9b5a1234751480f899614ca405c1d30369110691485b083ab24344f9890d0882075201ac0351aa5200e6b98dad031a00e234cc699100500e67468e631d4600e46d6479780723782328c25107a113a632584e8878719442c683c28e2b073c0da40f18dc203c21b9c26f06e5019e24380668b4b1a042d245fb83e617ea2b9c0630ae50d861b08be88cab17fc38a4039807219522eec5b90bb9061e01881868adb1b5c2b646cb891e47b228fc6810a3d1166340845884bf097c5f844298bd610a214ec2bb183d035606a829c86231f0c1884681a07200721dbc22f076d0e6e1cd8ad88c7710045df45fb8bbe28922d1c6d50bf5006601b80188adb168c8eb42f7842a0bda2a8cda71cda378c8e68e7a8a5f3d9478744b59b32368c1568d4c86b3203c13bc6811d3210246b941e39e023b942478dbe816f09dc2e780b722b20804372827703c647dc1a286cb0bce03dc07d8a470f2e02cc05880cf00c607142b6881a83c702dc8ac8277099a16ac329879703c603dc0318289016615d429840b784ee173c13b85cb101602dc32184b50dc2154407085f7068a180c3cb882901ee434c52385e706b202cc7d4832d0c7614ba405ca47101521764b3833513bd213619a8962901702dc25a880a882f39fc20b8e8290830ca462983ea905b10442068d86891712042458f1a901b005412b44b5816e0e1c13b85cb096a179c37087430c0512d605b838704ee172c25a87438dc208542ff880c896b09dc07b80b3016e313c16482150b9e004c1a282f921a62ab425a903f0e8520ae2ff86010b2220ea3f1c2511ed91f5e6fb8ab11d81154605b8339016e09dc2e580f7016202ac164823700c61534325824d0aa113a66298550854b212c27484111afd02de15280b704ee16bc82b80f68e9b259c1998a368a8f0ccc53f42a584ee173c1524117822e0792152c27701ee0a9482e9045122d0a9615287810b561b8413b80f7016602dc2e585ff05920b1c03185671082078c144857523622a0c42691ab155a1d3212fc09d04be2e7a152c797054a03dc13b82c1068a151a3c8c98306da27ba318c6e10cd513a64258ec4854b1b8405b82770b9603dc05980ab0592018c3c580630dc2180c0e285e721ce18c455684e8816f09dc2e780b701ee0cec33486e5040209dc15282c704fd02de33480b68d2305e425940b784ee03dc16082c9068a02dc2a3d0d306b502de07b8277059202dc059899f0cfe02644a68ee915462a144d586d30d2113a629983b30e850e7e431835686030bfc0a48300816f09dc2e7827701ee0b0416380b30f2e0cec2d7827f1056322462785af04fe20ac2a3839f21a60d141ad84b509d21e42011c023016d1e4689f8aad0f22348a3cecf1d0fc63c643264797a11e09da3a7c99b06da2952297caad0e9d12d625a852e8f233c146ff84bd1ddd169e69f8f1307be3cb22b6c7d700f50a9681e8603105a436a13bc5a704ee0a941cf89bf01db16bc36e86030bca17c4076856c8b4f1e742d387970b5e1e443c047978b4e084462d80128b4f169c2d7839f054a253c13b87970f2227041998e728f2f1b843cb82a5073e16bc42e8791138121762d7839f054a270c4a7827703e616ac19984431392456410084cb16e6421c1e289c7138a3af41ee8ab688cf119c102482d845e0274869867284ef219c42e8277105920761c386dd103920964128a1290cf19a42d3c5a710bb0a941cf89be8b4f251413f421f8b4e433410f48538bd23e22419c67304ad20a680380f6854b20b42ff82a50c860e1c41983e5105a16ac414873e90670a943c8c6430dc20e1c3c8482d873e20b45034829873e214a152c25d054a20cc1cf88290cd22172419c25d067620ca42ec25d212a46aa152c6e10422250482e85e9158640f442082a49067097484a8cca905b) (q (ReplayFast.packedGroup 6 0xaec1398d3705be1334330904b03b204dc7f68a4d11d20b3c0f142858712173413f8285059505f616080f680d301a416080f702f90a16109824905b21cfa0bec06905760a14197817d07460efc1b18e88877f27b4485912513990e8e0be8069057609fc1b1d15505820afc4ad83590d3e1a5434d8095132e171c5e083b70a3a0c6436b825b1e9e220a0bec06905760a4c25e817d06c60e8c26482f505a244c445443a3865e0efa0bec069052a0e242de82c1057e084c2b3866102fa0b641d1856f0b3644c441644bd80d20a4c1c482bb057e0aa412e827f04920b641d182d1065e0efc23d88e911b10efe1688a51077e140c69e43bf952e2a54495850919290e8e2de82130e7d0d8e7449111112622a20becab506b1036e13f83392365027e117809d0aca3f1c2a0407b81b6096a038c8eb1e9d01a60be82c900c60b1c154832f00e202cc3d0822f00d2027404f89670592018c117809d00d2027c059832f074606bc0cc8111021e04bc1aa88e105a2233c2818a5080d30b2419786610cce239c0349013099214a48d882f505a61092034c32f00d101c6038832f0e9e01ea04fcc71078621ea03dca5314a2205c1df407182fa0b1c04f807b02fa0d8c25e831900e246e4869914a86c70b2416384bd06321984333833b0492237c8128363039a3fb416744bd859232ec167409f84fe2142038c32f21f62c2404f807086c70aa4197901d1f5a01c44998cbb0632240c43c42cf947a0d8c4cd407b82fa0b2416382a9065e01ec25e82cf0672294c52884490bf50b3e19782cf0a5a105434144bd84fe3a248bb87ec859f3c3c3d7407b82fa138405880ab0b9a0b2403182c705520cbc80e8d3720c6165403d88b305a623c427684bd1a7a0b3a03dc0630a0e20a4123866100f520a6031850706761984127807a89c305f4164832f1d0639f420684e08f5f37947438cf71cfe30ec0298c2682fb03dc0be468f94aa29447ef899a8a5b20a41b3890482fb19840be44559ffa2a342b2868e82fb05f429687af09da0cbc22a4803897211d23d7c32f1f162382296c17d026e14b40d8895a8a5b0b2c0be832f10061ebc4798daf11c101ee33a82d300f614b2478d01d242211648ef82de90070cbc40182cb1f86010c5d88937067223c247ac2731f7123ce0219102905b0b4c905834a900720b4479880287d7354c5588d6c82fb19840be423984720faa0bec17d058a25a20bec17d0ba241bc2dc88f5121a1e7a47ad13505a225d2479c94f09c105f60be869f12b505f64b08969058a25cc197897511e60eec8a5817d125d23ce47988f5133d25d6197882c92e714a42f0407180e2247a416c82d1d0501c64cf8071134125a64b082a912cf23a443c49618946256e4a790551d3d253e7e98d6d081a35ca37ac6f507e11e86744827f0f4124364868bf2929b16944a0c1d903a206d249dc27f067213d249bc2e108b20b7c36186bf05f6043c83f48a9915224cc498cdeb1d4209bc67f492f91fa0d62487cded1d5609bc681490d870a2ab220cca4b123e1064529482d905a138225eceff1a4237f425e8eec920b28ac65b89aa91c7238c10247a1a2ee1e820b8c063046a04c40b8441d883a1c9a481ccbb229605e487848f58892268206bc42b01ae23f2169c6b705a523ce1b3899e8bbf1ad45d4445594a2294c48f84550fb507de5108a5303ee247a1c6c5df071923c652985fb123e115452848ef91d217ea31dc40f080218ea476cb5d1b1523460b0857d20510b9e17388d091d7069c0ce81e491d3294c226891e8f431e8441b48e78d062232472c00d2329238e1db85f490db2a5443688c7889a24aa36bc9a7152a28a436b892a844715fc8d4822289c32e54270463b8c7636320fbc1f7118d23865498a9500e224aa2fdc9631442294c2fd8a3291bf018c1fc86a691b744647a5861b226923667728ab11bf90fae1f5832c91af06346c948d58a763ff2469c5110a1e2642468ce011151233e5d98f06919b351c696847f1a65232e4b589e900d624aa464c1f3118f177c6b048c5804229aa27cc9bd09f226e2461c44906cd230628184f714c91ebe78b83bb1edd1c0e8e788a888cf1af436186c708cd01a65298a4d14a2112403443238f5e2aca129c1a30e05060e12a83b70cf608bc04e825504a60c8c1db8015002e060a45fc9d306c626020b1ca1912562a5c0b18a889177005461848219d82120c76940a18142270a38bc9a51ad518566b58e8301ce33da1eec08d0c290f3e1e7871719a90f3e1e783dd19ad1e26087853e8e6b15dc033443d887a2082343c78914f10df603684471a55087e1be86e1016e007410f8b4b0c8619ac3098012843f0df414085f70d0e0aa44568dfb1b76087c8cd88448d0f0df41408227115a39e467a8e1b1b76378c2c3837286d70dac4df452b8e6a141406d83ca86a70d4c34343f587ea14aa1bec37d070e2d2c5e58643028e17fc439c6e1016e0074078853e86fb16bc1be88ad17e10df62d788ad117616ac05b801d0ca617fc43980f106fa0b2442248bb8b5e22b42ff85ab016e007473588bb0ca621cc07882d0917b12e45ed466f99fe37ac750866f1d1922ee73688bb19e9087e7368e1b1cf2378c18a8587043d22ee1ee8e72811f023c1fe48b9888e110c487409783be025a45bc08f03c922d6225836686d70dac4f148b38c660f42458cb4b1159) (ReplayFast.packedGroup 6 0x293a043c445022d010607b8041016607f44a280b721a634c4914893a8083251444383390e8e0bf419780b722760324020808724520a72043c27f016e021c8d990db083e2f444734087a1a609fc05b824903de0c0c7fd8361222a164a020c0c92276291c869827f00c602dc0708041017e021c066808904023fb417f8875112246cc86d841f0381224612481ef0b491d1e448894505fa02dc3a3827e9123221c17e837b0cf6434c9008089128a09fc870879e910f02dc17e85d88b2702dc07083c903831a0c0e0429d8402199414e42fd816e19fc03442298b2608a215ec2bd05f91bae05b868286a711441a982048b530e6402986ea8ac734e42d441ed8ac607b48e488710ace15ba14ed0d30539220e1398fb687eb449c1fa47ad8f5a04f243dc5a107951d8e34f87628a4f36cc2938cb890f323fc7bf480990120a0a43ac6ab19760d821fdd00913bd07066fe8eff1a420704776409381260fea1fcc06307f21fc2233c4670989209667b8e1d00a239f467b89431d0d1aae355882490db1f6c5344439887229ea3cec79d22ed21ae1348eae862b0c546f3857b1d25216e72b8dee8e071c0c09e46ab86d2216a09cc23f02710f1e1e386aa84a702f401e8252885b10b46f38dab17ae3982216ca99085a37c223ec48908fa3aa2430cb95142121465ca8922909f07bc5f5482d99f2039c6b648299b5e2212411c2691c4d1e5e65582691ab910b654c87971b3101ee03d842c804300844624821886a112c52c46a18b9e1a841ba4139807a04e240dc3b704b5205e25291a2812f190c04b4021804213c453347d7909e1f5c4c840d39f52034a3ebc50b1401116622c8e9e8f6b3a942418eac8f5f173439f426d91321ebc6a0826d19b51ebe138826b1c151e864e9836513c507ae2bd81ea8f2715ec4d947918dfe001c03b47638b9a1a6c3c5445b88b605021e7c3cf1c09090e0bb82428b831b7c89042db8b820b6a368c2150da11d7e10987b48233077c08c41eb84d207aa3a2d1c90e7d0c6e35a831a8e4b08443af43e984221d12054c0a907d113e610a876289df0e64392445788ae13bc27c44ff89fe44d23bdc497100505ce472817321f11c16098812f0049025e04b83288e0716f483a90be855737b41558e54855f0abc74146d79da23b042048d828a33192c3d988fc874b1b7c28c83a48ccf2abc1f342db85b640ca325ca91116e23f231dc63b0892112c48d463b9232113450e4507a1323b620a5c5650c8e052a17dc2fb0a0e0b8a2fdc7d710423b622e3c49f0371119e35a84668b2b396c19f8eb08a930eec548914a8a7f2334697449b8086126a296cf5d12e513861ec8f2086eb0dd420cc54100d10dd61ba906f0ba20c8c2dc853e86eb01a41d684cd09c20b2420c82c51e721a941ba868905520c8c296454396623a7229fcc070f3d14b62968dad1d4635cc74f8deb1ede15fc0c78b651d39138629f84e100d114fe0348b67207e14fc2a0c4cd075914fe2a0841900d21b6c35386c10cf60b4c15483af06463ce4007853f0a590b6619c827f05b2436a2a0cb7300d114b66f58ea30a0621d2293c2691b41140e40d8e9e89c317442de8b67207e0b2a25ec02b229d11fe1d6806888b3340c0738d7688ab3a946d884871d5910ce546817708a90bf617e837e884f33fc6f58e970ef63a8220bc4170f5d10667ae806885bb0b7444884830c763bea1e3c38505fd0efe3a78886874746a410e439f8af6287a1b1c35912b6146447e40698cd238fc03442e78dbe413a06ec8f1236503668f480d901ba0f1a170c45905fa0942034c66900d108e617c8238853b13d413f4285891e3a32128c2fb05bd07de7128ea104d233fa0f1c8f11e1d034e08682ca8187030c2a4406980d20b2407b832f03ee01a415f901d06be1062034c1e301a601a4154832f04a20b1c160827f1d120a1410080b31a6e31c41b189ed0f2210cc3c987ae850b078c12882c704fe0a14744832f077d0a160f18251058e3a2413f82c101a60b7c17081d90d7e0d6c44982e684a30944069806906761b8c32d85d084a3078c13f80d3053a17448d285b9050a44d4168825085bb23b4775428581a646943a782519ad6218473e41f791d207da0f1c22f013a034c03486e30cae21aa0c1ce8f1d2a11fc74840d380d2034c35286a106f213344be8a4c81a7078c03486df0b9a0cbc26584cd0cc2412c09b818304a20b7482585190aaa0a1407b80fb01a6434c16382c1189e3a244118fed239d0a161df86d71d1236bc5c1822a84a301a42e681e30306198436f8251050a155a128c0690cca17340f181832222412c19d83870cae018c28c86950ade1c9c28383a305260e7a0c1d04b0cae198426684cb0676018c36f831904a2060c16ed04f12fa1b5a128c2f5070e13340318251112a1afc16e82d30c3e14642aa8542877f27b41b1844d12150e8e3818e89058e0d620c1cf0f045e027482586df0aaa1a540c188330c9607643cc842711c50d8e4aa89ed11922732142c2d31549078e0f182c90d4a256a0f1c06903c60a1433082c704fe1b7c1b1904f11be09344774363a0960b1c13f822f013a1b7c2aa8695076e0ce449d870521a643ea142c1e3058e09fc0318069055209241fc86610fe2149c812866512cd078e33081e300d203dc19c904b099a132c436813712fa36bc28c8473003624ba0f1c069050a))) (q (q (ReplayFast.packedGroup 6 0x1a9e8c1800700e519c629485211e2d02a60fe80a888773eb481d41c18d8e0702129c18104a5105e0c0843a87ab0b2440a417d816e05f20f0c3d5082d04660f081188a97084441542d985b20a0a295c54b0a551956425878086371b0c18d423980c608e206dc0db050502a610880a88427084c3a442fb8d020bea04fd1b3013d18ce2c788aa852f084c14b46258cf614a41bb879a8bc302dc0be82ca8b3b179c2cac0b71271029e05389930146241a06cc4bf01b114fe7428d6b082639f2098c13113c509367a183d1049a0c0a0bec17d21e9146e068851e895f00b401b8cc288df3a2413f89c2858717640f7823f0e4202f20bfc0bd1ad501ee5de8c5b0bae1d7c2dd80dd203a01ea01cc0390b5e2d9c13f8283075e002c36e80b7003a180c0e28ac50c66436c18c86ae80730b0c28e803902fe179c8df8358886716bc30142c38072256a0bfc5af153d00e62e78039086602dc05e8529233640fc2374039816e173c05e85290b921b742d7801d02fe17942f388b3058606b40cf81a92096061481f89391c7e206401c417f816e173c05e801d0dba14a40bf85af1025126e30a891e880f2fdc1f2c40f180d0ef60c0804a858702dc00e88b3077905fe81f8021095d03e67bf84f91f0902ee2ff91d3115902160ef83290fdd008605e84a30042412c86085d8804300f405d84a3003a05040c0825303be068c0d6819909520084169808500ba03e491484a909460fe207cc4a309520b4c2ef81df0dba0f9435383bd01f215c4318831d0b3903e62648558804300f405d808b0946007424b814102fe060412981df1a1606b42ec80f912720b0c2f088db004220e42ca8efc858717645de81ad0952128c00e86e10cb60ef20dcc6bd0d860dc20c0d03501323d742da8bf70372126c0c08b9f0076305c5f78c1109122c3439684070f62300410c82f30d1a2fca0c0c18116fe02647ae85b50372304435d86c10d4e0e1460b8bef17b22fcc3469196830302647ae85b50586060224dc25d1f860baa219c09d045e0bb4219919b04fd10ce17681b922c90bb604e822f1eba0a7e334821e837306e416390d0837306e41c388ad164206e6330809d045e09ea0c0c29f03b606b428d41698ce20bb40b4415f867224240af904b13be0cbc45a415f867224244a881810372057a0c0c33913c60cbc4ef8509030106e603689d4830324244ef844b0fb5057e19c89e30da6254441f832f0cc2133426589d913b6057c0a189811ea207fc1af87a11fd605d40c091ff076606e4219853e839b0e140e681d902ea126a26bc4d7100e06d2278c4f109fa28022f0c17511b60d522e9c0d9226116b633186530ba5165e02082828b171e1c4c043dd8f660f7217ec6bd0d6a0edc17e4589a1161f4a296c60718d1131634f90a9177a16dc1d5837082c724ac544843502c5109e495844b1525035e06b8726877b0eac35385d6875716e43c243a3816e00742b3828886f321542c880ee86db09d4119412784d6049a180c57f005a09ac11042d5805609bc275428d8af609bc61d83d907550a2e32187c482ab0bd47bf80dc82630db44c0412f9ede0a3418040ad8b9e14b403080690b9a0de4031904b22020c8c09780b5015a0b1c141815509d222b4739412f8a5a01841bc8131051604bc7e185e08517173c03485cd00c605541404243913e247a0aac6db05aa21ba098d04b0b9e4404191852d00c201a42e6837900c60aa436d856710de2b2c34984310962301c2d08426825f412c2e7852d00c201a42e6852915161a6c0ae406180c20de403185cd025e18bc2cb412fa2020de4030812f0b5a0fe2097c061025e089482585cf06f214a42d683ad0646097403182a90d1204c42c4412f86f201842d683f900c617342b386890b9e09748258323075e05542cb8605180e15bc36d9013055204bc03182750576090c16f89371281090e32a84151d1a3894751857d0c4a1f243748359083a33ec1de8e9682e30c2c518415586f2412c2e78323075e0b1c2e6806104ba018c15486890b2e04c6302812f9bd63a8c66483a280c3173c1bc80630552412c344852d00c202cc2e682c70b160c8c36d85671d1a37ac603828b03da08143968e9f0cba19e43d88ea3118214ba030c37902aa14a44b98f451e8e04c4097824302e20054030863507f1090e0aa897306f214a47e1852d0b9e412c36d86350f360b4c360867b087e1d1c3c48323116233a444741559016173c1bc806320961b6c2e68567048616c40aa8323180e114c33c84c484873ec41bc80630b9a159c2e7824310160554262c37900c6412c2c48539200a163c2b784cf1e8e1312405c379101606f42e781ec9017076c405452d875a40fc29647b591f233d223ed211043d10b67c5842c8123245c04881b682df297c0b78a408307060c23e87b4869f0d3c16d820489e70a1c27948198a522e4c0dc83771edd1f9625588188eff17642ff86010efd1e3e30481050f1d1a165ca8aa0887328e47d1874c886f15fc1d14333816e25c41998439086e29ba21cc0b712e20ccc540843914e90af615e8382821b0dfc29888dd021a1a123a3c5cf00d11b3e7338cf304de37822c9cd45001232ba1b0c929124e1f9449a42fd863e095214ecd53195609bc6bc41e98c12088a0e0c6730ec9045e5e8888c808319a402040c9a07e01a205fc6cf03d10226528899b1572) (ReplayFast.packedGroup 6 0x171e068817d05bd170e0688a8710020b7a2a3c54712ed02fe4ce8a61017e29022dfc43508a116d60be901c890318ac2bb857f1c2635646cf866d1c21088667a8de31cf600b42bf84eb044239d439681bf0f6221da22ac4550902123475445ad9242297c4b68a5686e333fc7518dad1bd63a742bf80668097012c1b841b9809606e21eec04b07b9165e02585968b43012c2d6434f80960d3a262c04b09891656025877e8747012c1d14041809601022c6c04b0e7d1626025887a83db012c0f6435380960d4a2c2c04b101115be02587f28ac7012c3d745598096192a28cc04b0a31154e02588d480e3012c0384545809623aa29dc04b10e514d602587888a5b012c4574527809620ca28dc04b112d144e02585be8227012c08941ab809606aa286c04b0b8513d6025864c89d3012c3a144dd80961ea21e1c04b07851266025874480bb012c02e431b80960c6a235c04b1009116e025846a88af012c3e8445380961fea228c04b0fcd10d602586728827012c22d440d80961c92204c04b0b41101e025858c8803012c2b743e5809615621edc04b0aa50ef6025853a8737012c29a43898096144a1c3c04b09e90e160258bc886ab012c229433f80961142189c04b06250a26025828884c3012c130410b8096042a102c04b0409079602581e48623012c3f042f7951210d449540e988ae2b040748abd0a1a2aea0b7ca2302de2482176c04b0d310bae13a822685c3012c2a2429b8b2a1a0a124c04b0d02031c2d786e10bd219ac29a854d04920a02149c04b0f3d09a6317851a804b0344340802484cb132443c41f78096114c1db828081ab012c67f80d5016e24ac21383ad086a33e4544840f080210348fc8cab19fa340c2dd91b109ba0e8a06accff152a035407b88c681ab03541d985d905520b1c45240d599fe0ecc67c840d0802340c67e83d50d3e46c41d28a93084e112405b8a9480df2ab406a86aa807f3a24037803f233635e201fc03f04ba3a247ea8e1f081e07da037c25d1d1201bc7e1852680df00fc744826900de466c6ae406f84ca0a4c01f825d1d123f5470f829b0faa1ddc38982690812104c7118e29136a16ec1158835001a292463b806e84cb00fc13286611bf50a6e01f82651bf60a6c293848f0cc20a4a14dce8904ba3f0a132c27104ca38aa037c8231d4d00fe6828e8900de00fc3cb825d1faa0a6667c840f19fd01be12e806e8527341c4358e2c84cf09cc11542638e8e43420c0c2f70496060212fc5e72262228a128cdf5179507ae50383691335009614982e305be091c35f80250d220d6a0edc29305c1074e2f3863315c1060614d829909d105e60f88719223d05c629c85f081ab0a4c1aa81d90b110096031829301aa0d6c1658179044a00941238250813b3a842c28e968137026c373407f82b2063c001404b809601fc8d1807f0622027402586c1070a1aec5f9817119d62ab20b8c04b03a6076c25385c6813b01fc40b804a80ff05c45f8807f0cc2305a03fcb9f03022dbc01b804b013a15fc03f8c1504c61f0439687b103d6302c8d38bef0c1218a42468499182107ae04e8b9f00fe3054131818116de00dc3e0872f0e221ca43c6804b0c0e121c27585691ef61a242688501030a1fdc608407f973e06045b7857f05d6118c39687b100fe2fbc8d381ea80ff2e7c0c08b6f05d6118c39687b10afe041403f81eb8a5a302a03fc09d15ee01445cf818116de0bac2318729009615fc01b83850712124c1d98f5b166a2044005839b22fa30045fe8c9b073201fc5ec41819eba012a0b8c04b16ce05c460b804b065e3d745b7809d173e097c2bf84630e521cb407e87b10a5a302c8d38b2517dd05c60b8865d182905c61c2838702e22fbc8ce818082e3012c0b883b10303167c1978c6e82e302741858b6f013a099c2cf832f045e0e1c140895315ed012e0b88bf1070e45d45fb804b07b6301a0b8c171013a012c2c3859f105e2bdc0c082ed173e07ac40880a507790bb60e981db045a2cd405280a321a20c440da899283032bdc025809d04d2158c5fb41718552027402585870b3e0e143a3882f15ee0b445f981eb06222e7a025cc15009602741c2838705da02640c085b517b22fbc334833f02e22fc2176cbf707ca2cd2025c04b17e5060604c8181135d012e1768407166a3f5c02542ed982a060459a82ed17ee104c2048c1118021a948d2456380a200bc2bc858707be158a2adc5910ab51c8610884650bd2052c429437188ca0dc2369c4b90f711b1e7ea8747044d1b1634689a28d6b014403f465f8972197a15cc03f0572450a32fc4911102006c57345618ac206440c78d888ac3235c78245518c123f122a4c191031a3652257c90b086a279a218c83510490b3e71f91d119f5090e2578d9b0056336a111cfa509261b1201dc5510076197c1ba403b8aa200ec81f8242807700ec160884480770b3c16585cd0d12018c1548e6d1bc600ec2a4827b0b220f442188605044639ea2a4cbf10b9a16c40f686db109247bc22942cf80c20aec1638b6700d239ac3568549059d1546030817d0aa20b1c5b380f500d2452c1678e6a8aa301840be82cb207e01a42e680630ac209ec2c884310db6237c15490250aa115868e4817d01c2173403182a9059640fc0348e6d1bc633d45f885810e7e15842c88e1a8d5f00dc23191830f221cba135c26b2305)) (q (ReplayFast.packedGroup 6 0x41843b08759019e03542a8848d07f5015e0028017061202c40358377015a061401f805719c2211c25a86a51e72243c246855110aa0c643674057802e00fc02b831f10a9015e26e806a800b005c058806b06ee02b400f904b03523edc0cf8057000a03ac21a86c30d7e3b741e0885481d70014825801f015a01ac1bb80b1002e06a402b819f1f6e007434b89170ade137429381c1203a24cc13640058162005c0568fb7209601ac1bb81b301320c241af8689030a277c4e981fb0db241843b08759019e0354002847b07663e2a002c0eb1b6a36646d982190f921f3c07e8731000a1f02075c10501d63abc3c98df081d7154401b82b481ab39a46d28de11cca15fc246846313661cb40b486ee819f0ddc4e9835f05d23dbc7cc8c7b13b9015e01f809906be00744ef890913a6033c0fd87bf0ade272c56b90af13c1005e035835f003e412c02b86bf002e02640d4819f0b7e00fc067c5db13be242483087690ece1c1c3de90f70b46275c2f389e0802f02b4113806b0d4a015c35f80b106ee1a240c280cf01aa11446708f39002e211c42d84b505fe15dc246878f15e90356344803f067622b41108e7b091a369a067c1851b6237b47568d7716620ab47528e551ede338419d88b11ced015e058806b06ee02b400f904b0c061a5c26e8057007e1efc4ef890913c2274c27989ca80af1c242cc82591176015a058c06b06be02b400f904b122a284483087690f4e412c508844b217901ae05880ad003e412c44480cf013224544df8a1112b23e74035876919ea1c1c0fc863b01d5033e05680b11112412c0de80cd89da2182058c0ad01620cbc45686db0c860a2c32d80cd037a1a5414485d4819b22b436d865b015a06542ea40b1819a13b405885df015a1b6c0ca84070ba9033605880ad044e03342948e850556189448b40cd815a007c11f904b076603340678f8b1109033e2908477032a07ba066c3b3105102c60568227037a250409e85290d2a1a6c2de8bc106b23d6c005800d21ea1cec2f482e4815f37ac6d685431d45020e46580d4803f03dc0be9107015e02dc14680b323e20f8c06680ff019e007c1d78ff1016202dc0708e5319f63a5c7468cff041600bc74c80830b52097422040b1816602dc7d2401fa20e033c8f880b3016e007c91483c8803f0a34825903f01662f447508e971d1a33fc00f803f016209bc73988831bd5007e017857900a603845d3801f038d0a360fe908720961baa143c287012504362138443088e24f2049c5bb0bae179c87380150b760fdc04984d9001a0aa416283af0bfe179c71f8c250bca17a405b85f7051a24e4623851705be09fc141825b0632043216fc257007e12ba146cdeb1d423a5c1468cfe857b17a40a58f89043d024e2f385bb01261afc1fb84e721ce00347d48e3512b50a1e2dd80b7003a1a9414385e708ca0fdc87380931f52425c0068f5b12b50a1e2dd80b7003a091e2b384dc832b02dc00e8195048e18bc349804a84d312543dc4247848e0654370864f080e175a123c1f9032a1b8405b801d207e197409681c50c26415c390821e83f319840cad03f032904e60108138832b091c0fc86e1016e0d1409685f10bd2466c0ca833904fe050440d4195848e1b840fc812d1c7e17a40ca85f123360d140658269050e0ae618c8708850f02dc627803f08de056c25783d5055d09a6123812d03f238fc2f4819523360d140658c4f04d200fc23789cd05720a1c4f2835707aa056a15cc03f016e12bc7294269848e07e409685e9016e050476e42478bfe0b8405b801d0b560eac0fcc6e1016e007481f85cb0ace07e4335841b0b5613a410f80852212156a0fcc0b70592173c16082c7207e0aa4370832f0cd205ac065903d0bca38fc0fc83c52422036c265803f0b3a20da0fccc4f0cd200740f082d109fe1d3a0f9c4950da507365f686131e9208547e190d1008618dc0e683390302452a0a4c2b11839051625183bd0aa6127425d84db040903ce2be81611f261dc42ae86ec81a306f47a3900508cd02fe30588ac81630cc412e81fd065e190c0588fe720f602cc0ef80cf17960ca483c825703f215941158fc3001e0512058c32f04ba07f40588fb706f210ec07740b184ba0cc40fe832f01e603d46788bcb01a2146c11381f8815709740be80b7055240fc16480ab016201a4031827b0bba052406e80bf0cba0b840b8906f0c0a1a2401d8df3086e346a0a4c0b700c601a411b853905c102fe05b85dd207e01a4164806302fa0aa406e865d05c205c483786050d1245d451c83cf086e11146a140b994820d9453040a98d92400c2394025804a276405b80a9017225e455f8a95066a110c1b340b9815202fc44580b8817f07ec0f98976817302a405c88c3152502e61c987690f4e02a433e8a5c815302dc332895f145e28a40f98335072642243b38a2d0f7a15b2012c0f7144600940548d310cca02fc12280410b6a02dc90880b91ce633d473783d7235d02e619980b8817f010406882df0572170a05cd0810a8d02a62e391e3017202a427d8a0a815303440548cf0817326741b48a0a804b288c0688fe7144618a405c826901ee034428f856b048e12cc01283e9203a052433284ce804b026405b82bd004a297c05f896484d3165c511862904e6192c134862a8c9717c4319c17d20c518ae068851f0ad602dc2e846299446) (ReplayFast.packedGroup 6 0xd602381ca8043011c379401b9ce636b404e8cff1d2e46143be87cc800b02b401a801b208200d429484ed00ae007c82580051446282c4908a5d018a029422586d90185001600d90d1006a006c0d781b10a42015c00f904b00d602bc058856b000a023c150813c800b006c01a819d034e015c010800505f21612058c52917d643ac472873a815f007c82591270e06023e5088a0f122a2814506844b09a901ae01a801b033a069c02b8021000a01ac0478f7f0b09023e5f58f4b0cf643ac1a882db0fd501ae0358035003614a429080570ad619d4322861f011e43ac47282a2811f06bc88c814f0a8a023c1ac406b806a006c0ce81a70a52148402b8021000a044433884731efe43442c2401b806a14a429084ed00ae007c825806b03de02bc0588477001e006c11f8f5b125d02c61d68dae815f297c5118a0b124229740528b5680d70084057403580420014058803500bb16bc1414035803e412c01a8fa5207e017201ac06b003e015c0608f8b006a3dbc63d8b931416296c8f1816e806b01ac00f80b11992001412e904b0d1206142168947006902c63d1805701620084002904b019a1a7434b919b1eb2002c0fb82a504b61d3410f8a3922ea113c42140cd80d608b40de40b180d6015c05880c1a1d60ddc39e81bc816301ac02b8021003e00748cd8f59037a11b4005800f0d3a182c182856b06560bac3ff408d8da22102035c05700420014058869d0336069434b87c300d609f4145845280d702c434b869d011a01ac00f801d06aa414426e858d0c8218f42dd852a81630b4c0468021000a007c05880910b1e0fe2058c42b084a3d1401e8f3a81234344141408d803e015c035904b011a43ac39e83e71266102a046c057217e007c035800504ba412c34481ef12663a8c046847b21a22fac6f58e630afe08643e78731043a0abc0d686b0811b412c035801f00ae24cc74f90bf1ca63a8c6118e8d091243448f18deb0b5a0ab4505406b800a1b74219800505a600e461181ad12b5015e0358021000a02b402b86c30d6e17a42f682d3011a02c41a387cb048a024442783268163015c01085f30bd2007c82585db02f617c42cf8933087239ca02bc02100ae02be0768004811b19ec6144057811a0ddc05684dd0f7e190431f863d05ea21a49058057004200142d286490505015e1bb87bf00d6007c8258689030a084c17181d903a202bc0db873900ad02be0d68f5d06950236056922907f201ae002806b0dba17a4219406b80d63d9405686a50a52148400f904b0d120614499808d233648a40f790d11299023674c871d0d9a342411f80af03de11da035c521178240741d0405d8646102a02bc2c3064600d67318ea31b5a1b2c74640338b0e0d02010c6db0cae101c05685d50066195c010801f209606540de84dd050e179c49c840a8067195c056801f209605ec19784ed080221842ed8851014a00cc0ca85e7104235ca019c3231ac20c8c4364021800a007c82580211eba00cc1bb81a503361a7434b82630e8e0cbc19c803504fe114c90d8323222a017408b40358b5e414418940339eba098c3a38021000a00cc36d8339006a101c13f85af0ba900ce0028f5d003e1d1c0108339006600d62ef86410a52069c0ce91c307c900ce36d9013003a412c20385d5027200e490d91c3099e46cc12d90db0aca100406840219eba077c3a3801f04a6074401085590a42256a010c01f03be1d1c1298358800b007c05680050042077c12980051eba02b401a801f11f20a646554021800a02b400f802100ae00d400280ad003e412c19d8643011a01ac26e8032811b0cbc066403381821a243f886750cf62fac47c8d07199e33cc655803303d101ae05882d280af00d40568889003e02b43da8035815a0014060803500ae01ac1bb81ad034a066c34e869709ba14d404681e50986033c6188a9b064a0f72067cb8d05c6149c458408d80d60ddc02b80050d3a14d40d68035015a03040ef808d017e2e32046c08d186101ae02b8035015a0014060801f019e01ac0ef825303be030409e8f450b7a0234819869b18620b5c893810f17960f1a067c19902ea1eb2035c005015a007c0358021807a068c01083da80d702b401a800500ae030440f806b039e069c2ef88ad17961f1421f87ea80d706ec08581e521f21a5434d840123861f9202bc5b70d7e1adc3618035003e00743e28355093100d6056800500ae1b0c35b86bf00d60ddc0d681a50362066c05881df019e0b6c0ef86c301820cec196810f17d63dbc3028669108e1a245a7883d030600d471f88d0819f100c29340b1800a066c0d281e506760c740d886690676007c01f815e80d7015c35b80ad000a030400f82d32026229c820813d132e0d6202bc0ad000a030400f801d0676190c36d87eb09ba100433d853500ae20740ca8f450fc61c0a02bc0050676190c26e80ad0182007c825805703460c8c36640578676190c20086db080e137405680050182007c09c913d02790016002806b0d3a1a5c1aa85b1000a01ac34b85c907450016035869d0009005e16b840c800b02b41138005002e01ac1bb80ad003e00748258689030a015c05880cf08da42fc3fa80d50d8633842f9832d03aa3dbc05740d58b7a1a5c32840cf8d4a01aa058c057000a005c03580b10d4a12d442383091e7201ac1bb835f20961a240c289df13a6)))) (q (q (q (ReplayFast.packedGroup 6 0x4146f180370cba39ec03992130475028e32e82eb026a3d9c04a8da70b2208442d885a104ba0b8434481711bc639ec302857f2352118a04ac1df039e016c051907901b2410c20b8f671eba038c04a86ac81c7016c05190791ece03640ef81cf2086105c2f48f5d011f1644108808f0d59036611980a384ea09747b385911bc619746fa8f5d1cf639b48b88a990912120c73b8e751fea211204dcf770bf5015e02b8d72811f198c329808e80e723ec90a403582b2081c029839904ba328c58c80730e521cbc1e98711006a028c23d809b1eea04141d68e60813700c408f809a814705640518002806b056412e8ca30e5a1d5c19b83090e5e1c4403980e301ca09ec11782e901b209ac0c38003020200d40c687510ed20c5c354839081b311ec1d681bf1b5d02c61d680818102133414d40818162127c24980070bce10ac0ec80d9085211a404080b7003a153a06cc0b1000e031e57085e701ad02c605884cd064502c681f8493093e001c266829b21de107c35f85eb01ea139c0e183fc81030d1427184e703b23e5c3b6406b9d3a3a8c6f5806b1b5901d66d68e731d4233fc75187351d3900a614588ac804334fc2708f2c803313c405889fc80132b24500850f13ed001e81f8b73018e3d7458a8b67061a0eb41d7800b000e0064004859300ea008401486e508b202dc23d8db11d5637b40838cc110a100861d7800b075a006400480750042031c7c880c7184a180a03ac69d0d2e162422b84bf098e13742f380f706463a7a010cc710ba20f2c25f840680130024010402998e213241e5402196ce37ac2088d5280130c347ae80211b6a006400383af001a002c5b38f39075a031c0148009154e289c15f80d915aa1a741a740098c1a041c1ce88471af600247578c370e52396435a8e2c805311ec17a9211096212fc01482830102407406e8723061201d473440818b7a289c15f80390ba9008600c8007075e002c1d6847b018e2d9c010806b04ba215401f8765005324440f184dd144d00867ae8d4d1eba10446d64019800e0ebc0068b671eba3ce41d6847b018e2c5418680210052020400c857f08be1a3463287cf09d61cc41878ca504de353a00ccdb50a92041c095870f0e5a039c07680190292134447e84d281db32cc1378d9681cf456c3e082b11b2d02061868b671eba031c0038b15004200a41d6847b1b52041c0408d8b1e12349c0c7857b04de26ca040c47b018e2d9c0358e0109920bd2014c08100521aca040cd5b08223832014cf390052367c6a58577082203f2014cc650aee35642088e0a80430e741d7800d16ce3ce41d6847b0b2600846ab8dff1b3a38547098a49020e181c2bb870b0f1a137c23084d1096223f417a8e091bb202041f680ec804300846d4885f1e0e118c2bf8b1c804300846da8f351b2a041c1cf40219e7215fc6d881070042287c3878d930e5a2c42010c6071ef6158416a836f22e5001e58a81171b223d746e5830d1e622d9c70783ad08f60ebc2c980c71e5e2c443978711030e1cb43d886ff04de15dc0078f2b01ce0f843538b91005246f40ab81531db6001c0268e41136600843b0871f1c1e120410c8605051e3aca08bcb151aea2c542088e9c818f031c1d640fd8486366c6328dfc81db082488740eb9172226a063c3af001613248bd40bf800a176205dc73301fa2de489140758e9601d205ac567040902be2ec80b70d0e05fa052c44f1fb9024e304917e812303ac076894a80930cbc02480a5016e0074057856b0aca0cbc00b86e10f1610bc0658613073602440ca8005242202d4305871501260d6205acbd122e902be00b80b7003a004a048c32f000a005c0248091016e007406382490c6212a41418637044a239449f91c3046e096c1404049865e005c05785cb009222b2057c6e1000a22b432d85d68093190c31880b7003a0d1400987e90c26052a00bc5af065e02fc10f8591016e007400b8653024e0cbc2d780bf043e01240908720809316bc19780b70ca61b8405f821f0b22007407880af017e04842d7832f016e005c329801d01e21b842558139022e02fc10f8591000a021417185c5144e135a00bc1390dc2045c2d7832f017e087c2c880b7003a001405d86430bfe12ac2ba812f049e04ec14a801706a6012405a860b056e1c5209dc6e10c8616442d782e309f20212097c6430b5e04bc2ad4139865e02fc10f81cf0176182c2ff812f8dc2164427c412784aa214c316920f05c203c488e41218b5e0cbc10f812105ea33ec42641218dc216bc090833f05f2179c488812e82431b842c885af016e0074232854f095615d42e281e304c9045e090832f0b5e02fc10f8591115a470c472884d0c86095c04685e9001e14ec7bf811682430cbc2d780bf043e2134264811785ea33ea05fcf5d017e16bc197903f16e611b45e588ac817f16bc05f8bb9240902fe7ae832f207e16ac37085af23922dcc27c846d017d042e2b882e081db04844b140eb8242266a06ac57704de1aba067cea104e233fa066c0430c6e001409d40c39ce633fc6d68e8d024e3a72060c0b70b620b1c05540b18a1227ea057c655107502962d78280811f08142ba8512809302d4024406b806e118c39787110e521e3427584df0a023dea02bc18f1b59012e1db8256803f02dc00e8464800b001434980ad003e00740dc862f00960bb2023c04721d9) (ReplayFast.packedGroup 6 0x37ac2c091d10cd239cc13d8301072a1cb474e87b109062c02019ccfb00663a342c78df50cba06fc75186631d3a01842be84831b5a010c868810f22320f1c19e81db0452015474c82a90f921cdc7ec8e5305820d6202ac04321a2043c88c8f4b0ef60f1c0ed86050ad608a42fa84230c46056c46e85450d122eb2028cea1009e0144750860f1ce600bc2be8161174e1dbc39980550616398c7c986051e950156028823d14ee29c4266892d14e900de7128e8d19fe00bc184803302c21dbc399805522463a5c2c18250806733ec33b8bca800333fc1078e8d0b3e1f543b78737000236b402180371cc6043c0198e73019e083471280651d4643447e186131e922fb4154818106360bec125808d067a0934729807d0b660a42032c3df005e03ca019c0431d1a1f541ef85790b3e099c712803f006500de0008dad1d1a33fc032804307be00bc52680751d461824468803709463a7a03ac6611ce501960008dad1d1a33fc1ef859f005e033c52680f309523a8a000ccff1d1a04740008e6300ea04145ba8e7280033a3467f87d50eee1c0438983df0b3e00bc0328e73019e0564000807680cb3a3433087d50ede1e3437483df0b3e00bc75180651d2e027402991850f6e022474e84df0c0e21f408384150f1a0ee4277807d07de0ffc74c40898b3e06fc08d83091c4a00fc1c5407580f236b47318e8d0b3e38fc04940658faa1ddc380876f0f1a1ccc197802f0b3e0e5c17488f50112389401f8e9d041201d40288241020e137c03289430dce01dc06281f102d902260df88f506120fc471240798cc23a8a023c0470616389203ac6f50fa900c63308ea31ae600c408e8e9f0a0601d474181bd133a1a3436286c704f23a842bb8b651d3a124c7c7407585e2256a039c48523463a32033c65d00c333fc74e8ea31d1a15f433480671ce501367508e730dfe37ac08e8cff0506030c71f866f02b219641a191e51d2e389425c865f079900d6731832f020a097467f8159009a0a0c6f580351d1a16048c1848f009f1974751403b99f646dc74b403580763894197804d050637ac67f811d0cba3a8c1b8903f0afe0e546b980351d2d013612e803b1c4a09d40268ea119fe05640158e63065e041408e91a308f604a438686fb0cb23a5c252839500e901367508cff02b200ac7318105023a38fc746857916ea08c4242847b23ca3a8c74e8611008e0c2402687df1d2d01363ad84b923662c0c7b240479cc604147468b7508f604748f2815904623a8c2428e9d0c221a8c741802b008e048c3868755066d011e0ac802b031606240c680470dfa1d5c19b404780ee01e4026804f008d00ee731810504ba0c2c67f815901761d4c19b40378d1a3a0c1628f58805300ec34d86950d3e016c01486950d3600ec34f806100e602dc914805b16e63d64005803722ea485c17740738d2a1a6c02d828280c31a5434d805b0d4a018c3b1405b816e0d54170809720a100ee35280610076018c2e6807309da016c29185670802176c34286f714a1016e01d80ad00c204dc6d38091149900ee002808900761a6c34f805b02b9022603085230a3a07ac04440738b9e02dc0308005012900ee34a80610d4a0b842ff803b20a10186352806300c21d8c02d807280c3028c2ff9051014617fc2ed809b0d361a541aa859f00c2025c09b88f71b4e17e438d40a38d2a0b8204dcb730a521474291869b0d2a0d5435280630d3e132417081710bfe07bc2ff809706463ddc20e917b21f61b5a04bc0c101ed01ce34f87c50eba127c6dd405b8a460eb402d8dbb0d4a018c34a80730bfe042a039d05105c1016e825807300b6025605e86871ad101ce29183ad0d4a412c34f83a509961b6c2f8828b0aaa14b428c8073123a086c35640739432269c1b4878280b71a7c34a86a500c602dc0f7817105c100de2ec864309ea0a2a013c2bb065e02b402182c7041e01248d28096804b026c32e80730552025402d8f6703be073c2c88025016e16bc370907904b217a40a78147208637d41888537052e009c30283ad123a020c68d9173057637ca012c09b00b604fc051896514be293401b9079059a00940bc8920806f00dc04d80a3149a25947b381cf03ae11ac166802503ce2482051c09b0cba3d9c04a8da700b6028c26580d902a2003c08a8f5b198903661198037861200dc1b6865d1ece02546d3825d01b1028e04d80a3029e133a051c65d1ece02546d381df039e028c6628b3d0646141a051c05b022a44a201bc36d0136197403982a91ece02546d3805b03be073c0eb832102260c0c2af81bf05fe11ac302861b099626c48a0853308aa369c29984e7014603a401b8df88147139c0748df922e63b7a04dcf6700b60254039865d0136164412c832108f60aa46d380a30b22016c04d825906423d9c04a80730422073c0ef814f20f2075c7ea90070b6245ec39090430216133415b81b500de1e5434740d999ea39746f184bd1cf5026e13a847b0cba01cc15480951ece164406c80e304ea16bc12e865d00e60aa402d8f6703be073c2c882450a3e18f435c81190c3237d426680fb0646026a071c07304ea11ec32e82a91ece02542c880d9048a016c264862702a103666d381cf03ae0e1c19080a399ea39746f18e7b00560d22039c0a300e616bc11340738b22016c05185af04b20c8418480b7012a3d9c67a8da71cba)) (q (ReplayFast.packedGroup 6 0x6e006801511ca15ca007c32315c224e2001c5e90bce400a000c001001e3d7400185af004e00b42488ff506b246942dd8c77000a1f62007c01b001e01aa00dc00f004e00040168033092232442b28df522fa0164038400f804e00c4000c027001e1fe40078027005a12446d68003000239cc01a847509723a5c2588cff02b200ac12e803b19f61be400d86e904ea3e34712400f99fe009c01684911b5a000c0008e73006a11d425c8e9700a605646f5802f1d1a33ec2fe4001805e19a46d68001006e3a8c007806a806f3a34247866e8003000c13c86611d423a8c02b8e8d091e0002016c027005a1fe4030802d800600b475180370cba0a0a01bc079005b00b4017cb15004d00b60168dad1bd63a7c246800304ba3a343378a990b5e015467d402d9d3e00bc0138497022200cc8d18e8d005a122402640338006009c13f839500d500be02780331eba3a3474f84890cd200ba019c0030b5e3d747468027092e3a7c12e860f06da19747398e251d46122402380370066398c1858a34809b3a8c30880cc808f38943078f5d1d1a000c2d7859f04ba33fc24480508007009c58a8e8d0006009c023865d1d46123c6d684891d3e198c8e48144808f000c0328dad00ce011c0078ea3091e001c746400f99fe3a846f58dad004e2c4439781f3001e0ebc330804c808f000c23d802700ce12e423a8e6300ca36b47508cff00e61fe43308e3f1ce60e54067804680cf01947508cff00d601cc330806704e239ca039cdad00063a8c02b828480cf01940358cff1d423a5c1ec80270cc2006c258916d04d10196033893100ca011471f89d480d733fc7508deb16221cac256857b12620e0474b4067804e00c602190e28007000c6d68031005a0114032d0e3004d00b60168ea08063000c6d68f5d0cd23f0c017c027005e019467d402f9d1a37ac4508a98800733fc00181591ce619a467f8ea1006237ac0178e97013a0f641b940319faa0002017c02f1cc63a8467f800302b239cc6f580730af61ec4330916b1d4500be01384b91d4211d4249802d800219ba001ccff0056009c035870f000637ac0168ea302520414731802f1d4219bc033849310063a5a017c02719fe00ac035870f000604a40828e630c3a085407f8075006237ac0138493005d01d62c784b923a20f4423c81c907e6074a017ce8d19f600bc54c406787b20352018c9d9005f06fc7d58319114100b601384950006198445089d8800700bc013805700023a84033805719f625ac08e8ea300d61c3c3d88cff0056009c2488e9f005a040c0188e73099a000c03f852f12de06440cb4031a00e00c2035c06b00e71cb467f8deb00e63a8c588865d1d4101ce6f5872d011901ae3b98cff0056009c0178ea30ff2009c746800102c23a8467d8067872a19a410f91d080af1fe4013402f8cc202240138495234500b66d68125200e015a013c027005a3a8c252802f094201868cd895a805f009c0168ea30952129474684a108f63a746f58581005e24c403b402f804e00b475184a9094a019c6d6402d804e33fc016802f1bd60c047398061094e36b403a846280c300bc016802708f619bc67f8deb060201f2017c621004e11ec5b3802e80a300dc028402d805a2d9c03040319d3e36b402b803080c300b4310802708f600be0008ea100c236b425190d1058e256a016c72d0f621cbc3ba8621004e3a746f5802f005a01846d684a31d3e256c0ad845f05e63a0a016c57f19fe00b439687b10e5e1c44394878d1d3a181c013847b094e127c6d683071d3d00be013847b19fe3a8449887d51d1a129c24f806a804f3a7467f80271d46181c0398deb005a15fc0178dad020e121c04987290e5e1cb43c687110f6215a40958e3709a2061428086890a623a7a049c02f1b5a01cc6f580271d46023667f830108c639cc03ac669126100be67f80731bd600bc7508b11005e3a840138ea31d3a33fc39787751eba30b4746402f99fe01cc6f5802d004e3a8c74e802f1cc6042403a8e251f5608ec185807d8cd239ca03ace9d004e3a8c0398f5d005e398c746848302123d747468cff1bd600b433488a1153208ec67d830900aa16bc7a6402f9d3a009c03980750b22108410a8f5d06b216ec1e886170c360a248d28689005d01d67518f5d1d1a120c2108fab1eba3a346f5835900ea2ac467d829f00a901d615486670d6101ce8cd80271d4601cc6d680751d3a3a3424180011d42183c4ad802f0d1201f467d8a4c80fb194c33184070b2a174415d85af053e13a4547402f9d3a3a8c3038cff1d1a00bc241895b01ee234413b8cfb0b76163c6fa8799244a07942a287dc80eb01cc0ee8dac80e7009c03991a300c101ce0138ea31d3a121c75091a30001009e74e807d0cc201d401380731b59009e1d8865d1c7e073473990d11ee2009c8ba40758cc202346d6865d00ea0ec4746408d9bd6198408e83ad018501f6330807d1ce61974067407d80fa36b41d88661011319747468ea1000201d203ece9d020e33fc015807d1ce60564094870f0e5a19747508b7516223a348d18dea807700ec67f407d80fa0eb4746407d874e01f46f580011d4209e44ec407d874e085c32e866e80ef37ac6d68e9f2056256c0ad819116863a0a035c06b1d3d01d613683a71c7e0a0c4ea40659bd63a344508a99072a38fc10f827b23a1015667f865d1d46) (ReplayFast.packedGroup 6 0x4c01083ad001a16bc00d91f91c7e0bdc0004021802200342d78013075a173c8e981950196198401088bd17b6203c245402197a202440008055081e36aa00dc0110b9e02dc197810d0045004e008800d002600e41d686dd026e02dc05e85af0866179c71f80010d0e0bdc0488d4c8033139473e40138022003400985af1c7e10f41c180ae80271e8c81f8011016e43f435583830c2a04f448a40118022004c02940118022004e020800c8023198420c85d50b761764008904b017a018c91483ab0b820eb41ac4011802601a41d7801100d20eb433f83750d4231c41e140138bb2175436f8657080d003600c800d002619841ba4013801a00640108013209613341d6801b059e1a1a00dc0190042003400984cd075a110433084cd209602f471f808300aa17bc1b1401380260084266800d08fd004e2ec800d8cd2008400c91f9002600fc00080370019004e010866923f248440158013136a006400e801b004e01641c140278bee178c0008027113a00cc01bc0b11c7d00ce05e86870085006e01080130dca07fc0b586bf008e068486040138cd20024113801300421b9400c8001207a0d1430182b9009600dc0138141027a23e4655840519f9004e009800900320074010904b18b643042628b730a4a1b946468bbd03fe132c238819500363e441e28bd102c6478416e40138066173c010803f0262150400940338042150400c82271c7e02f4343845d1ba60192010c021000100ae3348008804319a414d801901960c8a00cc0b7003201a47ea908f016e03242f040198032089c0be80b701ee434c0008099207e00cc33482cf00421afc1ad89a5106227844e189e505662734332901d0f8d008605b80f7207e0b3c1138669062a00cc00c80e100423a246e98cf71bca460470e40218c6602dc07b8a4721a648a42098256803302dc2ec80f707aa40fc01082e70d3a1a5c26e801921a6089c05b80470cd20b3c52380011d120e143e34019844e05f40e8866905c6000417e8e890031008607b803321a60f5435b904f06f6472435f817d06ba0cec18c803f0002006607580b70f39004e8fc80b70ef20b1c87d8c4f23f21b94154834508ae0782004ca9d016e00740048013025a18c4309830d0579003625780008013002409685e900d6019c006400980120ebc005802b025900262e5834500121fa47874009807e087c00482bf0b960d1405b801d0dc2032c3f481c508ae002c00a82a7008a0cea004c21f065e06542e78345016e007437080cb025a0714204838908ae4394264814d001608ac19d82cb20b20d7c1bf84cb03560a6c00485a70fd900360ca85cb068a00643f4800c803302dc484801900d9003610f80210b96032c0b58a15050e003411580d2804301ac1ac807100322dcc058802080e3006405b890b00db2dcc22c406b807e019e1a281950dc205ac025802700160ebc1ac40659ad620c405040618ade0e0a02dc167058a185202cc5c9048d006e26680590116006a02cc50d07f9015e2b585bb0a09006602b800500ae13b400c80590012016c030850f12ae244c0bb81ff15b627bc1d4837c80c301644ec405b80b2016c4fc84f713f9016e28784fd13e901664f18509099a277a00cc05709da02dc02d801902ee01845008a0308920164260406180b6006402b84ed0a1201840bb805880c302dc3ce89ff00c2272442e838d20f6273a030c0b70de1016e02b81fd09da1b8c2ab405986be08d41b5405780b2015c46989870a2a27e202cc057099a1f5a02bc05713be016428884cd13b1016602b84ed131a016409b89490b16261c4c183a90dbe413c1d68901088e370a02cc057099a263202bc4ed0a16216442b894900ae02dc2e78901014e02f44c1806d1955015e4a481f50cf2263c2248057130602943d5876b0db618d43cd835f00b60164335832f071d01660fa898f099226240a188270c721b0c31f84b70ac6088c1da8bd080af263c2248983131e132436a8901129207d405287a50f7a458c4bf898912ba174c4c240559a9a35ec2478d6c80a70c8c00040478382011a028c5af04bd00ce0598032800702dc001404f8a961e02026c1730bdd011e1e08526808b191c11c402d875a2dcc040802c808735c46558d791ade35ec14e85770f763d7c345403d800a01242ec40378b7a33bc1504033816e02fa014c02905cd00be017804500d200cc09b84cd00760a6c0004033805e01140348669007a003401991f9006b28541ac4033802200340058705007a0114021802f00d202dc2678033006a066c0d280370676053c0f280df0077179c0b5403782ce0ce40b2816a806b01a401984cf0cd2172c2b386e105962bf401a816706720b6406d809f1f2a064c068403592b60fd40c9886308c900ce334886500d100c63fe8b4a805f010c022803d005e00c48e4865305c200cc10f80ef239207b4438800509ba19ec45f853e806700cc017803123920b84331803d002200340058591240a03dc2ba80f911fa45ec00780008067011401780312392010c01e800d00161334265813722f600cc1bc80ef0b620124047403399f62752018c02f008609ec02e8045007a00342ee80310db6016c0008363064500c6021805d005e09ec2ee906f05c100be0228e3f00862154141803d000203dc257890b113611348fc89ec8057179c61240278bd217942f3880d21cd))) (q (q (ReplayFast.packedGroup 4 0x349088007043d0036001800d0b5e0a0400680110b36017c2d78015016e00740018017058a0aec2a682c7000e03741a381551e86006c556801f05a1005e00887a3001a000c00b919b0b5e005405b801b23c21aac00fc0491b75006e774849a802f00448cd85e7002a02dc00e8003000e175c03d85bb00c200f43564011802200362f3800d00060b842dc84e900623d3400b400d800600347878017805a087a006c0150012003200ac0b7003a000c00380150bce087c02f8bc708b50056003800308f9004e05582828023000c02e400b8b22087a002c0170049000e00580110006001462d801f02d5003687e901c8017003400885af068a004c00180b7003a065419c921b0526198400590db184a00845e880010b3a07fc62390c10a4a132c17b80a91b5e14f401781b1009a1b42009c03b0021002e0058011075e05ac00a80110bce00d2001c011002602dc00d802f0046080c0998261000605aa011c011001a16bc8fc801b016e3c947ae85ef0069006e008801300360004040800d0b5e0d1423d85cb0b9e008c163827305760b141ac895b0f320d6c556805b0861008e008801300360004040800d0b5e38fc23d82a9016e097401180110026173c154800d04ba0b241df402380020fac207882d123d0086008800d16ce059a00dc011016e) (ReplayFast.packedGroup 3 0xa6c2ba8085077a133482182bf001a01bc05c82d1000a43042a2834c801b18543a083608013000400480cb053500260058009001a1b94003800b005a2f442e791f9001e1d3c6468014801f000c82b400d8016000c0069057001a1b940008433005a00641438358801b0024005c0b7003a000c016800d0bfe0b8400583aa801b00b40038bd1001a1b9405b800f017a004430180b70d0e02f4003835910ce0a1c1dd8716802300b400880158e4e0d62008c007018d003e00680b72096007462d86e50389003600680b70002001c00e829b00ae175a006c001000e0a6c2f380b7001e035c00e80570dba19e405a40078006)) (q (ReplayFast.packedGroup 2 0x4224844514a1002605b80070002021c0044007800e002c16380f68017001c07b8013001a080421d837900150036077827b0017422405b887f000100260028a52800f02dc01485d8800b000400380b7003a000c00585cf0b9600b400485af0bfe180432e82e10d7a087c028804f0b220654274854f01e2) (ReplayFast.packedGroup 1 0x40018005000d000e0028002800f111c22280068007000c4744007924a000e0018009000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25302 : (runProg 6 (evenMask 217) (s25302,get4 s25302 0) p25302).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h38 h68 h76 h88 h90 h96 h100 h102 h104 h108 h114 h118 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s25302 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4010 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z793 79),Z5309,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1925 38),(R (R Z6370 u24 24) u88 88),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u118 Z2896 118),Z7245,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4392 u26 26) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1021 u68 68) u88 88),Z5647,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2143,Z6607,Z2143,Z2143⟩,⟨(R u127 Z3164 127),(R (R Z7514 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4751,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1283 u90 90),(R Z5986 u68 68),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2358,(R (R (R Z6800 u24 24) u68 68) u88 88),Z2358,Z2358⟩,⟨Z3359,(R Z7717 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5059 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1550 u96 96),Z6136,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2551 49),Z6974,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4084 u76 76) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z888 u26 26),(R (R (R Z5421 u26 26) u90 90) u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2019,Z6412,Z2019,Z2019⟩,⟨Z2965,(R (R Z7311 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z261,Z4448,Z261,Z261⟩,⟨Z1071,(R Z5783 u100 100),Z1071,Z1071⟩,⟨(R u108 Z2174 108),Z6698,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u118 Z3221 118),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z472,(R (R Z4819 u26 26) u90 90),Z472,Z472⟩,⟨Z1381,(R Z6026 u68 68),Z1381,Z1381⟩,⟨Z2384,(R (R Z6832 u68 68) u104 104),Z2384,Z2384⟩,⟨Z3460,(R Z7778 u104 104),Z3460,Z3460⟩⟩,⟨⟨Z707,(R (R Z5112 u26 26) u90 90),Z707,Z707⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6179 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2657,(R (R Z7054 u24 24) u88 88),Z2657,Z2657⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4200 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z940,(R (R Z5525 u26 26) u90 90),Z940,Z940⟩,⟨Z2040,Z6492,Z2040,Z2040⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7384,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4564 u100 100),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u118 Z1112 118),Z5849,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R u108 Z2224 108),(R Z6740 u68 68),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3256 127),(R Z7645 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4890,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1456,Z6059,Z1456,Z1456⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6866 u68 68) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3538⟩,⟨⟨(R u15 Z726 15),Z5195,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1808,Z6230,Z1808,Z1808⟩,⟨(R u113 Z2739 113),Z7128,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3829⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4286,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z973,(R (R Z5571 u26 26) u90 90),Z973,Z973⟩,⟨Z2107,Z6555,Z2107,Z2107⟩,⟨(R u124 (R u108 Z3113 108) 124),(R (R Z7491 u24 24) u88 88),(R u124 (R u108 Z3113 108) 124),(R u124 (R u108 Z3113 108) 124)⟩⟩,⟨⟨Z353,Z4664,Z353,Z353⟩,⟨(R Z1177 u88 88),Z5943,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2338,(R Z6763 u68 68),Z2338,Z2338⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7688,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4966 u26 26) u76 76) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u32 Z1502 32),Z6090,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2524 49),Z6929,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3614⟩,⟨⟨(R u79 Z752 79),(R (R Z5232 u26 26) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1837,Z6314,Z1837,Z1837⟩,⟨(R u63 Z2826 63),(R (R Z7202 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4028,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5332 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1931 38),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2921 49),Z7268,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4400 u26 26) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1027,(R Z5761 u100 100),Z1027,Z1027⟩,⟨Z2153,Z6620,Z2153,Z2153⟩,⟨Z3177,(R (R Z7522 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4770 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,(R Z5994 u68 68),Z1341,Z1341⟩,⟨(R u38 Z2362 38),(R Z6814 u68 68),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3399,Z7731,Z3399,Z3399⟩⟩,⟨⟨Z677,Z5067,Z677,Z677⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6142 u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),Z6989,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4126,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z913 u114 114),(R Z5466 u100 100),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z2027 u104 104),(R Z6422 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2989 u26 26) u60 60),(R (R Z7316 u24 24) u88 88),(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨Z275,Z4458,Z275,Z275⟩,⟨Z1076,Z5823,Z1076,Z1076⟩,⟨(R u108 Z2178 108),(R Z6715 u68 68),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3233 63),(R (R Z7556 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4860 u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1390,Z6032,Z1390,Z1390⟩,⟨Z2393,(R Z6839 u68 68),Z2393,Z2393⟩,⟨Z3488,Z7816,Z3488,Z3488⟩⟩,⟨⟨Z711,(R Z5151 u100 100),Z711,Z711⟩,⟨(R u38 Z1723 38),Z6195,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2671 u60 60),(R (R Z7084 u24 24) u88 88),(R Z2671 u60 60),(R Z2671 u60 60)⟩,Z3763⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4228,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z950,(R (R Z5531 u26 26) u90 90),Z950,Z950⟩,⟨(R u38 Z2044 38),Z6504,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z3061 127),(R (R Z7398 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4576 u100 100),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u118 Z1122 118),Z5859,(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z6747 u68 68),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u127 Z3260 127),Z7651,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4904 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1471 u31 31),Z6066,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2475 u44 44),(R Z6880 u68 68),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3553⟩,⟨⟨(R u15 Z734 15),Z5204,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1814 u100 100),Z6248,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u118 Z2781 118),Z7136,(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3842⟩⟩,⟨⟨⟨Z155,Z4302,Z155,Z155⟩,⟨Z980,(R (R Z5581 u26 26) u90 90),Z980,Z980⟩,⟨Z2115,Z6560,Z2115,Z2115⟩,⟨(R u124 (R u108 Z3117 108) 124),(R (R Z7500 u24 24) u88 88),(R u124 (R u108 Z3117 108) 124),(R u124 (R u108 Z3117 108) 124)⟩⟩,⟨⟨Z375,Z4694,Z375,Z375⟩,⟨Z1235,(R Z5956 u68 68),Z1235,Z1235⟩,⟨Z2345,(R (R Z6772 u68 68) u104 104),Z2345,Z2345⟩,⟨Z3318,Z7694,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u32 Z1514 32),Z6102,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2533 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3618⟩,⟨⟨(R u15 Z759 15),(R Z5270 u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1874 38),Z6334,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2841 127),(R (R Z7207 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z3934 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4040,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5336 u26 26) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1939 38),(R (R Z6386 u24 24) u88 88),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2946 113),Z7280,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4408 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1048,(R Z5769 u100 100),Z1048,Z1048⟩,⟨(R u108 Z2163 108),(R Z6644 u104 104),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3201 u54 54),(R (R Z7527 u24 24) u88 88),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u65 Z441 65),Z4781,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,(R (R Z6002 u68 68) u104 104),Z1356,Z1356⟩,⟨(R u38 Z2366 38),(R Z6820 u68 68),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3418,Z7740,Z3418,Z3418⟩⟩,⟨⟨Z690,Z5072,Z690,Z690⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),Z6154,(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R u113 Z2624 113),Z7023,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4140,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z922,(R (R Z5509 u26 26) u90 90),Z922,Z922⟩,⟨(R u38 Z2032 38),Z6446,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u124 Z2994 124),Z7334,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨Z285,Z4486,Z285,Z285⟩,⟨Z1093,Z5832,Z1093,Z1093⟩,⟨Z2189,(R Z6728 u68 68),Z2189,Z2189⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7614 u104 104),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z503,(R Z4864 u100 100),Z503,Z503⟩,⟨(R u32 Z1399 32),Z6040,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2399 u102 102),(R Z6845 u68 68),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3496,Z7839,Z3496,Z3496⟩⟩,⟨⟨Z716,Z5173,Z716,Z716⟩,⟨(R (R Z1762 u100 100) u114 114),Z6202,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2696 u100 100) u114 114),(R (R Z7091 u24 24) u88 88),(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4244,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z961,(R (R (R Z5547 u26 26) u90 90) u100 100),Z961,Z961⟩,⟨Z2048,Z6535,Z2048,Z2048⟩,⟨(R u124 Z3101 124),(R (R Z7403 u24 24) u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z334 79),Z4628,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1142,(R Z5875 u68 68),Z1142,Z1142⟩,⟨Z2295,(R Z6752 u68 68),Z2295,Z2295⟩,⟨(R u63 Z3267 63),(R Z7660 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4923 u26 26) u76 76) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1490,Z6071,Z1490,Z1490⟩,⟨(R Z2479 u44 44),Z6901,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3578⟩,⟨⟨(R u79 Z744 79),(R (R Z5222 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1821,Z6264,Z1821,Z1821⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),(R (R Z7174 u24 24) u88 88),(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩,Z3861⟩⟩,⟨⟨⟨Z161,(R Z4332 u100 100),Z161,Z161⟩,⟨Z990,(R Z5610 u100 100),Z990,Z990⟩,⟨Z2130,Z6578,Z2130,Z2130⟩,⟨(R u63 Z3137 63),(R (R Z7504 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z379 u24 24),Z4712,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1257 u26 26),(R Z5964 u68 68),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u38 Z2350 38),(R Z6792 u68 68),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3325,Z7702,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z645 79),(R Z5030 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1525 u26 26),(R (R Z6116 u24 24) u88 88),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2537 113),(R (R Z6951 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3633⟩,⟨⟨(R u15 Z763 15),Z5288,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1897,(R (R Z6354 u24 24) u88 88),Z1897,Z1897⟩,⟨(R u127 Z2850 127),(R (R Z7214 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4064 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z877,(R Z5375 u100 100),Z877,Z877⟩,⟨Z2001,(R (R Z6399 u24 24) u88 88),Z2001,Z2001⟩,⟨(R u113 Z2955 113),(R (R Z7307 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z247,(R (R Z4420 u26 26) u90 90),Z247,Z247⟩,⟨Z1057,(R Z5774 u100 100),Z1057,Z1057⟩,⟨Z2167,Z6670,Z2167,Z2167⟩,⟨(R u118 Z3214 118),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u65 Z450 65),Z4795,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1369,(R Z6014 u68 68),Z1369,Z1369⟩,⟨Z2377,(R Z6826 u68 68),Z2377,Z2377⟩,⟨Z3437,Z7755,Z3437,Z3437⟩⟩,⟨⟨Z702,(R (R Z5103 u26 26) u90 90),Z702,Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6159,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),(R (R Z7039 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4174,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z934,(R (R Z5518 u26 26) u90 90),Z934,Z934⟩,⟨Z2036,Z6472,Z2036,Z2036⟩,⟨Z3018,Z7359,Z3018,Z3018⟩⟩,⟨⟨(R Z295 u102 102),Z4502,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1108,Z5840,Z1108,Z1108⟩,⟨(R u108 Z2217 108),(R (R (R Z6734 u24 24) u68 68) u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3251 127),Z7635,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4879,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u124 Z1429 124),(R (R Z6048 u24 24) u88 88),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6852 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3524⟩,⟨⟨Z720,Z5183,Z720,Z720⟩,⟨Z1783,Z6218,Z1783,Z1783⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z7111 u104 104),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4266,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z967,(R (R Z5562 u26 26) u90 90),Z967,Z967⟩,⟨Z2084,(R Z6544 u104 104),Z2084,Z2084⟩,⟨(R u124 (R u108 Z3109 108) 124),(R (R Z7410 u24 24) u88 88),(R u124 (R u108 Z3109 108) 124),(R u124 (R u108 Z3109 108) 124)⟩⟩,⟨⟨(R u79 Z343 79),Z4640,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1168,Z5907,Z1168,Z1168⟩,⟨Z2326,(R Z6756 u68 68),Z2326,Z2326⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7672 u104 104),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z579,(R (R (R Z4938 u26 26) u76 76) u90 90),Z579,Z579⟩,⟨Z1496,Z6079,Z1496,Z1496⟩,⟨(R u49 Z2509 49),Z6914,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3589⟩,⟨⟨(R u79 Z748 79),(R (R Z5228 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1828,(R (R Z6294 u24 24) u88 88),Z1828,Z1828⟩,⟨(R u118 (R (R Z2805 u102 102) u114 114) 118),Z7184,(R u118 (R (R Z2805 u102 102) u114 114) 118),(R u118 (R (R Z2805 u102 102) u114 114) 118)⟩,Z3875⟩⟩,⟨⟨⟨Z166,(R (R Z4374 u26 26) u90 90),Z166,Z166⟩,⟨Z1011,Z5626,Z1011,Z1011⟩,⟨Z2135,Z6591,Z2135,Z2135⟩,⟨(R u127 Z3153 127),(R (R Z7509 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4735 u76 76),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1274,(R (R (R Z5976 u24 24) u68 68) u88 88),Z1274,Z1274⟩,⟨Z2354,(R (R (R Z6796 u24 24) u68 68) u88 88),Z2354,Z2354⟩,⟨Z3351,Z7711,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z656 79),(R Z5039 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1546,Z6130,Z1546,Z1546⟩,⟨(R u49 Z2544 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3642⟩,⟨⟨(R u15 Z767 15),Z5297,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1919 u102 102),(R (R Z6363 u24 24) u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2881 u24 24) u54 54),Z7234,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,(R (R Z3996 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4012 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z810 u76 76) u96 96),Z5311,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u38 Z1926 38),(R (R Z6371 u24 24) u88 88),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R (R Z2910 u88 88) u104 104),Z7248,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4394 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1022 u68 68) u88 88),(R Z5666 u100 100),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2144,Z6608,Z2144,Z2144⟩,⟨(R u127 Z3165 127),(R (R (R Z7515 u24 24) u88 88) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4758 u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1285 u90 90),(R Z5990 u68 68),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u38 Z2359 38),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3392,Z7719,Z3392,Z3392⟩⟩,⟨⟨Z669,(R Z5063 u100 100),Z669,Z669⟩,⟨(R (R Z1552 u90 90) u96 96),Z6138,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2594,(R Z6975 u104 104),Z2594,Z2594⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4092 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z889 u26 26),(R (R Z5424 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2022,Z6414,Z2022,Z2022⟩,⟨(R Z2986 u60 60),(R (R Z7312 u24 24) u88 88),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u38 Z262 38),Z4452,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1072,(R Z5785 u100 100),Z1072,Z1072⟩,⟨(R u108 Z2175 108),Z6706,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3222,(R (R (R Z7551 u24 24) u88 88) u104 104),Z3222,Z3222⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4822 u26 26) u90 90),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1382,(R Z6028 u68 68),Z1382,Z1382⟩,⟨Z2386,(R Z6835 u68 68),Z2386,Z2386⟩,⟨Z3464,(R Z7779 u104 104),Z3464,Z3464⟩⟩,⟨⟨Z708,(R (R Z5114 u26 26) u90 90),Z708,Z708⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6180 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2666,(R (R Z7068 u24 24) u88 88),Z2666,Z2666⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4204,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z941,(R (R Z5527 u26 26) u90 90),Z941,Z941⟩,⟨(R u38 Z2041 38),Z6496,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7385,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z300,(R Z4568 u100 100),Z300,Z300⟩,⟨Z1119,Z5853,Z1119,Z1119⟩,⟨(R u108 Z2225 108),(R (R Z6741 u68 68) u104 104),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3257 127),Z7646,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4893,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1464,Z6062,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6868 u68 68) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3539⟩,⟨⟨(R u15 Z728 15),(R Z5198 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1809,Z6232,Z1809,Z1809⟩,⟨(R u113 Z2743 113),(R Z7130 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3830⟩⟩,⟨⟨⟨Z146,Z4290,Z146,Z146⟩,⟨Z974,(R (R Z5573 u26 26) u90 90),Z974,Z974⟩,⟨Z2108,Z6556,Z2108,Z2108⟩,⟨(R u124 (R u108 Z3114 108) 124),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u124 (R u108 Z3114 108) 124),(R u124 (R u108 Z3114 108) 124)⟩⟩,⟨⟨Z354,Z4676,Z354,Z354⟩,⟨(R Z1179 u88 88),Z5951,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2342,(R (R (R Z6765 u24 24) u68 68) u88 88),Z2342,Z2342⟩,⟨(R u127 (R u124 Z3296 124) 127),Z7689,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨Z618,(R (R (R (R Z4969 u26 26) u76 76) u90 90) u100 100),Z618,Z618⟩,⟨(R u32 Z1503 32),Z6091,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2530 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3615⟩,⟨⟨(R u79 Z754 79),(R (R Z5234 u26 26) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1840 u44 44),Z6318,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u127 Z2834 127),(R (R Z7203 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4034,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5333 u26 26) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1933 38),(R (R Z6378 u24 24) u88 88),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2932 49),(R Z7275 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4402 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1031,(R Z5762 u100 100),Z1031,Z1031⟩,⟨Z2154,Z6626,Z2154,Z2154⟩,⟨Z3190,(R (R Z7523 u24 24) u88 88),Z3190,Z3190⟩⟩,⟨⟨(R u65 Z434 65),(R Z4774 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,(R Z5996 u68 68),Z1343,Z1343⟩,⟨(R u38 Z2363 38),(R Z6817 u68 68),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3412,(R Z7734 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z683,Z5068,Z683,Z683⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),Z6146,(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨(R u113 Z2621 113),Z6991,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4134 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z914 u90 90) u114 114),(R Z5469 u100 100),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R Z2028 u104 104),Z6426,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2990 u26 26),(R (R Z7317 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z276,(R Z4476 u100 100),Z276,Z276⟩,⟨Z1081,Z5824,Z1081,Z1081⟩,⟨Z2180,(R (R (R Z6717 u24 24) u68 68) u88 88),Z2180,Z2180⟩,⟨(R u63 Z3234 63),(R (R Z7561 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4861 u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1392,Z6034,Z1392,Z1392⟩,⟨(R Z2395 u102 102),(R (R Z6841 u68 68) u104 104),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3489,(R Z7819 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z713,(R Z5153 u100 100),Z713,Z713⟩,⟨Z1736,Z6196,Z1736,Z1736⟩,⟨(R u124 Z2678 124),(R (R Z7085 u24 24) u88 88),(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3764⟩⟩,⟨⟨⟨Z88,Z4232,Z88,Z88⟩,⟨Z951,(R (R (R Z5543 u26 26) u90 90) u100 100),Z951,Z951⟩,⟨(R u38 Z2045 38),Z6522,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3062 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4578 u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1123 u88 88),Z5861,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z6748 u68 68),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u127 Z3261 127),(R Z7653 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4911 u76 76) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,Z6067,Z1478,Z1478⟩,⟨(R Z2476 u44 44),Z6884,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3560⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z5208 u26 26) u90 90),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1815 u100 100),Z6252,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u118 Z2783 118),Z7159,(R u118 Z2783 118),(R u118 Z2783 118)⟩,Z3847⟩⟩,⟨⟨⟨Z158,Z4304,Z158,Z158⟩,⟨Z984,(R (R Z5583 u26 26) u90 90),Z984,Z984⟩,⟨Z2121,Z6566,Z2121,Z2121⟩,⟨(R u124 Z3119 124),(R (R Z7501 u24 24) u88 88),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R Z376 u24 24),Z4698,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1248,(R Z5958 u68 68),Z1248,Z1248⟩,⟨Z2347,(R Z6776 u68 68),Z2347,Z2347⟩,⟨Z3319,Z7696,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z5014 u76 76) u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u32 Z1515 32),Z6108,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2534 113),(R (R Z6948 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3619⟩,⟨⟨(R u15 Z760 15),(R Z5273 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1875 38),Z6338,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 Z2846 127),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4050 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5339 u26 26) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1942 38),(R (R Z6387 u24 24) u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2947 113),Z7287,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4410 u26 26) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1051,(R Z5770 u100 100),Z1051,Z1051⟩,⟨(R u108 Z2164 108),Z6659,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u118 Z3208 118),(R (R Z7528 u24 24) u88 88),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u65 Z446 65),Z4783,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1364 u31 31),(R (R Z6004 u68 68) u104 104),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2367,(R Z6821 u68 68),Z2367,Z2367⟩,⟨Z3420,(R Z7750 u104 104),Z3420,Z3420⟩⟩,⟨⟨Z691,(R (R Z5074 u26 26) u90 90),Z691,Z691⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z6155,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R u113 Z2632 113),Z7031,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4142,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z924,(R (R (R Z5511 u26 26) u90 90) u100 100),Z924,Z924⟩,⟨(R u38 Z2033 38),Z6456,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2997,(R Z7336 u104 104),Z2997,Z2997⟩⟩,⟨⟨Z287,Z4490,Z287,Z287⟩,⟨(R (R Z1100 u24 24) u54 54),Z5834,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R Z2211 u44 44),(R Z6730 u68 68),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3248 127),Z7619,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4865 u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u32 Z1400 32),Z6042,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2400 u102 102),(R Z6847 u68 68),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3498,Z7841,Z3498,Z3498⟩⟩,⟨⟨Z717,Z5174,Z717,Z717⟩,⟨(R (R Z1763 u102 102) u114 114),Z6203,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2700,(R (R Z7092 u24 24) u88 88),Z2700,Z2700⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4258 u26 26) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z964,(R (R (R Z5548 u26 26) u90 90) u100 100),Z964,Z964⟩,⟨Z2049,Z6536,Z2049,Z2049⟩,⟨(R u124 (R u108 Z3105 108) 124),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u124 (R u108 Z3105 108) 124),(R u124 (R u108 Z3105 108) 124)⟩⟩,⟨⟨(R u79 Z335 79),Z4634,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1153 u24 24) u31 31),Z5879,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2300,(R Z6753 u68 68),Z2300,Z2300⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7667 u104 104),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z567,(R Z4924 u76 76),Z567,Z567⟩,⟨Z1491,Z6072,Z1491,Z1491⟩,⟨(R u108 Z2492 108),(R (R Z6903 u24 24) u88 88),(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3581⟩,⟨⟨(R u79 Z745 79),(R (R Z5223 u26 26) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1822,Z6272,Z1822,Z1822⟩,⟨(R u118 (R Z2801 u114 114) 118),Z7176,(R u118 (R Z2801 u114 114) 118),(R u118 (R Z2801 u114 114) 118)⟩,Z3866⟩⟩,⟨⟨⟨Z162,Z4360,Z162,Z162⟩,⟨Z998,(R Z5611 u100 100),Z998,Z998⟩,⟨Z2131,Z6580,Z2131,Z2131⟩,⟨(R u63 Z3140 63),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4718,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1259 u26 26),(R Z5968 u68 68),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2351,(R (R (R Z6793 u24 24) u68 68) u88 88),Z2351,Z2351⟩,⟨Z3327,(R Z7705 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z646 79),(R Z5032 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1534,Z6118,Z1534,Z1534⟩,⟨(R u113 Z2538 113),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3637⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5289,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1911,(R (R Z6358 u24 24) u88 88),Z1911,Z1911⟩,⟨(R u127 Z2852 127),Z7228,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4066 u26 26) u76 76) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z885 u26 26),(R Z5381 u100 100),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2002,(R (R Z6400 u24 24) u88 88),Z2002,Z2002⟩,⟨(R u113 Z2956 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z249,Z4424,Z249,Z249⟩,⟨Z1058,(R Z5775 u100 100),Z1058,Z1058⟩,⟨Z2168,Z6690,Z2168,Z2168⟩,⟨(R u118 Z3217 118),(R (R Z7542 u24 24) u88 88),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u65 Z452 65),Z4796,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1371,(R Z6015 u68 68),Z1371,Z1371⟩,⟨Z2378,(R Z6828 u68 68),Z2378,Z2378⟩,⟨Z3452,Z7758,Z3452,Z3452⟩⟩,⟨⟨Z703,(R (R (R Z5105 u26 26) u90 90) u100 100),Z703,Z703⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6166,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),(R Z7046 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4178,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z935,(R (R Z5520 u26 26) u90 90),Z935,Z935⟩,⟨Z2037,Z6478,Z2037,Z2037⟩,⟨(R u63 Z3037 63),Z7361,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z296 u102 102),Z4504,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u118 Z1109 118),Z5843,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R u108 Z2218 108),(R Z6737 u68 68),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3252 127),(R Z7636 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4883,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6050,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6853 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3527⟩,⟨⟨Z721,Z5186,Z721,Z721⟩,⟨Z1785,Z6219,Z1785,Z1785⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7112,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4274 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z969,(R (R Z5567 u26 26) u90 90),Z969,Z969⟩,⟨Z2096,Z6546,Z2096,Z2096⟩,⟨(R u124 Z3110 124),(R Z7470 u104 104),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u79 Z344 79),Z4658,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1171,Z5911,Z1171,Z1171⟩,⟨Z2327,(R (R Z6757 u68 68) u104 104),Z2327,Z2327⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7674,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z582,(R Z4939 u76 76),Z582,Z582⟩,⟨Z1497,Z6086,Z1497,Z1497⟩,⟨(R u49 Z2511 49),Z6916,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3591⟩,⟨⟨(R u79 Z749 79),(R (R Z5229 u26 26) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1830,Z6298,Z1830,Z1830⟩,⟨Z2806,Z7185,Z2806,Z2806⟩,Z3878⟩⟩,⟨⟨⟨Z167,(R (R Z4376 u26 26) u90 90),Z167,Z167⟩,⟨(R (R Z1017 u68 68) u88 88),Z5628,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2136,Z6598,Z2136,Z2136⟩,⟨(R u127 Z3154 127),(R (R Z7511 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z4737 u26 26) u76 76) u90 90),(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1277,(R Z5978 u68 68),Z1277,Z1277⟩,⟨Z2355,(R (R (R Z6797 u24 24) u68 68) u88 88),Z2355,Z2355⟩,⟨Z3352,(R Z7712 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z657 79),(R Z5044 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z6131,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2545 49),(R (R Z6958 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3649⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5303,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1920 u102 102),(R (R Z6364 u24 24) u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2883 u24 24) u54 54),Z7235,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4018,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,(R (R Z5328 u26 26) u90 90),Z811,Z811⟩,⟨(R u38 Z1928 38),(R (R Z6372 u24 24) u88 88),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2912,(R Z7250 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4396 u26 26) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1023,(R Z5668 u100 100),Z1023,Z1023⟩,⟨Z2145,Z6615,Z2145,Z2145⟩,⟨(R u127 Z3166 127),(R (R Z7518 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4762,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1286 u90 90),(R Z5991 u68 68),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2360,(R (R (R Z6803 u24 24) u68 68) u88 88),Z2360,Z2360⟩,⟨Z3395,Z7727,Z3395,Z3395⟩⟩,⟨⟨Z671,Z5065,Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6139,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),Z6978,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4112 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z902,Z5436,Z902,Z902⟩,⟨(R Z2024 u104 104),Z6416,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2987 u26 26) u60 60),(R (R (R Z7313 u24 24) u88 88) u104 104),(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨(R u38 Z263 38),Z4454,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1074,Z5817,Z1074,Z1074⟩,⟨(R u108 Z2176 108),(R Z6713 u68 68),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u118 Z3223 118),(R (R Z7553 u24 24) u88 88),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z481,(R (R Z4823 u26 26) u90 90),Z481,Z481⟩,⟨Z1387,Z6030,Z1387,Z1387⟩,⟨Z2387,(R Z6836 u68 68),Z2387,Z2387⟩,⟨Z3465,(R Z7781 u104 104),Z3465,Z3465⟩⟩,⟨⟨Z709,(R Z5128 u100 100),Z709,Z709⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6184,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2668 u60 60),(R (R Z7082 u24 24) u88 88),(R Z2668 u60 60),(R Z2668 u60 60)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4216 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z948,(R (R Z5528 u26 26) u90 90),Z948,Z948⟩,⟨(R u38 Z2042 38),Z6498,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u127 Z3056 127),Z7387,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4572 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u118 Z1120 118),Z5854,(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2241,(R Z6742 u68 68),Z2241,Z2241⟩,⟨(R u127 Z3258 127),Z7648,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4894,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1465,Z6063,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6870 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3540⟩,⟨⟨(R u15 Z730 15),Z5200,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1812 u100 100),(R (R Z6238 u24 24) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2744 113),Z7131,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3831⟩⟩,⟨⟨⟨Z149,Z4294,Z149,Z149⟩,⟨Z978,(R (R Z5577 u26 26) u90 90),Z978,Z978⟩,⟨Z2110,Z6558,Z2110,Z2110⟩,⟨(R u124 Z3115 124),(R (R Z7497 u24 24) u88 88),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨Z364,Z4678,Z364,Z364⟩,⟨(R Z1180 u88 88),(R Z5954 u68 68),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2343,(R Z6767 u68 68),Z2343,Z2343⟩,⟨(R u127 Z3298 127),(R Z7690 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4972 u26 26) u76 76) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 Z1504 32),Z6092,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2531 113),(R Z6939 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3616⟩,⟨⟨(R u79 Z757 79),(R Z5248 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,(R Z6322 u104 104),Z1871,Z1871⟩,⟨(R u127 Z2837 127),(R (R Z7204 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R (R Z3918 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4036,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5334 u26 26) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1935 38),(R (R Z6379 u24 24) u88 88),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2940 113),(R Z7277 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4404 u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1032,(R Z5764 u100 100),Z1032,Z1032⟩,⟨Z2155,(R Z6630 u104 104),Z2155,Z2155⟩,⟨Z3196,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z437 65),Z4776,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1350,(R Z5998 u68 68),Z1350,Z1350⟩,⟨Z2364,(R Z6818 u68 68),Z2364,Z2364⟩,⟨Z3413,Z7735,Z3413,Z3413⟩⟩,⟨⟨Z688,Z5069,Z688,Z688⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),Z6147,(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨(R u113 Z2622 113),Z7010,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4136 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z915 u90 90) u114 114),Z5481,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z2029,Z6434,Z2029,Z2029⟩,⟨(R (R Z2991 u26 26) u60 60),(R (R Z7319 u24 24) u88 88),(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨Z281,Z4482,Z281,Z281⟩,⟨Z1082,Z5827,Z1082,Z1082⟩,⟨Z2182,(R Z6720 u68 68),Z2182,Z2182⟩,⟨(R u63 Z3235 63),(R (R Z7563 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4862 u100 100),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1393,Z6035,Z1393,Z1393⟩,⟨(R Z2396 u102 102),(R Z6842 u68 68),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3493,(R Z7827 u104 104),Z3493,Z3493⟩⟩,⟨⟨Z714,(R Z5156 u100 100),Z714,Z714⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z6198,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u124 Z2682 124),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u124 Z2682 124),(R u124 Z2682 124)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4238,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z952,(R (R (R Z5544 u26 26) u90 90) u100 100),Z952,Z952⟩,⟨(R u38 Z2046 38),Z6530,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3063 127),(R (R Z7400 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4580 u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1129,Z5863,Z1129,Z1129⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z6749 u68 68),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u127 Z3263 127),Z7654,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4917 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1481,Z6068,Z1481,Z1481⟩,⟨(R Z2477 u44 44),(R (R Z6887 u24 24) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3561⟩,⟨⟨(R u79 Z742 79),(R Z5212 u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,Z6256,Z1817,Z1817⟩,⟨(R u118 Z2788 118),Z7162,(R u118 Z2788 118),(R u118 Z2788 118)⟩,Z3848⟩⟩,⟨⟨⟨Z159,(R (R Z4314 u26 26) u90 90),Z159,Z159⟩,⟨Z985,Z5591,Z985,Z985⟩,⟨Z2125,Z6568,Z2125,Z2125⟩,⟨(R u63 Z3127 63),(R (R Z7502 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z377 u24 24),Z4700,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1254,(R Z5960 u68 68),Z1254,Z1254⟩,⟨Z2348,(R (R (R Z6779 u24 24) u68 68) u88 88),Z2348,Z2348⟩,⟨Z3320,(R Z7698 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z5015 u76 76) u100 100),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u32 Z1516 32),Z6110,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2535 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3620⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5274 u100 100),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u38 Z1879 38),Z6346,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2847 127),(R (R Z7211 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4056 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5345,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,(R (R Z6390 u24 24) u88 88),Z1977,Z1977⟩,⟨(R u113 Z2952 113),Z7289,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4412 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1052,(R Z5771 u100 100),Z1052,Z1052⟩,⟨(R u108 Z2165 108),Z6662,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u118 Z3211 118),(R (R Z7530 u24 24) u88 88),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4785 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1366 u31 31),(R Z6007 u68 68),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u38 Z2368 38),(R (R Z6822 u68 68) u104 104),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3432,(R Z7751 u104 104),Z3432,Z3432⟩⟩,⟨⟨Z694,(R Z5078 u100 100),Z694,Z694⟩,⟨Z1659,Z6156,Z1659,Z1659⟩,⟨(R u113 Z2633 113),Z7033,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4152 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z925,(R (R Z5514 u26 26) u90 90),Z925,Z925⟩,⟨(R u38 Z2034 38),Z6460,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u124 Z3003 124),Z7340,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨Z290,Z4494,Z290,Z290⟩,⟨(R (R Z1102 u24 24) u54 54),Z5838,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R Z2212 u44 44),(R Z6731 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3249 127),Z7633,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4867 u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u32 Z1411 32),(R (R Z6046 u24 24) u88 88),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2401,(R Z6848 u68 68),Z2401,Z2401⟩,⟨Z3506,Z7850,Z3506,Z3506⟩⟩,⟨⟨Z718,Z5177,Z718,Z718⟩,⟨Z1765,(R Z6208 u104 104),Z1765,Z1765⟩,⟨(R u49 Z2719 49),(R (R Z7094 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4260 u26 26) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z965,(R (R (R Z5550 u26 26) u90 90) u100 100),Z965,Z965⟩,⟨Z2050,Z6538,Z2050,Z2050⟩,⟨(R u124 Z3106 124),(R (R Z7407 u24 24) u88 88),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u79 Z340 79),Z4636,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5895,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2318,(R Z6754 u68 68),Z2318,Z2318⟩,⟨(R u63 Z3272 63),(R Z7669 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z573,(R (R Z4927 u76 76) u100 100),Z573,Z573⟩,⟨Z1494,(R Z6076 u104 104),Z1494,Z1494⟩,⟨(R u108 Z2493 108),Z6906,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3582⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5225 u26 26) u90 90) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1824,Z6280,Z1824,Z1824⟩,⟨(R u118 (R (R Z2802 u102 102) u114 114) 118),Z7177,(R u118 (R (R Z2802 u102 102) u114 114) 118),(R u118 (R (R Z2802 u102 102) u114 114) 118)⟩,Z3868⟩⟩,⟨⟨⟨Z164,(R (R Z4370 u26 26) u90 90),Z164,Z164⟩,⟨Z1000,(R Z5613 u100 100),Z1000,Z1000⟩,⟨Z2133,Z6586,Z2133,Z2133⟩,⟨(R u127 Z3151 127),(R (R Z7506 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4726,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R Z1260 u26 26),(R Z5970 u68 68),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2352,(R (R (R Z6794 u24 24) u68 68) u88 88),Z2352,Z2352⟩,⟨Z3328,Z7706,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z647 79),(R Z5033 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1535,Z6122,Z1535,Z1535⟩,⟨(R (R u113 Z2540 113) u114 114),(R (R Z6953 u24 24) u88 88),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,Z3639⟩,⟨⟨(R u15 Z765 15),Z5293,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1912,(R (R Z6359 u24 24) u88 88),Z1912,Z1912⟩,⟨Z2855,Z7229,Z2855,Z2855⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4068 u26 26) u76 76) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z886 u26 26),Z5412,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2015,Z6406,Z2015,Z2015⟩,⟨(R u113 Z2958 113),(R (R Z7309 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4432 u100 100),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1063,(R Z5778 u100 100),Z1063,Z1063⟩,⟨Z2169,Z6691,Z2169,Z2169⟩,⟨(R u118 Z3218 118),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z459,(R (R Z4814 u26 26) u90 90),Z459,Z459⟩,⟨Z1375,(R Z6018 u68 68),Z1375,Z1375⟩,⟨Z2380,(R Z6829 u68 68),Z2380,Z2380⟩,⟨Z3456,Z7765,Z3456,Z3456⟩⟩,⟨⟨Z704,(R (R Z5108 u26 26) u90 90),Z704,Z704⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6172,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2645,Z7049,Z2645,Z2645⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4186,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z938,(R (R (R Z5522 u26 26) u90 90) u100 100),Z938,Z938⟩,⟨Z2038,Z6482,Z2038,Z2038⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7376,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4558 u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1110,Z5846,Z1110,Z1110⟩,⟨(R u108 Z2219 108),(R Z6738 u68 68),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3253 127),Z7643,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4885,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1447,Z6054,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6862 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3531⟩,⟨⟨Z722,Z5189,Z722,Z722⟩,⟨Z1788,Z6222,Z1788,Z1788⟩,⟨(R u118 (R u113 Z2733 113) 118),Z7117,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4276 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z970,(R (R Z5568 u26 26) u90 90),Z970,Z970⟩,⟨Z2099,Z6547,Z2099,Z2099⟩,⟨(R u124 (R u108 Z3111 108) 124),(R (R Z7489 u24 24) u88 88),(R u124 (R u108 Z3111 108) 124),(R u124 (R u108 Z3111 108) 124)⟩⟩,⟨⟨(R u79 Z346 79),Z4660,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1174,Z5915,Z1174,Z1174⟩,⟨Z2329,(R Z6760 u68 68),Z2329,Z2329⟩,⟨(R u127 Z3292 127),Z7677,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4942 u76 76) u100 100),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1499,Z6087,Z1499,Z1499⟩,⟨(R u49 Z2515 49),(R (R Z6918 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3602⟩,⟨⟨(R u79 Z750 79),(R (R Z5230 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1831,Z6307,Z1831,Z1831⟩,⟨(R u63 Z2814 63),(R (R Z7188 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3879⟩⟩,⟨⟨⟨Z194,(R (R (R Z4381 u26 26) u90 90) u100 100),Z194,Z194⟩,⟨(R Z1018 u88 88),Z5629,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2141,Z6600,Z2141,Z2141⟩,⟨(R u127 Z3162 127),(R (R Z7512 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R Z4745 u76 76),(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1280,(R Z5982 u68 68),Z1280,Z1280⟩,⟨(R u38 Z2356 38),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3355,(R Z7714 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z658 79),(R Z5051 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6132,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2549 49),Z6960,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3651⟩,⟨⟨(R u79 Z786 79),Z5306,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1922 u102 102),(R (R Z6366 u24 24) u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2884 u24 24),(R Z7241 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4020,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5330 u26 26) u90 90) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1929 38),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2920 49),(R Z7258 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4398 u26 26) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1025,Z5689,Z1025,Z1025⟩,⟨Z2146,Z6616,Z2146,Z2146⟩,⟨Z3175,(R (R Z7519 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z415 1),Z4768,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1287,(R Z5992 u68 68),Z1287,Z1287⟩,⟨Z2361,(R (R (R Z6805 u24 24) u68 68) u88 88),Z2361,Z2361⟩,⟨Z3397,Z7729,Z3397,Z3397⟩⟩,⟨⟨Z676,Z5066,Z676,Z676⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6140,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),Z6982,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3683⟩⟩,⟨⟨⟨Z35,Z4122,Z35,Z35⟩,⟨(R (R Z912 u90 90) u114 114),Z5447,(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨(R Z2025 u104 104),Z6418,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2988 u26 26) u60 60),(R (R Z7314 u24 24) u88 88),(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨(R u38 Z267 38),Z4456,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1075,Z5819,Z1075,Z1075⟩,⟨(R u108 Z2177 108),(R Z6714 u68 68),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3226,(R (R Z7554 u24 24) u88 88),Z3226,Z3226⟩⟩,⟨⟨(R Z482 u26 26),(R Z4839 u100 100),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1389,Z6031,Z1389,Z1389⟩,⟨Z2390,(R Z6838 u68 68),Z2390,Z2390⟩,⟨Z3467,(R Z7799 u104 104),Z3467,Z3467⟩⟩,⟨⟨Z710,(R Z5150 u100 100),Z710,Z710⟩,⟨Z1712,Z6194,Z1712,Z1712⟩,⟨Z2670,(R (R Z7083 u24 24) u88 88),Z2670,Z2670⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4224,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z949,(R (R Z5529 u26 26) u90 90),Z949,Z949⟩,⟨(R u38 Z2043 38),Z6500,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u127 Z3057 127),Z7396,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4574 u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u118 Z1121 118),Z5857,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u108 Z2269 108),(R Z6744 u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3259 127),Z7649,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4898,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1470 u31 31),Z6064,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2454,(R Z6873 u68 68),Z2454,Z2454⟩,Z3542⟩,⟨⟨(R u15 Z731 15),Z5202,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1813 u100 100),Z6244,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2745 113),Z7133,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3832⟩⟩,⟨⟨⟨Z152,Z4298,Z152,Z152⟩,⟨Z979,(R (R Z5580 u26 26) u90 90),Z979,Z979⟩,⟨Z2112,Z6559,Z2112,Z2112⟩,⟨(R u124 (R u108 Z3116 108) 124),(R (R Z7498 u24 24) u88 88),(R u124 (R u108 Z3116 108) 124),(R u124 (R u108 Z3116 108) 124)⟩⟩,⟨⟨Z366,Z4684,Z366,Z366⟩,⟨Z1181,(R Z5955 u68 68),Z1181,Z1181⟩,⟨Z2344,(R Z6768 u68 68),Z2344,Z2344⟩,⟨Z3317,Z7693,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4975 u26 26) u76 76) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1510,Z6098,Z1510,Z1510⟩,⟨(R u113 Z2532 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3617⟩,⟨⟨Z758,(R Z5269 u100 100),Z758,Z758⟩,⟨(R u38 Z1873 38),Z6326,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2840 127),(R (R Z7205 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R (R Z3919 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4038,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5335 u26 26) u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1937 38),(R (R Z6380 u24 24) u88 88),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2943 113),Z7279,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4406 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1037,(R Z5768 u100 100),Z1037,Z1037⟩,⟨Z2156,(R Z6640 u104 104),Z2156,Z2156⟩,⟨Z3200,(R (R Z7525 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z440 65),Z4780,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1355,(R Z6000 u68 68),Z1355,Z1355⟩,⟨(R u38 Z2365 38),(R Z6819 u68 68),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3417,Z7738,Z3417,Z3417⟩⟩,⟨⟨Z689,Z5070,Z689,Z689⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6148,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2623 113),Z7015,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4138,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,Z5491,Z917,Z917⟩,⟨(R u38 Z2031 38),Z6438,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u124 Z2992 124),Z7333,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z284,Z4484,Z284,Z284⟩,⟨Z1084,Z5828,Z1084,Z1084⟩,⟨Z2187,(R Z6727 u68 68),Z2187,Z2187⟩,⟨(R u63 Z3239 63),(R (R Z7565 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z492,(R Z4863 u100 100),Z492,Z492⟩,⟨Z1394,Z6036,Z1394,Z1394⟩,⟨(R Z2398 u102 102),(R Z6844 u68 68),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3495,Z7837,Z3495,Z3495⟩⟩,⟨⟨Z715,Z5166,Z715,Z715⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z6200,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u124 Z2691 124),(R (R Z7089 u24 24) u88 88),(R u124 Z2691 124),(R u124 Z2691 124)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4240,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z960,(R (R (R Z5546 u26 26) u90 90) u100 100),Z960,Z960⟩,⟨Z2047,Z6534,Z2047,Z2047⟩,⟨(R u124 (R u108 Z3100 108) 124),(R (R Z7401 u24 24) u88 88),(R u124 (R u108 Z3100 108) 124),(R u124 (R u108 Z3100 108) 124)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4588 u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1141,Z5865,Z1141,Z1141⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R (R Z6750 u24 24) u68 68) u88 88),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u63 Z3266 63),Z7659,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4921 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1482,Z6070,Z1482,Z1482⟩,⟨Z2478,Z6898,Z2478,Z2478⟩,Z3575⟩,⟨⟨(R u79 Z743 79),Z5218,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1819,Z6260,Z1819,Z1819⟩,⟨(R u118 Z2794 118),Z7169,(R u118 Z2794 118),(R u118 Z2794 118)⟩,Z3849⟩⟩,⟨⟨⟨Z160,(R (R Z4316 u26 26) u90 90),Z160,Z160⟩,⟨Z986,(R Z5609 u100 100),Z986,Z986⟩,⟨Z2128,Z6570,Z2128,Z2128⟩,⟨(R u63 Z3128 63),(R (R Z7503 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z378 u24 24),Z4710,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1256 u26 26),(R Z5962 u68 68),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2349,(R Z6789 u68 68),Z2349,Z2349⟩,⟨Z3324,Z7701,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5017 u76 76) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1520,(R (R Z6114 u24 24) u88 88),Z1520,Z1520⟩,⟨(R u113 Z2536 113),(R (R Z6950 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3632⟩,⟨⟨(R u15 Z762 15),(R Z5276 u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1886,(R (R Z6350 u24 24) u88 88),Z1886,Z1886⟩,⟨(R u127 Z2849 127),(R (R Z7212 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4058 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R Z5353 u100 100),Z864,Z864⟩,⟨Z1978,(R (R Z6398 u24 24) u88 88),Z1978,Z1978⟩,⟨(R u113 Z2953 113),(R (R Z7293 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z244,(R (R Z4418 u26 26) u90 90),Z244,Z244⟩,⟨Z1053,(R Z5773 u100 100),Z1053,Z1053⟩,⟨(R u108 Z2166 108),Z6663,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u118 Z3212 118),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4789 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1367 u31 31),(R Z6008 u68 68),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2375,(R Z6823 u68 68),Z2375,Z2375⟩,⟨Z3434,(R Z7753 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z695,(R (R Z5102 u26 26) u90 90),Z695,Z695⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6158,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),Z7035,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4170,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,(R (R Z5517 u26 26) u90 90),Z926,Z926⟩,⟨Z2035,Z6470,Z2035,Z2035⟩,⟨(R (R Z3016 u90 90) u114 114),Z7350,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨Z294,Z4498,Z294,Z294⟩,⟨Z1107,Z5839,Z1107,Z1107⟩,⟨(R Z2214 u44 44),(R Z6733 u68 68),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3250 127),Z7634,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4877,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R Z1418 u26 26) u60 60),(R (R Z6047 u24 24) u88 88),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6849 u68 68) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3517⟩,⟨⟨Z719,Z5180,Z719,Z719⟩,⟨Z1770,Z6212,Z1770,Z1770⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7108,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4262,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z966,(R (R Z5559 u26 26) u90 90),Z966,Z966⟩,⟨Z2083,Z6540,Z2083,Z2083⟩,⟨(R u124 (R u108 Z3107 108) 124),(R (R Z7408 u24 24) u88 88),(R u124 (R u108 Z3107 108) 124),(R u124 (R u108 Z3107 108) 124)⟩⟩,⟨⟨(R u79 Z341 79),Z4638,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1167,Z5903,Z1167,Z1167⟩,⟨Z2319,(R Z6755 u68 68),Z2319,Z2319⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7670 u104 104),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z576,(R Z4936 u76 76),Z576,Z576⟩,⟨Z1495,Z6078,Z1495,Z1495⟩,⟨(R Z2504 u104 104),Z6913,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3585⟩,⟨⟨(R u79 Z747 79),(R (R Z5227 u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1825,Z6292,Z1825,Z1825⟩,⟨(R u118 (R (R Z2804 u102 102) u114 114) 118),(R Z7181 u104 104),(R u118 (R (R Z2804 u102 102) u114 114) 118),(R u118 (R (R Z2804 u102 102) u114 114) 118)⟩,Z3874⟩⟩,⟨⟨⟨Z165,(R (R Z4372 u26 26) u90 90),Z165,Z165⟩,⟨Z1005,(R Z5614 u100 100),Z1005,Z1005⟩,⟨Z2134,Z6590,Z2134,Z2134⟩,⟨(R u127 Z3152 127),(R (R Z7508 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R Z4733 u76 76),(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1273,(R (R (R Z5974 u24 24) u68 68) u88 88),Z1273,Z1273⟩,⟨(R u38 Z2353 38),(R (R (R Z6795 u24 24) u68 68) u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3335,Z7708,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z648 79),(R Z5038 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1536,Z6124,Z1536,Z1536⟩,⟨(R u49 Z2543 49),(R (R Z6955 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3641⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5294,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1918 u102 102),(R (R Z6362 u24 24) u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2859,(R Z7231 u104 104),Z2859,Z2859⟩,(R (R Z3994 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4072 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z887,(R (R Z5419 u26 26) u90 90),Z887,Z887⟩,⟨Z2016,Z6410,Z2016,Z2016⟩,⟨Z2961,(R (R Z7310 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨Z255,Z4440,Z255,Z255⟩,⟨Z1070,(R Z5779 u100 100),Z1070,Z1070⟩,⟨(R u108 Z2173 108),Z6692,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u118 Z3220 118),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z466,(R (R (R Z4816 u26 26) u90 90) u100 100),Z466,Z466⟩,⟨Z1376,(R Z6019 u68 68),Z1376,Z1376⟩,⟨Z2381,(R Z6830 u68 68),Z2381,Z2381⟩,⟨Z3458,(R Z7769 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z705,(R (R Z5111 u26 26) u90 90),Z705,Z705⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6178 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,Z7050,Z2647,Z2647⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4198 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z939,(R (R Z5524 u26 26) u90 90),Z939,Z939⟩,⟨Z2039,Z6490,Z2039,Z2039⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7380 u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4560 u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u118 Z1111 118),Z5847,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨(R u108 Z2223 108),(R Z6739 u68 68),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3254 127),Z7644,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z512,Z4889,Z512,Z512⟩,⟨Z1452,Z6058,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6865 u68 68) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3536⟩,⟨⟨Z723,(R (R Z5194 u26 26) u90 90),Z723,Z723⟩,⟨Z1789,Z6223,Z1789,Z1789⟩,⟨(R u113 Z2738 113),(R Z7121 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4282,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z972,(R (R Z5569 u26 26) u90 90),Z972,Z972⟩,⟨Z2104,Z6548,Z2104,Z2104⟩,⟨(R u124 Z3112 124),(R (R Z7490 u24 24) u88 88),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨Z349,Z4662,Z349,Z349⟩,⟨(R Z1176 u88 88),Z5931,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2330,(R Z6761 u68 68),Z2330,Z2330⟩,⟨(R u127 Z3293 127),Z7684,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4959 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1500,Z6088,Z1500,Z1500⟩,⟨(R u49 Z2518 49),Z6921,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3613⟩,⟨⟨(R u79 Z751 79),(R (R Z5231 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1834,Z6310,Z1834,Z1834⟩,⟨(R u63 Z2815 63),(R Z7195 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4384 u26 26) u90 90) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1019 u68 68) u88 88),Z5634,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2142,(R Z6604 u104 104),Z2142,Z2142⟩,⟨(R u127 Z3163 127),(R (R Z7513 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z406,(R Z4747 u76 76),Z406,Z406⟩,⟨(R Z1282 u90 90),(R Z5984 u68 68),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u38 Z2357 38),(R (R (R (R Z6799 u24 24) u68 68) u88 88) u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3357,(R Z7715 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z659 79),Z5058,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6134,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2550 49),Z6972,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3654⟩,⟨⟨(R u79 Z788 79),Z5307,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1923,(R (R Z6368 u24 24) u88 88),Z1923,Z1923⟩,⟨(R u118 Z2886 118),Z7244,(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z4004⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25302 ok25302)
