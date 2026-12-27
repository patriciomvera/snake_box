import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s31849 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227955) (lf 57349) (lf 57349)) (node (lf 720662262378037388) (lf 11543412780) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15503843527) (lf 9127297032) (lf 15503843527) (lf 15503843527)) (node (lf 16846250155) (lf 990899676335603772) (lf 16846250155) (lf 16846250155))) (node (node (lf 1188963496839159812) (lf 3539297) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 15637880969) (lf 136353267253326) (lf 15637880969) (lf 15637880969)) (node (lf 1089990970954113218) (lf 111060070252556) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880243) (lf 9003002015344788996178) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035172900632860393480) (lf 688163) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 100617462112403) (lf 1004403881905946644) (lf 100617462112403) (lf 100617462112403)) (node (lf 8389369947) (lf 8707854076080038838292) (lf 8389369947) (lf 8389369947)) (lf 16712114409)) (node (node (lf 1253401) (lf 98966247473176) (lf 1253401) (lf 1253401)) (node (lf 1107986125593821334) (lf 134155384815676) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7852597349) (lf 134151559610406) (lf 7852597349) (lf 7852597349)) (lf 8658067569))) (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 1319055) (lf 9298167914032467279916) (lf 1319055) (lf 1319055)) (node (lf 58829174300683) (lf 8707854069482969071624) (lf 58829174300683) (lf 58829174300683)) (node (lf 132507057823917) (lf 1044956066809086012) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9597722763) (lf 3178869) (lf 9597722763) (lf 9597722763)) (node (lf 15772115115) (lf 138553498501216) (lf 15772115115) (lf 15772115115)) (node (lf 12544308438262509764628) (lf 882786895388770324) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 112434676557187077582258228)) (node (node (lf 12013707411) (lf 6346364587667236257808) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579237) (lf 122608834625572) (lf 31339638579237) (lf 31339638579237)) (node (lf 138553499295962) (lf 882806686598234148) (lf 138553499295962) (lf 138553499295962)) (lf 16980598971)) (node (node (lf 101715631349909) (lf 6715389547731715719196) (lf 101715631349909) (lf 101715631349909)) (node (lf 67624059232307) (lf 1099000917913403462) (lf 67624059232307) (lf 67624059232307)) (node (lf 1892455) (lf 882803388063383602) (lf 1892455) (lf 1892455)) (lf 3227907))) (node (node (node (lf 4630683653) (lf 3457357) (lf 4630683653) (lf 4630683653)) (node (lf 10805813401) (lf 981883680853753908) (lf 10805813401) (lf 10805813401)) (node (lf 7315628101) (lf 6789167508031340363788) (lf 7315628101) (lf 7315628101)) (node (lf 1974511) (lf 8117513256112264724548) (lf 1974511) (lf 1974511))) (node (node (lf 80999653353768227677749252) (lf 3539325) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7315234829) (lf 122604673597448) (lf 7315234829) (lf 7315234829)) (node (lf 2040033) (lf 8707664924895688933396) (lf 2040033) (lf 2040033)) (lf 1135043461982748852)) (node (node (lf 83417800140907063963435012) (lf 7895981161854204739600) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64325524299813) (lf 14966636582) (lf 64325524299813) (lf 64325524299813)) (node (lf 1585337444088922204) (lf 990899676335603748) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 114852675792886373586534460)) (node (node (lf 6107389979) (lf 131951865233436) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860077) (lf 16376389748) (lf 68723570860077) (lf 68723570860077)) (node (lf 66528037642341) (lf 129754318340146) (lf 66528037642341) (lf 66528037642341)) (lf 3408153))) (node (node (node (lf 10134560903) (lf 3408215) (lf 10134560903) (lf 10134560903)) (node (lf 10773348927598900822020) (lf 123157516910646) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1071978770998018190) (lf 9002839847275296391180) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507124990184) (lf 115462277578826) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5301739535) (lf 10940022812) (lf 5301739535) (lf 5301739535)) (node (lf 16040386703) (lf 1004400582834143244) (lf 16040386703) (lf 16040386703)) (node (lf 138003407855819) (lf 8117450179329202356244) (lf 138003407855819) (lf 138003407855819)) (lf 66528440393833)) (node (node (lf 810733705035423876) (lf 9664364560) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1499191) (lf 1004410481391730744) (lf 1499191) (lf 1499191)) (node (lf 106994141370981130044981282) (lf 1044956066809085988) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1007735)) (node (node (lf 33537050976269) (lf 810742496564248620) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630403) (lf 666607515668217864) (lf 1630403) (lf 1630403)) (node (lf 16712081641) (lf 9002893914660080746552) (lf 16712081641) (lf 16712081641)) (lf 3326245)))) (node (node (node (node (lf 90119) (lf 3424565) (lf 90119) (lf 90119)) (node (lf 990878240020267148) (lf 131952938975276) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8486466157489704943750) (lf 8117450172732132589576) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930667) (lf 990900775847247932) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1122439) (lf 3309923) (lf 1122439) (lf 1122439)) (node (lf 127555698213000) (lf 15033172052) (lf 127555698213000) (lf 127555698213000)) (node (lf 8929206034056095482002) (lf 115458116829196) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 9224480056519836713138)) (node (node (lf 720655664502898824) (lf 14362894422) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133602810945683) (lf 1004413777510744084) (lf 133602810945683) (lf 133602810945683)) (node (lf 53332555767837) (lf 11140382756) (lf 53332555767837) (lf 53332555767837)) (lf 17249018041)) (node (node (lf 31337759285257) (lf 113259898847256) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136281) (lf 13154115652) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315693637) (lf 11408998442) (lf 7315693637) (lf 7315693637)) (lf 8657969249))) (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (node (lf 1826971) (lf 102266661453876) (lf 1826971) (lf 1826971)) (node (lf 120410416439435) (lf 666609714691473420) (lf 120410416439435) (lf 120410416439435)) (node (lf 9298240007368016167084) (lf 7453376426261984362564) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11476787339) (lf 3375481) (lf 11476787339) (lf 11476787339)) (node (lf 4094009387) (lf 963883575726997582) (lf 4094009387) (lf 4094009387)) (node (lf 12618104422856248672278) (lf 1044916484390027284) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 139104933028083)) (node (node (lf 12013756563) (lf 8264825971336519286800) (lf 12013756563) (lf 12013756563)) (node (lf 33538661834773) (lf 1826852) (lf 33538661834773) (lf 33538661834773)) (node (lf 138553297944732) (lf 1098979471933243428) (lf 138553297944732) (lf 138553297944732)) (lf 16846250171)) (node (node (lf 12416393365) (lf 8264916049926136627228) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550600218) (lf 1004423676739420234) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6912794663) (lf 1044932977064640562) (lf 6912794663) (lf 6912794663)) (lf 3178761))) (node (node (node (lf 13221568645) (lf 3440975) (lf 13221568645) (lf 13221568645)) (node (lf 15100813457) (lf 8043744285419708792884) (lf 15100813457) (lf 15100813457)) (node (lf 1495254456089526340) (lf 6789203536828359393292) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 1958119) (lf 8707854102468317904964) (lf 1958119) (lf 1958119))) (node (node (lf 86321394720901) (lf 3441023) (lf 86321394720901) (lf 86321394720901)) (node (lf 59927477723149) (lf 1004410478170505224) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794139) (lf 7748461254658811691028) (lf 1794139) (lf 1794139)) (lf 7986667575)) (node (node (lf 86321931657363) (lf 6715425569931664982032) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568007182266614972436) (lf 1099000915765919782) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1585337444088922144) (lf 13288128548) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 141304224719085)) (node (node (lf 14698127515) (lf 1008892084881096732) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810909) (lf 1062972122370768988) (lf 68723570810909) (lf 68723570810909)) (node (lf 1621361843598311524) (lf 909828284765143096) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3375389))) (node (node (node (lf 13355835527) (lf 3359067) (lf 13355835527) (lf 13355835527)) (node (lf 1324114368157466630) (lf 927841584434233398) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 63227757764691) (lf 1062926485121630220) (lf 63227757764691) (lf 63227757764691)) (node (lf 1990771) (lf 134153975529546) (lf 1990771) (lf 1990771))) (node (node (lf 9731956871) (lf 11544059948) (lf 9731956871) (lf 9731956871)) (node (lf 15973269646) (lf 1004411577950584844) (lf 15973269646) (lf 15973269646)) (node (lf 8191345281055680184474) (lf 108861583835156) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 13872528070710259515448)) (node (node (lf 3691192343) (lf 131951059927056) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 1004418177973239864) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876163) (lf 1099005860212703268) (lf 1876163) (lf 1876163)) (lf 2105591)) (node (node (lf 85837127537679366701088780) (lf 8855247897879028072492) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11953940565910645915652) (lf 8117233999950018412552) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 8707773031077955321912) (lf 1925227) (lf 1925227)) (lf 3309863)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 270351) (lf 1008900880974118956) (lf 270351) (lf 270351)) (node (lf 15637995657) (lf 115457848393736) (lf 15637995657) (lf 15637995657)) (node (lf 68727060930605) (lf 1098989367538040892) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10268844169) (lf 3309929) (lf 10268844169) (lf 10268844169)) (node (lf 10994736873683535806474) (lf 131955757547606) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 64327135158341) (lf 134149814779916) (lf 64327135158341) (lf 64327135158341)) (lf 68727597867093)) (node (node (lf 1204243) (lf 15033983072) (lf 1204243) (lf 1204243)) (node (lf 133603213598867) (lf 1004423673115541524) (lf 133603213598867) (lf 133603213598867)) (node (lf 8389369941) (lf 828760191729549348) (lf 8389369941) (lf 8389369941)) (lf 8389615731)) (node (node (lf 10330428900450345598984) (lf 131951596797976) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12416639129) (lf 1062972120760156228) (lf 12416639129) (lf 12416639129)) (node (lf 6778560549) (lf 115460130095146) (lf 6778560549) (lf 6778560549)) (lf 17249018097))) (node (node (node (lf 872488965) (lf 3293511) (lf 872488965) (lf 872488965)) (node (lf 999887088542466190) (lf 117659824472116) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1053962173196812426) (lf 8707529812508821061644) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135039063399366828) (lf 8117477227315245695044) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 13624500363) (lf 3539321) (lf 13624500363) (lf 13624500363)) (node (lf 24741897609229) (lf 1135030259721961556) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134423) (lf 7748380189865518874644) (lf 14430134423) (lf 14430134423)) (lf 139104933028021)) (node (node (lf 1220629) (lf 702640712344371216) (lf 1220629) (lf 1220629)) (node (lf 64324987412501) (lf 134155384815652) (lf 64324987412501) (lf 64324987412501)) (node (lf 778331) (lf 491556) (lf 778331) (lf 778331)) (lf 68727732084845)) (node (node (lf 6789122479188201341064) (lf 8264952078723155656732) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 137451504287914) (lf 14966997074) (lf 137451504287914) (lf 137451504287914)) (node (lf 16040911047) (lf 7453376416366379712562) (lf 16040911047) (lf 16040911047)) (lf 3326217))) (node (node (node (lf 882786900221427845) (lf 3162451) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 352291) (lf 9298140896832749518900) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 7231952416195958210572) (lf 1695823) (lf 1695823)) (node (lf 7584211049) (lf 111063962566726) (lf 7584211049) (lf 7584211049))) (node (node (lf 6346382602072256233604) (lf 774698305241579536) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15839109290) (lf 14966390792) (lf 15839109290) (lf 15839109290)) (node (lf 67626072629275) (lf 909808493555843092) (lf 67626072629275) (lf 67626072629275)) (lf 16712130743)) (node (node (lf 99516339658901) (lf 810727103401459728) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702322573461) (lf 122607492366386) (lf 134702322573461) (lf 134702322573461)) (node (lf 843877) (lf 1062960569982205988) (lf 843877) (lf 843877)) (lf 9445872513900345131228)) (node (node (lf 14698111115) (lf 8265123215508996046876) (lf 14698111115) (lf 14698111115)) (node (lf 11658900734476825231388) (lf 6789032397843495747592) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 16175145191) (lf 1044936275599523896) (lf 16175145191) (lf 16175145191)) (lf 3440927))) (node (node (node (lf 7305658333200028598407) (lf 3539291) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1892519) (lf 123157785346106) (lf 1892519) (lf 1892519)) (node (lf 102157552558725185994768402) (lf 7748515293456293724172) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8255332435) (lf 129756465823826) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892706443) (lf 13087703092) (lf 13892706443) (lf 13892706443)) (node (lf 20402012204) (lf 1004418175020449804) (lf 20402012204) (lf 20402012204)) (node (lf 1810525) (lf 120956211920916) (lf 1810525) (lf 1810525)) (lf 136905775554793)) (node (node (lf 10268893319) (lf 85772107743256) (lf 10268893319) (lf 10268893319)) (node (lf 135802102669491) (lf 122608700391484) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990891) (lf 107763280150566) (lf 1990891) (lf 1990891)) (lf 2056431)) (node (node (lf 85837127663781805736230924) (lf 819749695819005996) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 56630687948871) (lf 9127100424) (lf 56630687948871) (lf 56630687948871)) (node (lf 7181262891) (lf 129754720993336) (lf 7181262891) (lf 7181262891)) (lf 3326251)))) (node (node (node (node (lf 1335429) (lf 3178813) (lf 1335429) (lf 1335429)) (node (lf 188431) (lf 8265123224305089069100) (lf 188431) (lf 188431)) (node (lf 127556637982856) (lf 134149546344456) (lf 127556637982856) (lf 127556637982856)) (node (lf 139104396091627) (lf 15838576700) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2885787659) (lf 3441009) (lf 2885787659) (lf 2885787659)) (node (lf 15772000427) (lf 136354072559706) (lf 15772000427) (lf 15772000427)) (node (lf 51132995510293) (lf 9003001976861882023948) (lf 51132995510293) (lf 51132995510293)) (lf 66528305913909)) (node (node (lf 3422773267) (lf 16644595832) (lf 3422773267) (lf 3422773267)) (node (lf 8929061900174174208146) (lf 122607492284452) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 139103322218715) (lf 990889780730806308) (lf 139103322218715) (lf 139103322218715)) (lf 8255135803)) (node (node (lf 10268893333) (lf 981868287690965016) (lf 10268893333) (lf 10268893333)) (node (lf 16711622809) (lf 14966898758) (lf 16711622809) (lf 16711622809)) (node (lf 16443613413) (lf 134151828045866) (lf 16443613413) (lf 16443613413)) (lf 3162371))) (node (node (node (lf 1409392645) (lf 3260747) (lf 1409392645) (lf 1409392645)) (node (lf 6509830173) (lf 136351522422836) (lf 6509830173) (lf 6509830173)) (node (lf 5033730061) (lf 76969840771084) (lf 5033730061) (lf 5033730061)) (node (lf 7584211023) (lf 120959433146436) (lf 7584211023) (lf 7584211023))) (node (node (lf 24740957921293) (lf 3391869) (lf 24740957921293) (lf 24740957921293)) (node (lf 3020201997) (lf 122606687084582) (lf 3020201997) (lf 3020201997)) (node (lf 9076798001593970114710) (lf 801722101559345172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9298276040563618513076)) (node (node (lf 46731190542357) (lf 6641602564839673528336) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638464533) (lf 122606687060006) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827035) (lf 134148203708452) (lf 1827035) (lf 1827035)) (lf 68727329235005)) (node (node (lf 3959660571) (lf 8855256896282189807644) (lf 3959660571) (lf 3959660571)) (node (lf 33539064504365) (lf 15571083368) (lf 33539064504365) (lf 33539064504365)) (node (lf 15503777959) (lf 8560199075189475590194) (lf 15503777959) (lf 15503777959)) (lf 3277077))) (node (node (node (lf 2617319431) (lf 3342675) (lf 2617319431) (lf 2617319431)) (node (lf 1466531) (lf 102266795671606) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339913230) (lf 7748461250260765179916) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507192107241) (lf 129755660517446) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 774704907278172292) (lf 13087408144) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 15839109260) (lf 1099000913752653832) (lf 15839109260) (lf 15839109260)) (node (lf 138003542139091) (lf 1062930883168141332) (lf 138003542139091) (lf 138003542139091)) (lf 16577781943)) (node (node (lf 702645114753925252) (lf 9297969740255699828752) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1098979476296319124) (lf 11946156082) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 843843) (lf 15838576676) (lf 843843) (lf 843843)) (lf 1139548161054703836)) (node (node (lf 15944730714125) (lf 9150666010240467468316) (lf 15944730714125) (lf 15944730714125)) (node (lf 581699) (lf 8117197971152999383048) (lf 581699) (lf 581699)) (node (lf 16175145189) (lf 107764488110136) (lf 16175145189) (lf 16175145189)) (lf 3195173))) (node (node (node (lf 9739988966106397196292) (lf 3440993) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503646887) (lf 8043708259921224646714) (lf 15503646887) (lf 15503646887)) (node (lf 133605361377491) (lf 9002893890470824935436) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846332147) (lf 134155183489116) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187857) (lf 12483584058) (lf 1187857) (lf 1187857)) (node (lf 32439284441139) (lf 1099000914021089292) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332555816989) (lf 8117513229723985657876) (lf 53332555816989) (lf 53332555816989)) (lf 16712130745)) (node (node (lf 12282159239) (lf 6862963498122637312024) (lf 12282159239) (lf 12282159239)) (node (lf 135801968418983) (lf 1826876) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990819) (lf 111061815083046) (lf 1990819) (lf 1990819)) (lf 1958111)) (node (node (lf 88521223348365) (lf 8855256905078282829868) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736546106338197510) (lf 8707628889501600137224) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726059) (lf 9003002001051137835064) (lf 15906726059) (lf 15906726059)) (lf 3244337))))) (node (node (node (node (node (lf 90117) (lf 3277107) (lf 90117) (lf 90117)) (node (lf 8117288054694580748428) (lf 117659287601196) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13893165191) (lf 990866690986704904) (lf 13893165191) (lf 13893165191)) (node (lf 15772246187) (lf 1062957271447273532) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731907719) (lf 3162467) (lf 9731907719) (lf 9731907719)) (node (lf 12349390984) (lf 138552290541646) (lf 12349390984) (lf 12349390984)) (node (lf 981902380672499858) (lf 8117477196528920117260) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315731) (lf 9003056058540317540434) (lf 16846315731) (lf 16846315731))) (node (node (lf 79724190736521) (lf 688195) (lf 79724190736521) (lf 79724190736521)) (node (lf 133602945179827) (lf 122605479100436) (lf 133602945179827) (lf 133602945179827)) (node (lf 6241869853) (lf 9003001981259928535060) (lf 6241869853) (lf 6241869853)) (lf 136905641238713)) (node (node (lf 13745439023113) (lf 8855247886883911794712) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515577) (lf 1004411581708681284) (lf 1515577) (lf 1515577)) (node (lf 7047258181) (lf 9002956955159259398182) (lf 7047258181) (lf 7047258181)) (lf 8658067553))) (node (node (node (lf 1204363) (lf 3195205) (lf 1204363) (lf 1204363)) (node (lf 1826977) (lf 9150666019036560490540) (lf 1826977) (lf 1826977)) (node (lf 58829979607051) (lf 9003001974662858768392) (lf 58829979607051) (lf 58829979607051)) (node (lf 139104396091565) (lf 1062970465587003452) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10403029131) (lf 3277173) (lf 10403029131) (lf 10403029131)) (node (lf 8633913990596238000266) (lf 136355548954736) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1761367) (lf 9932406804) (lf 1761367) (lf 1761367)) (lf 112434528969722038816768052)) (node (node (lf 14161191059) (lf 6641512492847125954576) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579221) (lf 122609103093796) (lf 31339638579221) (lf 31339638579221)) (node (lf 123160135155868) (lf 12348489764) (lf 123160135155868) (lf 123160135155868)) (lf 16846315739)) (node (node (lf 10805780629) (lf 94568469331996) (lf 10805780629) (lf 10805780629)) (node (lf 67623924949019) (lf 13556768842) (lf 67623924949019) (lf 67623924949019)) (node (lf 7986815079) (lf 909824986230259762) (lf 7986815079) (lf 7986815079)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 3490125) (lf 4630814725) (lf 4630814725)) (node (lf 10805813393) (lf 1008905279020630068) (lf 10805813393) (lf 10805813393)) (node (lf 6241689613) (lf 93467883945996) (lf 6241689613) (lf 6241689613)) (node (lf 16040943823) (lf 8560235113882099269700) (lf 16040943823) (lf 16040943823))) (node (node (lf 86321394720907) (lf 3359103) (lf 86321394720907) (lf 86321394720907)) (node (lf 33538124849165) (lf 1004393985495842824) (lf 33538124849165) (lf 33538124849165)) (node (lf 1843353) (lf 828743699323617300) (lf 1843353) (lf 1843353)) (lf 2023543)) (node (node (lf 83418980732527781374738436) (lf 8043555114444149587984) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 64325524299797) (lf 1004418176765280294) (lf 64325524299797) (lf 64325524299797)) (node (lf 1585320401457348640) (lf 1044942872669356068) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 139105067245805)) (node (node (lf 10537361555) (lf 136349911810076) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 1004423677276291154) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282196226605860044900) (lf 134152364916786) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3424537))) (node (node (node (lf 11208302727) (lf 3424599) (lf 11208302727) (lf 11208302727)) (node (lf 88255274414894044026257412) (lf 131953610063926) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8781650092016033906830) (lf 882782497342455820) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663541484) (lf 120959835799626) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5301723147) (lf 10469531676) (lf 5301723147) (lf 5301723147)) (node (lf 11409866894) (lf 1004403881369075724) (lf 11409866894) (lf 11409866894)) (node (lf 120410684874907) (lf 8560172037099036901396) (lf 120410684874907) (lf 120410684874907)) (lf 70926621122665)) (node (node (lf 1237015) (lf 117657408552976) (lf 1237015) (lf 1237015)) (node (lf 31339772796967) (lf 1004411580903374904) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892581) (lf 1062970465587003428) (lf 1892581) (lf 1892581)) (lf 974959)) (node (node (lf 51129237020685) (lf 7896017206044386557996) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663171) (lf 7231790284410349322248) (lf 1663171) (lf 1663171)) (node (lf 16712081641) (lf 108863999754296) (lf 16712081641) (lf 16712081641)) (lf 3162407)))) (node (node (node (node (lf 155655) (lf 3506485) (lf 155655) (lf 155655)) (node (lf 990879889489035404) (lf 136350985551916) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1630405) (lf 9002893888271801679880) (lf 1630405) (lf 1630405)) (node (lf 7584194667) (lf 13556596796) (lf 7584194667) (lf 7584194667))) (node (node (lf 9731907717) (lf 3342691) (lf 9731907717) (lf 9731907717)) (node (lf 127555698213000) (lf 16107044948) (lf 127555698213000) (lf 127555698213000)) (node (lf 51132995625029) (lf 120955675049996) (lf 51132995625029) (lf 51132995625029)) (lf 2007157)) (node (node (lf 79724123619464) (lf 14631067738) (lf 79724123619464) (lf 79724123619464)) (node (lf 102816619585683) (lf 9932890132) (lf 102816619585683) (lf 102816619585683)) (node (lf 8389402717) (lf 93462515236900) (lf 8389402717) (lf 8389402717)) (lf 16712016057)) (node (node (lf 10330320810210796666888) (lf 10201235480) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 66524279119897) (lf 14966882372) (lf 66524279119897) (lf 66524279119897)) (node (lf 7315693605) (lf 1062942977796046890) (lf 7315693605) (lf 7315693605)) (lf 17249050873))) (node (node (node (lf 1597587) (lf 3162439) (lf 1597587) (lf 1597587)) (node (lf 1237135) (lf 9297996781644673400884) (lf 1237135) (lf 1237135)) (node (lf 1053962173398212802) (lf 7231790286609372577804) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1080994218402152620) (lf 108864805060676) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13624270987) (lf 3424633) (lf 13624270987) (lf 13624270987)) (node (lf 3020251149) (lf 1008919572671791182) (lf 3020251149) (lf 3020251149)) (node (lf 12618104422856248573974) (lf 1098959680723779604) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 136905641320629)) (node (node (lf 14161240211) (lf 6641530507245635469328) (lf 14161240211) (lf 14161240211)) (node (lf 64325524299827) (lf 122609640030244) (lf 64325524299827) (lf 64325524299827)) (node (lf 138553499295900) (lf 107756703416356) (lf 138553499295900) (lf 138553499295900)) (lf 16846119099)) (node (node (lf 101715631349897) (lf 6715425576528734748700) (lf 101715631349897) (lf 101715631349897)) (node (lf 102816351084699) (lf 1062972121162809418) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040927463) (lf 1062947375842558002) (lf 16040927463) (lf 16040927463)) (lf 3211529))) (node (node (node (lf 10000375941) (lf 3457359) (lf 10000375941) (lf 10000375941)) (node (lf 1008894837687255184) (lf 8855401024664405458996) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1495245658788495372) (lf 801717703512834060) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 1958095) (lf 9003002007648207601732) (lf 1958095) (lf 1958095))) (node (node (lf 95117487743109) (lf 3473791) (lf 95117487743109) (lf 95117487743109)) (node (lf 90673421238057828838834188) (lf 1004411577682149384) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51133398278219) (lf 8117396136133673811988) (lf 51133398278219) (lf 51133398278219)) (lf 16712130803)) (node (node (lf 99516071190675) (lf 6862999522521609830416) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593222676) (lf 1004411579963850794) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 17248821469) (lf 990900775847247908) (lf 17248821469) (lf 17248821469)) (lf 141304224719069)) (node (node (lf 12550627475) (lf 1080949679992766492) (lf 12550627475) (lf 12550627475)) (node (lf 68723570745373) (lf 1099000919389798492) (lf 68723570745373) (lf 68723570745373)) (node (lf 1621361844068098150) (lf 12348522552) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3391773))) (node (node (node (lf 11208417415) (lf 3391835) (lf 11208417415) (lf 11208417415)) (node (lf 10847144912192639614982) (lf 8855401025763917086774) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 63228026200147) (lf 1098955282677465100) (lf 63228026200147) (lf 63228026200147)) (node (lf 8255348851) (lf 8707854105766852788298) (lf 8255348851) (lf 8255348851))) (node (node (lf 1187983) (lf 11543273516) (lf 1187983) (lf 1187983)) (node (lf 130853293572238) (lf 1004413776973873164) (lf 130853293572238) (lf 130853293572238)) (node (lf 9224371956933029675162) (lf 111060607123476) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 13872496543863466164280)) (node (node (lf 5838675991) (lf 136349106503696) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730988573316399126) (lf 1004423675531460664) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1876131) (lf 97867675353126) (lf 1876131) (lf 1876131)) (lf 2105583)) (node (node (lf 85837127663781805736280084) (lf 9297969755648862617644) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15369543813) (lf 9002677715489687502856) (lf 15369543813) (lf 15369543813)) (node (lf 7315742795) (lf 115461069619256) (lf 7315742795) (lf 7315742795)) (lf 3162411)))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 1106053) (lf 1106053)) (node (lf 221207) (lf 1116987273641623596) (lf 221207) (lf 221207)) (node (lf 1908933) (lf 120955406614536) (lf 1908933) (lf 1908933)) (node (lf 7584194605) (lf 14093533244) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187977) (lf 3342697) (lf 1187977) (lf 1187977)) (node (lf 90068884532266470469812234) (lf 136353804124246) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 46734814781461) (lf 8117513225325939146764) (lf 46734814781461) (lf 46734814781461)) (lf 68727597867061)) (node (node (lf 1812111379) (lf 16107462768) (lf 1812111379) (lf 1812111379)) (node (lf 6863008549520194945170) (lf 1062972117538930708) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6241820701) (lf 97860561813540) (lf 6241820701) (lf 6241820701)) (lf 8389615723)) (node (node (lf 10330428900450345582600) (lf 136349643374616) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16711622839) (lf 1099000917779185732) (lf 16711622839) (lf 16711622839)) (node (lf 15906709733) (lf 120957688315946) (lf 15906709733) (lf 15906709733)) (lf 17249018081))) (node (node (node (lf 1409359877) (lf 3342663) (lf 1409359877) (lf 1409359877)) (node (lf 1318945) (lf 119858847760436) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 9002677717688710758412) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 8560199085085080240196) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59927477723179) (lf 1135039055815114836) (lf 59927477723179) (lf 59927477723179)) (node (lf 16577650887) (lf 9002758786880050085908) (lf 16577650887) (lf 16577650887)) (lf 136905641205941)) (node (node (lf 15944596496403) (lf 8264843985735028801552) (lf 15944596496403) (lf 15944596496403)) (node (lf 33538930286629) (lf 1004396186532397094) (lf 33538930286629) (lf 33538930286629)) (node (lf 778327) (lf 120952453562404) (lf 778327) (lf 778327)) (lf 70926889492541)) (node (node (lf 1269787) (lf 8855247889082935050268) (lf 1269787) (lf 1269787)) (node (lf 137451504287898) (lf 14764728412) (lf 137451504287898) (lf 137451504287898)) (node (lf 16040911015) (lf 108863597101106) (lf 16040911015) (lf 16040911015)) (lf 3244301))) (node (node (node (lf 1105927) (lf 3195219) (lf 1105927) (lf 1105927)) (node (lf 417827) (lf 8855446060660679245876) (lf 417827) (lf 417827)) (node (lf 61028197556295) (lf 7305739392490930634764) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584194665) (lf 115462009143366) (lf 7584194665) (lf 7584194665))) (node (node (lf 702640716170477700) (lf 9663963152) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 129753983303820) (lf 1004418174752014344) (lf 129753983303820) (lf 129753983303820)) (node (lf 104576584825608357357961242) (lf 9932603412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16577880279)) (node (node (lf 99516071190661) (lf 8043591143241168617488) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025301) (lf 1004410480989077554) (lf 134702591025301) (lf 134702591025301)) (node (lf 942181) (lf 14093533220) (lf 942181) (lf 942181)) (lf 1153060609606975724)) (node (node (lf 14698373275) (lf 9298140883638609985564) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 630578718649188360) (lf 516155) (lf 516155)) (node (lf 16712016103) (lf 1062950674377441336) (lf 16712016103) (lf 16712016103)) (lf 3490079))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 12282290311) (lf 131953878499386) (lf 12282290311) (lf 12282290311)) (node (lf 102158438002440724053245970) (lf 8117450174931155845132) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255332403) (lf 134154512400466) (lf 8255332403) (lf 8255332403))) (node (node (lf 1171591) (lf 981883680853491747) (lf 1171591) (lf 1171591)) (node (lf 167133283975184) (lf 1004423672578670604) (lf 167133283975184) (lf 167133283975184)) (node (lf 53332555817045) (lf 127553281785876) (lf 53332555817045) (lf 53332555817045)) (lf 16712130805)) (node (node (lf 12282175639) (lf 8264843990133075312664) (lf 12282175639) (lf 12282175639)) (node (lf 101717107859607) (lf 122608834625596) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925315) (lf 7748515307749944885286) (lf 1925315) (lf 1925315)) (lf 2056415)) (node (node (lf 86322065875085) (lf 7896026213243641315372) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834057990151) (lf 990866690986508296) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040960235) (lf 134152767569976) (lf 16040960235) (lf 16040960235)) (lf 3391789)))) (node (node (node (node (lf 1597573) (lf 3277117) (lf 1597573) (lf 1597573)) (node (lf 86441664369572614215221262) (lf 9298140892434703007788) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663051) (lf 8117513223126915891208) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 16375513148) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5033271307) (lf 3457393) (lf 5033271307) (lf 5033271307)) (node (lf 102815948431499) (lf 138553095848026) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327672045589) (lf 801722100888141844) (lf 64327672045589) (lf 64327672045589)) (lf 68727329169461)) (node (node (lf 5570453523) (lf 16912769148) (lf 5570453523) (lf 5570453523)) (node (lf 8929061901273685835922) (lf 122607894986788) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709890977949) (lf 1044932977064558628) (lf 123709890977949) (lf 123709890977949)) (lf 16980599027)) (node (node (lf 101715094462601) (lf 1008889885857841176) (lf 101715094462601) (lf 101715094462601)) (node (lf 1116994424628740248) (lf 1004418178912763974) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15906676933) (lf 828760191998033970) (lf 15906676933) (lf 15906676933)) (lf 3187075))) (node (node (node (lf 2483134469) (lf 3342667) (lf 2483134469) (lf 2483134469)) (node (lf 2214797329) (lf 138550545711156) (lf 2214797329) (lf 2214797329)) (node (lf 7315628107) (lf 9395535884) (lf 7315628107) (lf 7315628107)) (node (lf 16175194347) (lf 127556503011396) (lf 16175194347) (lf 16175194347))) (node (node (lf 1946296333) (lf 3416479) (lf 1946296333) (lf 1946296333)) (node (lf 7315234853) (lf 122608834625599) (lf 7315234853) (lf 7315234853)) (node (lf 1843415) (lf 7231925398996240449556) (lf 1843415) (lf 1843415)) (lf 1135043461982863540)) (node (node (lf 29138736029701) (lf 6715389541134645952528) (lf 29138736029701) (lf 29138736029701)) (node (lf 64325255864357) (lf 1004410480183771174) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827031) (lf 909834881834975268) (lf 1827031) (lf 1827031)) (lf 114852675792889672658419804)) (node (node (lf 6107144219) (lf 102265050841116) (lf 6107144219) (lf 6107144219)) (node (lf 33539064504349) (lf 15838576735) (lf 33539064504349) (lf 33539064504349)) (node (lf 9076870068535266164902) (lf 115460666966066) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293461))) (node (node (node (lf 4764803079) (lf 3391829) (lf 4764803079) (lf 4764803079)) (node (lf 10773132750418740527108) (lf 113261912113206) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 113813078204559) (lf 8117396131735627300876) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419347177) (lf 134153707094086) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 774704907479523460) (lf 10939990040) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11476983951) (lf 1004384090159480844) (lf 11476983951) (lf 11476983951)) (node (lf 121510733439131) (lf 1098959680723976212) (lf 121510733439131) (lf 121510733439131)) (lf 16577650871)) (node (node (lf 810733705035423890) (lf 100065222246416) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1098979476296319124) (lf 14966734898) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 843811) (lf 16375513124) (lf 843811) (lf 843811)) (lf 1153060609204256988)) (node (node (lf 33537051025429) (lf 6715425585324827770924) (lf 33537051025429) (lf 33537051025429)) (node (lf 614467) (lf 8559919828922833928200) (lf 614467) (lf 614467)) (node (lf 16712016101) (lf 7748515317645549535288) (lf 16712016101) (lf 16712016101)) (lf 3227941))) (node (node (node (lf 1188959098322862084) (lf 3473761) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416508041) (lf 13825114190) (lf 12416508041) (lf 12416508041)) (node (lf 120410953375891) (lf 108861046964236) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662547) (lf 129757942218856) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973577) (lf 13087752250) (lf 1140973577) (lf 1140973577)) (node (lf 92487031301390908245950482) (lf 122605478903828) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6241869909) (lf 8560235087493820203028) (lf 6241869909) (lf 6241869909)) (lf 141303956283625)) (node (node (lf 14429642887) (lf 94568200896536) (lf 14429642887) (lf 14429642887)) (node (lf 1107986675685277862) (lf 122609640030268) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 8929278100447367282850) (lf 120957419880486) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 1153058960071049438)) (node (node (lf 121506840682645) (lf 9297978762848117375020) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027736550504384708614) (lf 97865662087176) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943819) (lf 909834881834975292) (lf 16040943819) (lf 16040943819)) (lf 3326257))))) (node (node (node (node (node (lf 155653) (lf 3309875) (lf 155653) (lf 155653)) (node (lf 990879889489084564) (lf 119858310889516) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15503909063) (lf 107761266884616) (lf 15503909063) (lf 15503909063)) (node (lf 9224444023324234301610) (lf 1098986069003108412) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731907719) (lf 3195235) (lf 9731907719) (lf 9731907719)) (node (lf 15570763942) (lf 14362001492) (lf 15570763942) (lf 15570763942)) (node (lf 1089988771729391762) (lf 8560199054298754662412) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315699) (lf 9003074085033454960744) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520417976457) (lf 1597524) (lf 88520417976457) (lf 88520417976457)) (node (lf 102816485367955) (lf 1004410478975811604) (lf 102816485367955) (lf 102816485367955)) (node (lf 6510321749) (lf 9003056024455457079316) (lf 6510321749) (lf 6510321749)) (lf 16712114361)) (node (node (lf 31337759301641) (lf 100065759117336) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772813337) (lf 1004413780731969604) (lf 31339772813337) (lf 31339772813337)) (node (lf 7047258149) (lf 97867943788586) (lf 7047258149) (lf 7047258149)) (lf 8658034801))) (node (node (node (lf 1335435) (lf 3260741) (lf 1335435) (lf 1335435)) (node (lf 1269911) (lf 9298276000423524368428) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 8707908112678497615880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104127590573) (lf 1098999263142838332) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476770955) (lf 3309941) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 138554572243056) (lf 1417261) (lf 1417261)) (node (lf 65426781003847) (lf 945837291111481364) (lf 65426781003847) (lf 65426781003847)) (lf 112434676543674628493180980)) (node (node (lf 12013723795) (lf 83572547584016) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864371) (lf 516132) (lf 64325255864371) (lf 64325255864371)) (node (lf 1135030266232520860) (lf 945857082320945188) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 16846315707)) (node (node (lf 101715094446217) (lf 774704903452196892) (lf 101715094446217) (lf 101715094446217)) (node (lf 67623924883483) (lf 14966931530) (lf 67623924883483) (lf 67623924883483)) (node (lf 7047274567) (lf 11945869362) (lf 7047274567) (lf 7047274567)) (lf 3293443))) (node (node (node (lf 9463472261) (lf 3359055) (lf 9463472261) (lf 9463472261)) (node (lf 15100813469) (lf 1080962874132299828) (lf 15100813469) (lf 15100813469)) (node (lf 7315431437) (lf 8560054939110678544396) (lf 7315431437) (lf 7315431437)) (node (lf 1958123) (lf 8707809066472044118084) (lf 1958123) (lf 1958123))) (node (node (lf 95117487743115) (lf 3383707) (lf 95117487743115) (lf 95117487743115)) (node (lf 59927477723173) (lf 1004400582565707784) (lf 59927477723173) (lf 59927477723173)) (node (lf 2039961) (lf 7231952420594004721684) (lf 2039961) (lf 2039961)) (lf 8121147479)) (node (node (lf 83418980840614172431630340) (lf 8264916043329066860560) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 1004423674323501094) (lf 64324987297813) (lf 64324987297813)) (node (lf 12987084341976450695200) (lf 1062957271447273508) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 139105067245789)) (node (node (lf 10537361547) (lf 138548935098396) (lf 10537361547) (lf 10537361547)) (node (lf 33538661785629) (lf 1062972121699680338) (lf 33538661785629) (lf 33538661785629)) (node (lf 13282196226605860044900) (lf 882806686598266936) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3473689))) (node (node (node (lf 13355786375) (lf 3473751) (lf 13355786375) (lf 13355786375)) (node (lf 1368103) (lf 136351656640566) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 909804095509331980) (lf 1728595) (lf 1728595)) (node (lf 140753663541480) (lf 127556905664586) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5301723143) (lf 13087506460) (lf 5301723143) (lf 5301723143)) (node (lf 15973302438) (lf 122604942229516) (lf 15973302438) (lf 15973302438)) (node (lf 138003407790235) (lf 8707745989688981749780) (lf 138003407790235) (lf 138003407790235)) (lf 66528306077753)) (node (node (lf 1677910035) (lf 119856431841296) (lf 1677910035) (lf 1677910035)) (node (lf 93696104730989123407855654) (lf 12348809272) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1925349) (lf 1098999263142838308) (lf 1925349) (lf 1925349)) (lf 115457138689183988937637950)) (node (node (lf 51131384569877) (lf 8043591158634331406380) (lf 51131384569877) (lf 51131384569877)) (node (lf 1728707) (lf 81372987424776) (lf 1728707) (lf 1728707)) (node (lf 1974505) (lf 111063023042616) (lf 1974505) (lf 1974505)) (lf 3211559)))) (node (node (node (node (lf 286727) (lf 3359031) (lf 286727) (lf 286727)) (node (lf 270363) (lf 138550008840236) (lf 270363) (lf 270363)) (node (lf 1908935) (lf 111059801817096) (lf 1908935) (lf 1908935)) (node (lf 7584194661) (lf 990902974870536252) (lf 7584194661) (lf 7584194661))) (node (node (lf 10268778629) (lf 3178857) (lf 10268778629) (lf 10268778629)) (node (lf 15570763912) (lf 16643981396) (lf 15570763912) (lf 15570763912)) (node (lf 64327672045651) (lf 127552744914956) (lf 64327672045651) (lf 64327672045651)) (lf 68727597867123)) (node (node (lf 87970662170764) (lf 14631329882) (lf 87970662170764) (lf 87970662170764)) (node (lf 133603213631667) (lf 14966489108) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510321693) (lf 11408850980) (lf 6510321693) (lf 6510321693)) (lf 9445854497302812360888)) (node (node (lf 10330428900450345598996) (lf 117657945423896) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12416639157) (lf 1004418178778546244) (lf 12416639157) (lf 12416639157)) (node (lf 7852564549) (lf 107763548586026) (lf 7852564549) (lf 7852564549)) (lf 17249050865))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1826967) (lf 113261777895476) (lf 1826967) (lf 1826967)) (node (lf 981897982089117834) (lf 81373255860236) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1135039063399415980) (lf 9002902928456405270596) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 11476885643) (lf 3449251) (lf 11476885643) (lf 11476885643)) (node (lf 7315234859) (lf 1008923970718318676) (lf 7315234859) (lf 7315234859)) (node (lf 14430134471) (lf 7231871355800711905300) (lf 14430134471) (lf 14430134471)) (lf 139104664576181)) (node (node (lf 14161436819) (lf 6715317483540607893520) (lf 14161436819) (lf 14161436819)) (node (lf 29140480991253) (lf 122610311200804) (lf 29140480991253) (lf 29140480991253)) (node (lf 1826911) (lf 108856349261860) (lf 1826911) (lf 1826911)) (lf 9298289549712696230074)) (node (node (lf 12416458905) (lf 98966515908636) (lf 12416458905) (lf 12416458905)) (node (lf 138001260109995) (lf 1099000918181838922) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577798375) (lf 1098976173398392882) (lf 16577798375) (lf 16577798375)) (lf 3227913))) (node (node (node (lf 13221601413) (lf 3490127) (lf 13221601413) (lf 13221601413)) (node (lf 303139) (lf 8265123228703135580212) (lf 303139) (lf 303139)) (node (lf 1495254456089526284) (lf 97865930522636) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 1974385) (lf 8707908145663846449220) (lf 1974385) (lf 1974385))) (node (node (lf 95118293082253) (lf 3506559) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125901) (lf 1004413776705437704) (lf 130303739125901) (lf 130303739125901)) (node (lf 67626206978123) (lf 9002839851673342902292) (lf 67626206978123) (lf 67626206978123)) (lf 16712130791)) (node (node (lf 99516339626131) (lf 98965710602256) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740181) (lf 11409285162) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101304993) (lf 13556596772) (lf 15101304993) (lf 15101304993)) (lf 141304224653533)) (node (node (lf 14698111123) (lf 1134992876326518812) (lf 14698111123) (lf 14698111123)) (node (lf 11658900734477227950124) (lf 5460866824533992112136) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1621361844068098148) (lf 945857082320977976) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3522845))) (node (node (node (lf 13355901063) (lf 3473755) (lf 13355901063) (lf 13355901063)) (node (lf 1499303) (lf 12482936890) (lf 1499303) (lf 1499303)) (node (lf 63227757748243) (lf 7453367388276404027404) (lf 63227757748243) (lf 63227757748243)) (node (lf 7852679251) (lf 120960372670546) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892722831) (lf 13087637548) (lf 13892722831) (lf 13892722831)) (node (lf 7583670289) (lf 9396019212) (lf 7583670289) (lf 7583670289)) (node (lf 9224371956933029609626) (lf 7748542319452104507412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 13872528070710259417144)) (node (node (lf 5838921751) (lf 138548129792016) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957927) (lf 1062972119954849848) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925351) (lf 891803990382575654) (lf 1925351) (lf 1925351)) (lf 2105567)) (node (node (lf 85837127663781805736280076) (lf 100067101294636) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125357547602052) (lf 74770817515528) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315742763) (lf 120958627840056) (lf 7315742763) (lf 7315742763)) (lf 3244331)))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1138821) (lf 1138821)) (node (lf 221199) (lf 1135001672419541036) (lf 221199) (lf 221199)) (node (lf 1613961) (lf 127552476479496) (lf 1613961) (lf 1613961)) (node (lf 8389500973) (lf 14764703804) (lf 8389500973) (lf 8389500973))) (node (node (lf 1253513) (lf 3244397) (lf 1253513) (lf 1253513)) (node (lf 12550774955) (lf 123159932829786) (lf 12550774955) (lf 12550774955)) (node (lf 64327135158293) (lf 9002956940865608237068) (lf 64327135158293) (lf 64327135158293)) (lf 66528306045013)) (node (node (lf 3422724115) (lf 16107724912) (lf 3422724115) (lf 3422724115)) (node (lf 8929061901273753084066) (lf 1099000914557960212) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 68725718556701) (lf 909824986230177828) (lf 68725718556701) (lf 68725718556701)) (lf 8389615707)) (node (node (lf 84122774184073) (lf 138548666662936) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622745) (lf 1004413780866187334) (lf 12416622745) (lf 12416622745)) (node (lf 16443580645) (lf 127554758180906) (lf 16443580645) (lf 16443580645)) (lf 17248952545))) (node (node (node (lf 2483101701) (lf 3162443) (lf 2483101701) (lf 2483101701)) (node (lf 2214830105) (lf 123157382692916) (lf 2214830105) (lf 2214830105)) (node (lf 6241738821) (lf 765688905285795852) (lf 6241738821) (lf 6241738821)) (node (lf 7584211051) (lf 8707773037675025088580) (lf 7584211051) (lf 7584211051))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 9298167939321234718810) (lf 59926403964941) (lf 59926403964941)) (node (lf 14430036119) (lf 93468420816916) (lf 14430036119) (lf 14430036119)) (lf 139104664461493)) (node (node (lf 46732801122323) (lf 9150287701274697891856) (lf 46732801122323) (lf 46732801122323)) (node (lf 33538930286613) (lf 1004400584578973734) (lf 33538930286613) (lf 33538930286613)) (node (lf 778319) (lf 127550328635428) (lf 778319) (lf 778319)) (lf 68727329366109)) (node (node (lf 1946378259) (lf 9297969746852769595420) (lf 1946378259) (lf 1946378259)) (node (lf 137451504222362) (lf 14967079004) (lf 137451504222362) (lf 137451504222362)) (node (lf 16577781959) (lf 8117459203021131530290) (lf 16577781959) (lf 16577781959)) (lf 3457297))) (node (node (node (lf 1006706695) (lf 3277139) (lf 1006706695) (lf 1006706695)) (node (lf 1368227) (lf 9298167918430513791028) (lf 1368227) (lf 1368227)) (node (lf 12322920488879339946054) (lf 7453313345080875483148) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8657969257) (lf 120959567364166) (lf 8657969257) (lf 8657969257))) (node (node (lf 774698310208405636) (lf 10939924496) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 129753983303820) (lf 1004423672310235144) (lf 129753983303820) (lf 129753983303820)) (node (lf 104576584825608357357895706) (lf 990873288056471572) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16577880247)) (node (node (lf 99516339626117) (lf 8264952072126085890064) (lf 99516339626117) (lf 99516339626117)) (node (lf 101167217918100) (lf 1004411580500721714) (lf 101167217918100) (lf 101167217918100)) (node (lf 876647) (lf 14764703780) (lf 876647) (lf 876647)) (lf 1153060609606975708)) (node (node (lf 8043618171440365453450) (lf 8855446047466539712540) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 7231754255613330292744) (lf 516151) (lf 516151)) (node (lf 16712016103) (lf 1098979471933276216) (lf 16712016103) (lf 16712016103)) (lf 3522847))) (node (node (node (lf 13745036271623) (lf 3375457) (lf 13745036271623) (lf 13745036271623)) (node (lf 15503646887) (lf 136351925076026) (lf 15503646887) (lf 15503646887)) (node (lf 102158438020455122562727954) (lf 8560172032700990390284) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7718199347) (lf 127558113624156) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706439) (lf 12215148598) (lf 13892706439) (lf 13892706439)) (node (lf 20402012176) (lf 1044957718492545036) (lf 20402012176) (lf 20402012176)) (node (lf 6510321755) (lf 129752305074196) (lf 6510321755) (lf 6510321755)) (lf 136905775554745)) (node (node (lf 12282159251) (lf 8855139800492854706200) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 122609103093820) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925283) (lf 9002893904764476096550) (lf 1925283) (lf 1925283)) (lf 2023663)) (node (node (lf 121506572230805) (lf 8043600165833586163756) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027736550504854511682) (lf 7453250292487068925960) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846266603) (lf 9002956965054864048184) (lf 16846266603) (lf 16846266603)) (lf 3178801)))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1138823) (lf 1138823)) (node (lf 1319067) (lf 8855446056262632734764) (lf 1319067) (lf 1319067)) (node (lf 6107553867) (lf 9002956938666584981512) (lf 6107553867) (lf 6107553867)) (node (lf 139104127639725) (lf 990907372917112892) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5033385995) (lf 3482023) (lf 5033385995) (lf 5033385995)) (node (lf 129205167038635) (lf 131956428636256) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327135043605) (lf 828743699055018004) (lf 64327135043605) (lf 64327135043605)) (lf 112434676557187077582389332)) (node (node (lf 10134659219) (lf 16913031292) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 14965768228) (lf 1482805) (lf 1482805)) (node (lf 139103053766813) (lf 1098976173398310948) (lf 139103053766813) (lf 139103053766813)) (lf 16980599019)) (node (node (lf 12416393367) (lf 1080947480969510936) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 1004423676470984774) (lf 1531963) (lf 1531963)) (node (lf 16443547845) (lf 101167015591986) (lf 16443547845) (lf 16443547845)) (lf 3195139))) (node (node (node (lf 4630618117) (lf 3375437) (lf 4630618117) (lf 4630618117)) (node (lf 6509830169) (lf 8855364995867386429492) (lf 6509830169) (lf 6509830169)) (node (lf 6241738765) (lf 1062926485121433612) (lf 6241738765) (lf 6241738765)) (node (lf 16175194343) (lf 129755526299716) (lf 16175194343) (lf 16175194343))) (node (node (lf 3020038157) (lf 3441021) (lf 3020038157) (lf 3020038157)) (node (lf 4094009357) (lf 1004379691844468744) (lf 4094009357) (lf 4094009357)) (node (lf 2040023) (lf 97866467393556) (lf 2040023) (lf 2040023)) (lf 1117027414004498612)) (node (node (lf 46732801155093) (lf 94567664025616) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864341) (lf 1004411579695415334) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827023) (lf 13153894436) (lf 1827023) (lf 1827023)) (lf 114852675792889672658288700)) (node (node (lf 3959644171) (lf 10469670940) (lf 3959644171) (lf 3959644171)) (node (lf 68723570860085) (lf 15839518828) (lf 68723570860085) (lf 68723570860085)) (node (lf 1908841) (lf 120958225186866) (lf 1908841) (lf 1908841)) (lf 3326229))) (node (node (node (lf 4765048839) (lf 3490133) (lf 4765048839) (lf 4765048839)) (node (lf 10773348927599370608674) (lf 12214501430) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1071978770998051014) (lf 8560117989505461846028) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1153054011731837160) (lf 8560280150977884684358) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1171471) (lf 13087473688) (lf 1171471) (lf 1171471)) (node (lf 16040419495) (lf 122604942032908) (lf 16040419495) (lf 16040419495)) (node (lf 138003542139083) (lf 107762072190996) (lf 138003542139083) (lf 138003542139083)) (lf 9150697582724241866934)) (node (node (lf 810731505810817156) (lf 102264245534736) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134152566751380) (lf 1099000916571226162) (lf 134152566751380) (lf 134152566751380)) (node (lf 942187) (lf 990907372917112868) (lf 942187) (lf 942187)) (lf 1056887)) (node (node (lf 18143888187405) (lf 6862999537914772619308) (lf 18143888187405) (lf 18143888187405)) (node (lf 680003) (lf 666607514057605128) (lf 680003) (lf 680003)) (node (lf 16712016101) (lf 8117450199120411656248) (lf 16712016101) (lf 16712016101)) (lf 3260709))) (node (node (node (lf 1188963496369373188) (lf 3490145) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15637880999) (lf 123159127523406) (lf 15637880999) (lf 15637880999)) (node (lf 133605092909203) (lf 7748524300655548481548) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662515) (lf 134155988795496) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140957193) (lf 13825761358) (lf 1140957193) (lf 1140957193)) (node (lf 92487031319405306755432466) (lf 1004393986301149204) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 68725718605909) (lf 9002956945263654748180) (lf 68725718605909) (lf 68725718605909)) (lf 17249018101)) (node (node (lf 14429905047) (lf 774702704428941336) (lf 14429905047) (lf 14429905047)) (node (lf 1107986675685277846) (lf 122610311200828) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1876069) (lf 127554489745446) (lf 1876069) (lf 1876069)) (lf 2105473)) (node (node (lf 121506840682637) (lf 102266124582956) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217821735768159698950) (lf 828737102253850632) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943787) (lf 13153894460) (lf 16040943787) (lf 16040943787)) (lf 3162419))))) (node (node (node (node (node (lf 286725) (lf 3326259) (lf 286725) (lf 286725)) (node (lf 990879889489084556) (lf 123156845821996) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14430036103) (lf 7748515291257270468616) (lf 14430036103) (lf 14430036103)) (node (lf 1941613) (lf 13288128572) (lf 1941613) (lf 1941613))) (node (node (lf 10268778631) (lf 3228003) (lf 10268778631) (lf 10268778631)) (node (lf 15570616456) (lf 14630469716) (lf 15570616456) (lf 15570616456)) (node (lf 1089990970752647314) (lf 8707773006888699510796) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 16309182643)) (node (node (lf 720655664502898824) (lf 14362632278) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133603213615283) (lf 1004411578487455764) (lf 133603213615283) (lf 133603213615283)) (node (lf 68725987057749) (lf 9003074038853966594068) (lf 68725987057749) (lf 68725987057749)) (lf 17249018089)) (node (node (lf 18143619751945) (lf 102264782405656) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524279136309) (lf 13153894463) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852630117) (lf 101166478721066) (lf 7852630117) (lf 7852630117)) (lf 8658034785))) (node (node (node (lf 1597579) (lf 3293509) (lf 1597579) (lf 1597579)) (node (lf 1269903) (lf 100067638165556) (lf 1269903) (lf 1269903)) (node (lf 129207314800843) (lf 666609713080860684) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063399416036) (lf 1099008059235991612) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624254603) (lf 3252619) (lf 13624254603) (lf 13624254603)) (node (lf 3020251173) (lf 138555109113976) (lf 3020251173) (lf 3020251173)) (node (lf 12617996332616565440534) (lf 990873288056274964) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 112434676557187076642734132)) (node (node (lf 14161207443) (lf 684626313834856464) (lf 14161207443) (lf 14161207443)) (node (lf 33538661834789) (lf 778276) (lf 33538661834789) (lf 33538661834789)) (node (lf 1135030266232520860) (lf 990893079265738788) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 16846250203)) (node (node (lf 10268876937) (lf 8043555121041219354652) (lf 10268876937) (lf 10268876937)) (node (lf 94905178124558541550665754) (lf 1004418179181199434) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047274535) (lf 990889780730888242) (lf 7047274535) (lf 7047274535)) (lf 3326211))) (node (node (node (lf 10000343173) (lf 3408207) (lf 10000343173) (lf 10000343173)) (node (lf 10805780625) (lf 1135006070466052148) (lf 10805780625) (lf 10805780625)) (node (lf 7315628045) (lf 8707628891700623392780) (lf 7315628045) (lf 7315628045)) (node (lf 16040911055) (lf 9002956971651933814852) (lf 16040911055) (lf 16040911055))) (node (node (lf 95118293049483) (lf 3408255) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926403915789) (lf 122604673794056) (lf 59926403915789) (lf 59926403915789)) (node (lf 136354475983000) (lf 101165002326036) (lf 136354475983000) (lf 136354475983000)) (lf 8121147447)) (node (node (lf 83418980840616371454885892) (lf 9150359758868735950864) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93091568025198314593337364) (lf 1062972118746890278) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12987084341976450695200) (lf 1098986069003108388) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 139105067180253)) (node (node (lf 12550643867) (lf 981870486714220572) (lf 12550643867) (lf 12550643867)) (node (lf 68723570810925) (lf 1099000918718709842) (lf 68723570810925) (lf 68723570810925)) (node (lf 1621357445551800420) (lf 891813885987225656) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3490073))) (node (node (node (lf 11208351879) (lf 3490135) (lf 11208351879) (lf 11208351879)) (node (lf 1324087979878400006) (lf 138550679928886) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 50033618231379) (lf 9395732492) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663525096) (lf 129755928952906) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 9731956875) (lf 11543085091) (lf 9731956875) (lf 9731956875)) (node (lf 15973302414) (lf 1004410478438940684) (lf 15973302414) (lf 15973302414)) (node (lf 9224371956933029675210) (lf 9002893894868871446548) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 13872528070710259515496)) (node (node (lf 1677910023) (lf 123154966773776) (lf 1677910023) (lf 1677910023)) (node (lf 93696104730989123407855638) (lf 14966784056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990885) (lf 1062977062656868388) (lf 1990885) (lf 1990885)) (lf 2105595)) (node (node (lf 51131384569869) (lf 8264952087519248678956) (lf 51131384569869) (lf 51131384569869)) (node (lf 1613893) (lf 7748299118475156291592) (lf 1613893) (lf 1613893)) (node (lf 2040041) (lf 8117477220718175928376) (lf 2040041) (lf 2040041)) (lf 3260711)))) (node (node (node (node (lf 155659) (lf 3424567) (lf 155659) (lf 155659)) (node (lf 270359) (lf 8265069181109560524844) (lf 270359) (lf 270359)) (node (lf 1630345) (lf 8707773004689676255240) (lf 1630345) (lf 1630345)) (node (lf 8389533805) (lf 1062960569982206012) (lf 8389533805) (lf 8389533805))) (node (node (lf 1122437) (lf 3211625) (lf 1122437) (lf 1122437)) (node (lf 1400875) (lf 16912449620) (lf 1400875) (lf 1400875)) (node (lf 51132995624981) (lf 129751768203276) (lf 51132995624981) (lf 51132995624981)) (lf 66528306159701)) (node (node (lf 87970662170760) (lf 15033720928) (lf 87970662170760) (lf 87970662170760)) (node (lf 133602945163411) (lf 1004418175557320724) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725987057693) (lf 1062942977795899428) (lf 68725987057693) (lf 68725987057693)) (lf 2056315)) (node (node (lf 10330428896601853558792) (lf 123155503644696) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 136901614297269) (lf 1004423676336767044) (lf 136901614297269) (lf 136901614297269)) (node (lf 7852564517) (lf 8560172049193664806954) (lf 7852564517) (lf 7852564517)) (lf 17249050849))) (node (node (node (lf 1089541) (lf 3227975) (lf 1089541) (lf 1089541)) (node (lf 1826959) (lf 12080283700) (lf 1826959) (lf 1826959)) (node (lf 1053955576127045770) (lf 7748299120674179547148) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1135037413930598572) (lf 111063828348996) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13624369291) (lf 3506553) (lf 13624369291) (lf 13624369291)) (node (lf 33538124898341) (lf 1008926169741606996) (lf 33538124898341) (lf 33538124898341)) (node (lf 16577650899) (lf 91269397528596) (lf 16577650899) (lf 16577650899)) (lf 139104933028069)) (node (node (lf 7748434236364146507923) (lf 85771570872336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 129757338239012) (lf 64324987412517) (lf 64324987412517)) (node (lf 794719) (lf 111055640952868) (lf 794719) (lf 794719)) (lf 2072701)) (node (node (lf 12416393353) (lf 810733700471226396) (lf 12416393353) (lf 12416393353)) (node (lf 102816283967642) (lf 14093639762) (lf 102816283967642) (lf 102816283967642)) (node (lf 15638257831) (lf 107764085456946) (lf 15638257831) (lf 15638257831)) (lf 3293449))) (node (node (node (lf 13221666949) (lf 3539279) (lf 13221666949) (lf 13221666949)) (node (lf 319523) (lf 8855419039062914973748) (lf 319523) (lf 319523)) (node (lf 1495254456089477132) (lf 828739301277106188) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 62129856946281) (lf 9003056050843736145988) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 95118293049477) (lf 3539327) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611226252) (lf 9127583752) (lf 11611226252) (lf 11611226252)) (node (lf 67626072694811) (lf 882786895388966932) (lf 67626072694811) (lf 67626072694811)) (lf 16712130775)) (node (node (lf 86321931657349) (lf 7600869285471334072336) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702591025331) (lf 1004403883919212594) (lf 134702591025331) (lf 134702591025331)) (node (lf 1153045214564941984) (lf 990902974870536228) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 139104664527069)) (node (node (lf 12550627467) (lf 8855401011470265925660) (lf 12550627467) (lf 12550627467)) (node (lf 95509714816837451367415836) (lf 630578717038575624) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16175145191) (lf 990893079265771576) (lf 16175145191) (lf 16175145191)) (lf 3359007))) (node (node (node (lf 13356032135) (lf 3490139) (lf 13356032135) (lf 13356032135)) (node (lf 1368199) (lf 117660227125306) (lf 1368199) (lf 1368199)) (node (lf 102158438020456222141603906) (lf 107761535320076) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679219) (lf 127557442535506) (lf 7852679219) (lf 7852679219))) (node (node (lf 1171595) (lf 12080930868) (lf 1171595) (lf 1171595)) (node (lf 20401455120) (lf 14966423564) (lf 20401455120) (lf 20401455120)) (node (lf 9224371956382669815962) (lf 115458653700116) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 13872528070710125199416)) (node (node (lf 10268893331) (lf 6346382606463792283672) (lf 10268893331) (lf 10268893331)) (node (lf 101717107957911) (lf 1099000916973879352) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990887) (lf 1098969576328626214) (lf 1990887) (lf 1990887)) (lf 2056439)) (node (node (lf 85837127663780156267462668) (lf 7600878308063751618604) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630279) (lf 882780298319003656) (lf 1630279) (lf 1630279)) (node (lf 8255266891) (lf 127555697705016) (lf 8255266891) (lf 8255266891)) (lf 3309867)))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 1204357) (lf 1204357)) (node (lf 516123) (lf 8265105209906579554348) (lf 516123) (lf 516123)) (node (lf 1908873) (lf 129751499767816) (lf 1908873) (lf 1908873)) (node (lf 110016824881924623630630956) (lf 15570108476) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 11611234443) (lf 131956025983066) (lf 11611234443) (lf 11611234443)) (node (lf 64327672045637) (lf 8707854071681992327180) (lf 64327672045637) (lf 64327672045637)) (lf 66528306044981)) (node (node (lf 5570207763) (lf 16644333688) (lf 5570207763) (lf 5570207763)) (node (lf 8929043885775664726162) (lf 122606686879780) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8389369885) (lf 11945787428) (lf 8389369885) (lf 8389369885)) (lf 8389615675)) (node (node (lf 101715094462613) (lf 927825091759816728) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622837) (lf 13288333382) (lf 16711622837) (lf 16711622837)) (node (lf 15638241477) (lf 129753781469226) (lf 15638241477) (lf 15638241477)) (lf 1157563659344281824))) (node (node (node (lf 4630585349) (lf 3244363) (lf 4630585349) (lf 4630585349)) (node (lf 2214830097) (lf 131953475846196) (lf 2214830097) (lf 2214830097)) (node (lf 7315480645) (lf 828739301008506892) (lf 7315480645) (lf 7315480645)) (node (lf 7584211047) (lf 115461874925636) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140957195) (lf 3375485) (lf 1140957195) (lf 1140957195)) (node (lf 4094009381) (lf 14965792804) (lf 4094009381) (lf 4094009381)) (node (lf 135804116066455) (lf 6789203541226405904404) (lf 135804116066455) (lf 135804116066455)) (lf 1135043461982863588)) (node (node (lf 29139004497941) (lf 9297861653864642740240) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325524332597) (lf 1004403883113906214) (lf 64325524332597) (lf 64325524332597)) (node (lf 1843423) (lf 129749620326436) (lf 1843423) (lf 1843423)) (lf 68727329366077)) (node (node (lf 1946378251) (lf 100066027552796) (lf 1946378251) (lf 1946378251)) (node (lf 1126002723126591642) (lf 15570108511) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16577781927) (lf 111062620389426) (lf 16577781927) (lf 16577781927)) (lf 3178773))) (node (node (node (lf 1543577607) (lf 3293523) (lf 1543577607) (lf 1543577607)) (node (lf 1400995) (lf 9298239976024551850036) (lf 1400995) (lf 1400995)) (node (lf 12322920488879339945998) (lf 101164465455116) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13577380161132323242088) (lf 127556637229126) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 774704907479523466) (lf 9664225296) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 129753983303820) (lf 1062972116733624328) (lf 129753983303820) (lf 129753983303820)) (node (lf 121510733439179) (lf 1044916484390223892) (lf 121510733439179) (lf 121510733439179)) (lf 16577781975)) (node (node (lf 6641530511650192507012) (lf 8855247882485865283600) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134152768102578) (lf 1004413779524010034) (lf 134152768102578) (lf 134152768102578)) (node (lf 942183) (lf 15570108452) (lf 942183) (lf 942183)) (lf 1153060609606910172)) (node (node (lf 1286173) (lf 9298167905236374257692) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 76974940848136) (lf 565315) (lf 565315)) (node (lf 1908967) (lf 7453367412465659838520) (lf 1908967) (lf 1908967)) (lf 3178789))) (node (node (node (lf 13745036271621) (lf 3408225) (lf 13745036271621) (lf 13745036271621)) (node (lf 12282290311) (lf 138550948364346) (lf 12282290311) (lf 12282290311)) (node (lf 102158438020456222074355730) (lf 8707745985290935238668) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577896691) (lf 129757136912476) (lf 16577896691) (lf 16577896691))) (node (node (lf 1695887) (lf 13087719478) (lf 1695887) (lf 1695887)) (node (lf 1466419) (lf 1062972117002059788) (lf 1466419) (lf 1466419)) (node (lf 68725987057755) (lf 134150351650836) (lf 68725987057755) (lf 68725987057755)) (lf 16712130793)) (node (node (lf 14429642899) (lf 6641602569237720039448) (lf 14429642899) (lf 14429642899)) (node (lf 100617327796375) (lf 778300) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990851) (lf 108862791794726) (lf 1990851) (lf 1990851)) (lf 2023647)) (node (node (lf 121506572230797) (lf 8264961094718503436332) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027664488512300269574) (lf 8117333079141820743688) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906726091) (lf 8707854095871248138296) (lf 15906726091) (lf 15906726091)) (lf 3211569)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 1319063) (lf 9150593961442522431532) (lf 1319063) (lf 1319063)) (node (lf 58829979639883) (lf 8560280116893024223240) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091621) (lf 1098993765584617532) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5033517067) (lf 3506545) (lf 5033517067) (lf 5033517067)) (node (lf 12550758539) (lf 136354475212896) (lf 12550758539) (lf 12550758539)) (node (lf 12544308438262509879364) (lf 81367887282196) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 112434676557187077582389300)) (node (node (lf 10403094675) (lf 5756068777307456864272) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286643) (lf 122608700391460) (lf 33538930286643) (lf 33538930286643)) (node (lf 139103322218653) (lf 101159096746020) (lf 139103322218653) (lf 139103322218653)) (lf 16980599003)) (node (node (lf 88520954912905) (lf 6641602571436743295004) (lf 88520954912905) (lf 88520954912905)) (node (lf 33539064487979) (lf 1062972120894373958) (lf 33539064487979) (lf 33539064487979)) (node (lf 1099008067021611204) (lf 9002839868166017318962) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3219847))) (node (node (node (lf 2483200005) (lf 3391821) (lf 2483200005) (lf 2483200005)) (node (lf 6509830161) (lf 9298086853637220974644) (lf 6509830161) (lf 6509830161)) (node (lf 7315480589) (lf 91268860657676) (lf 7315480589) (lf 7315480589)) (node (lf 16175194319) (lf 134153572876356) (lf 16175194319) (lf 16175194319))) (node (node (lf 3020136461) (lf 3506557) (lf 3020136461) (lf 3020136461)) (node (lf 7315365933) (lf 1004384089891045384) (lf 7315365933) (lf 7315365933)) (node (lf 1761433) (lf 8560090972305744085012) (lf 1761433) (lf 1761433)) (lf 1135041812513980596)) (node (node (lf 46732801187861) (lf 774698306382430224) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661720085) (lf 1004413778718703654) (lf 33538661720085) (lf 33538661720085)) (node (lf 1843297) (lf 945863679390810148) (lf 1843297) (lf 1843297)) (lf 114852675792889672121417788)) (node (node (lf 6107127819) (lf 123155772080156) (lf 6107127819) (lf 6107127819)) (node (lf 33539064438813) (lf 16375513183) (lf 33539064438813) (lf 33539064438813)) (node (lf 66528037642343) (lf 127555295051826) (lf 66528037642343) (lf 66528037642343)) (lf 3375385))) (node (node (node (lf 9597689991) (lf 3359063) (lf 9597689991) (lf 9597689991)) (node (lf 10773348923200854310916) (lf 117659958689846) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1071978770998050958) (lf 8707691942095406694412) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1153054011731837160) (lf 9003002008747719229510) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1140973579) (lf 10469269532) (lf 1140973579) (lf 1140973579)) (node (lf 16040419471) (lf 1004393985764278284) (lf 16040419471) (lf 16040419471)) (node (lf 121510733373595) (lf 7748515297854340235284) (lf 121510733373595) (lf 121510733373595)) (lf 2039929)) (node (node (lf 810733704834072708) (lf 113259361976336) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134152768102548) (lf 122607895019576) (lf 134152768102548) (lf 134152768102548)) (node (lf 942115) (lf 1098993765584617508) (lf 942115) (lf 942115)) (lf 1056879)) (node (node (lf 33537319477261) (lf 98967589650476) (lf 33537319477261) (lf 33537319477261)) (node (lf 1614019) (lf 6567707497755597504520) (lf 1614019) (lf 1614019)) (node (lf 1908965) (lf 8707746009480191049784) (lf 1908965) (lf 1908965)) (lf 3309861))) (node (node (node (lf 1188963496839159814) (lf 3514795) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15637733513) (lf 131955220676686) (lf 15637733513) (lf 15637733513)) (node (lf 133605361344659) (lf 9002902897670079692812) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880275) (lf 134156257230956) (lf 16577880275) (lf 16577880275))) (node (node (lf 2214731785) (lf 13826023502) (lf 2214731785) (lf 2214731785)) (node (lf 102816619602099) (lf 1004400583371014164) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133398294557) (lf 8560280123490093989908) (lf 51133398294557) (lf 51133398294557)) (lf 141303956283577)) (node (node (lf 7896026202252887867526) (lf 8855211858086892765208) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1107986675685179542) (lf 129757338239036) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 7315726437) (lf 129753513033766) (lf 7315726437) (lf 7315726437)) (lf 8658067577)) (node (node (lf 121506572181645) (lf 113261241024556) (lf 121506572181645) (lf 121506572181645)) (node (lf 14430101703) (lf 101164197019656) (lf 14430101703) (lf 14430101703)) (node (lf 16846250187) (lf 945863679390810172) (lf 16846250187) (lf 16846250187)) (lf 3195187))))))
set_option maxRecDepth 524288 in
private def p31849 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45c60dc14718360fa27cbc81110cf21fc433480f915a203a7cac6410cbd3e4e14a83ae848f091c0874f91838e08027c7c6a31f1b0fa47c5c827114932ce08a8d82995b32b46594f89840207242904f878f7622927c2c59b07d93e0e30c861f0af53e060e881609eff1dec17082309efb01bc2dc84089ef70964390871b063535ce07980ef00590fa61eb83e8996305cc1be448587ca1212656ccad196212746b94cad892a12446564f7981d63ae2720c4951c81390e24e84951c853dde3c3850917b208e444081eb0f9b207c3e64f7583821c6423384d29ee71c841d84f559eaa34fc650848f1a81152629785489d0318f431d857a97d314bc3c385450dce2f8643c88ab915a22aa5ecc52f047214242a24bd395162a442338a96979b2f4c5ec81e503ce2f325eccbe903c22f625e9cbe117a6078c6014e4b9a06392c2498e809b070f5c020814518360fa2242c687090935d63c686230ea532ce6598d83092635d27b8cb15178e124c5c94e1f99b6387c2498e04890b04b42424f6f87c6180c2bd4f6d843a08940d84f6b897e12023f8c81d0fe13da6111822d03613d9e7ad8241044a08127b2c123090d3d8e29d8537098d3d8618d802d053e073c1da4f5f8a7214ec24045b78b6e16cc3bd4f5d852a0ec217dc25305f53d6e12081b09eb30f9409184849eaf1c841d94f559eaa32942458ca69eab12642498d5c9ea70f942424f518b4a016c2e4807d1e9f22443d7c8730f5d3d3639083b49e97071c1034f498c0602c41514f478efe1a4c39e4f45848603340864f438b06172279fc2e518ef1924322857a98db31b463b8c73086e325a63bcc6d1e7e10d463b4f418b060fa279fc43b18db321c641844118d93a6e74d8f3f144e0e2451c4f3f9d36260279ec43d0872392279dc251013e0a4a413c873104d308e75f81448f7721cc3dd4c1b90521ef640e87bc9813306c611849118113ce609f81ea9e6f03ac08645478a5e1e242a3475b819a031c3ad806700593cd63f587d69e673c443c5877a9e630f8429e853b0811036e12480da9e5f027c14847fd91661ff2796c0ed02113cae7958e3d0b1a39fa795c5870b1238fa794c57b0d52189a793c12d09110d9e1ea83669e4b1eac4114f23806e00c46374f2187c201a407b84089e3f09441298d849e3b00b4754830f06f93c6e053842c9e3307240e2842c9e2f14ec318802d038608c278ac52f0a8e07a4789c8770f9722ec3e54f118e3a1c6c2bd40db81d6043a06bc0d7002a036a787c0a7085d3c0e7878e3d1e0638ba787cf0f087210dc6474f0f9cce11146404f0d8bfe10bc21580250e4615ea785cc051e13305c21b8c0c9e0f1c7c28e87569e0b06ec26a4f03887e10dc637445f8a7a03dc22f4f01814e10c277fc51d0eb13bf66028c17088a2f5a77dcefb1c7a110c6474efb8882111c6374ef9991639dc2228e389def164c2fb862a821703ac085487d90fe21f277ac04b1d1200b2779c687025a0c5a105c6770af61b3435e4209841208741054ef18662127408a81469ddf16141304eed8b5201741fd4eeb84be3ba603d8ee78fb21eae45a87aa9dcb19043314ee386820b141314ee180b6060403e4edf83ae132476ec72f0a513b6e390877a9db31e343a84ed78f36208276ac2a704bd1cd639a849b0d493b4e126803b058e098a768c24d06820abc1314ecf81a207cc0fc8230912b229c44a4ecd86821cdc35247a38f46228c3524ecb8db605f41be4195833e06541184ec98aee159c1f64ec7892a045c0a34ec58b1e0d141314ec38472086c2a287cf118a21d2760c1471d7f1f743dcc8970f713af637886fb0ef53aee3e3887f115d3ae632082e89d6f0f540b486c706d21bb440688c51151058638f84ea82b7058400b815a9d2f1bdc383877a8ccf0f8c74b46618cc21dac3334e978c0602c42174e89823e047411847e38b4e001c2e48eb70fc5117e325845e88c714f432584628eb707cc0fc80c70462047474447598eb21d9c3ad4e8984aa034c01681f303f23a2241ac25906a23a5a418c873106120ae45988348f371e6c4154007800e00042d382689d6f22cc4464841913a2102759c3df1d651fae45987ea90ab1e8c42a488f8b921e7e3cf888e90071e8c401482d8f3e20b23f2c7e5116a1ffa75ac8b50fc93ace2ce83ec9d6322cc3f1480190021fb645387ec9d5f169c2e44ead8246057a755c87b0f6b22743da463182ee05ec016462d8c6215943164ea982f205d40164ea782e205bc0164ea58e3e07242754ea38cc6164c3324ea1869a048418b4e9f8106022c0164e9d8ed61b0614b82e68d771b042b386ba9d373a6c1c5838713093a6e53283851325311e15d82b9054e311a74cc44118253a5e090867d062d3a5610f8225040d3a4e7498ddd0872379a749c43d0886375a746ce8d1bd211146eb4e8d887e10e46ef4d298442089c1034d1386da0e6a12fc24d04bd34466888d131a5134767468d1d063e0ccc68b4d1d9b4a0c846984c4b989630e41978c6a9a27344c69c83211b5934466888337063e0ccc68e4e918ece3a3e0e383b29a270c9419d8d129a533a3c688cd2906560d046884d299a520c9c6cf4e8f9a3e366c1978dd49d1b367469183271b953a2e3b680671d1301ac1184e87809a0fb2613c04b02bd2f3e5e78e87006200d46134e87979e2f7401d8bcc979f00cc01c803f179d) (ReplayFast.packedGroup 6 0x213a838c16d0d923c12837c7690ed641a2460c1b90e2e23040f6506d8352056a835c04b01a122163cf8884a0cf09b417282e30eea419a834c26d05d2419e115837ea0cb0a547a0c0f71e811fbe3d287eea0c701cc13285bd051541861668ee49ff31e347fc505f8c7e3f7a82ec641207d3ffe1228ffea0b701347c25059808e018401650578352131a82acf0d1f49414e113810ea0a3072428d8206a09f15942b886bca09b181c7725035853640d2825c86310f141262018460a08f12ec2405045827207a2821c241040d410643588769fdb3fb41f4503f8f2a3f7a81ec78d0c463b9281dc073083140e63b88fcca06f217c43a8548a06b0c2c0165033852a3d32818c0c91e2d0ea60dc83a8a05f070c0e2802ca05b072c11843a987860ea2815c1c71e9940a62a48f990325409e3b4876f0ead40962f2865ea0471c843ab5021852a0b3a80fc6d30ef5407639283b320371a043bd50198b92405e3cf87d8a007071c80150158e3e14643ab50138fae098a808c26d05c9403e14a8fcd044e3d32806c7b510f6150a805c7a7201321d42a15007859a035a802c50f0f063e92801c2951f9a40063b883b487531c5c1d44fff8f2a153a7fcc64101d619947fc810e9ffb0ae46214ffb829e05240164ff984fe3ae27fbc09505193eee3c78fba9feb21f42a04011802220cc1fd4ff38a923e640c84ff185c60ba432282a29fdf1f2c43b85429fdb1f844144feb845606c27f4c719083a13527f3c2990c09022e04580cb02153f96754837e9fc71cac2774fe18c823f7e2f286649fbb18842bd4fdb819603140164fd98a5613b27ebc6c91fab05b42554fa98c723ea27e9c04b01a50c4639283109fa303a4087431183960c441db4fcf81d63f3614a82e69f97024c06d4fb78c1e1e0428b81bb0e2a107439f8fb709a9230639f87cd8f9a23027e4c09302153f1e2f286609f8b0924076810e9f87070426a4fc181d63d127dfc091048d3ef63c1850b0c2a3c5678a8fa49f77091428f854e9f7307242764109844e04227dbc81d117d3ed60e9872b09d93ece1ff84629f630ea414782e69f5f08e47d24fad81d60b9a7d5c0eb1ec13ea607084569f1f07b47898fa49eeb09242a744d388ce134a7b5c0eb052a3d8632082e69e83192c1734f3d90aa2092797c71509a53ca621c8d3c9e2b1cfc786c8a310ed018602f806104613c1610d888a9df718fc2304ef98b1a3e3a456c71511593bc607782e29ddf19041724ed5902e2202768c12d0d0e0c62767c2591ec11d6e025875a9d9b012c7674ec587ca3daa761c5991e513ade2978ec2919f08e478a48cd806a3baa2a2c7870a891cd62c387349197163c76648c987123ada462cefb1df122ee2988f74917310fc79e48b5806e3d021f6c3e307d922ce2f88f2e915b14c478248a7807e3b1244ec58f1da121fe1268eee90e70f8c786486f80823bc240fc5851da9096e126825a85270944149429184a20a42212c3db08490fd61ec83f487f70f641fd436987aa0da2135c24f04d509a6127826884cf093c133436b87aa0daa1b2c3d506c90986126826084bb093412e4263849a098a17ec25305f911ce1ee847287ef0f641fb43f987b20fe21fec3d907f911be1ee846e88ef0f7423b447187ba11c226ac53109a9115e29a84568fa3207c3e84817903e205a409c81f1025086e43f821a90bb21fc42e484390fe210a426c87f1099207643f886e8f8f21fc3e34011903a00423fdc81d0ff51f8640e87e08f6320743d84807903a201a3d2c8730f49215e43988569137227444d484b913a212a404c8ad1011218e4568862914722ec45c486b917621aa42dc8bb10b520fe45d883e8fe722ec3f94887918a221a3d3c8c50f4d21a6462886890bf231442f4845918a211240ac8c510292036462880c912f225c451481b912e206a41bc8a7106d1fe645387f88f67229c3d947f7916a1fda441c8b311051e66459879890a322cc428476591961d92463c8cf0ec9230e4638764911723343b2488991921d92443c8c30ec915864438560910b22142b04883910615823eac88b0ac11f4e444856084371f4c10d47d18faa086a3e7c7d104351e9e3e7821a80231e9c00847a58f4a00423d0c7a100211e763ce80108f331e640084ee3849a161c7714fa7809e3e821d3c3d3074d0ea61e983a889a714c426944a98a6612a2253c533094d12ae29984aa88ab14d422a44598a6a116223ac3dd08e93e9629785448a8314bc2a045438a5e150a7c2c3df1f093e0629c8f8082c314e40b04e8787be3a1a7b7c2571edd3d961f28f649f4708fc2a34f3b8be23cea78cc3e31e313c6e1f18f1a9e4f1a1c7934f0187c63c02769c58b1da53c3e1f18f0e9ddb0f647764ec9809a3b22752c51d1d49139e29c84e69f430f7c1f6443387c610ca216c3e3085910ae1f1842a9d430964750445d8a7a1172230c53d08c112061f284808547095c151431384b20c4a18bc259062d12261f2848889070f9424144b98a7612e274ec0ef1d390c6e12c831a862b096418a431984b20c62204c3e1081110be1f1842e88630f8c218448787ca121a277c53909dd13ae29c84ea89d314e427444ed8a7213b22a7c5370a9d3df61f08f7c9ebf0f947af4f4984ae3d22779c2591de53e7e0278eb29f3b19043324f9b831a3e6643c87c3915a1f0a692c04107d134866908d250082)) (q (ReplayFast.packedGroup 6 0x2b7413087d90f3e309436f8ed3098e2bac0d48af3233b080429151878246120a76fc66f022a0fa44108829104a1ff43de91869dbb0f947934ae990461e7c41487b10b4a016c2e382ed00f52b7e56f8ae89db714ec29e8181034e2af48a1807d15d2016456fcf7d15bd3b4e29c853d1d5f17dc2154c258b0614ec29e8f4315d23df47578ade95d710d42218aea939b273427b89c698471cac0e983b4981f0f0c4c34bf98ce61c5c17e4bf784aa0a125fac52f0a0e1a442a28bcd97c21ba2452c78d1db51ee61c8837e8213087408442c380ba09a2158c2c3181d07660ec8049009e2f920ecc04903b246bc1588bf087d71c7c27342b1892a19b408b83eb009200bc12683450b1e2fe45e68ec70f6e1ee43dd88510fba229423a88a70d4a0a94158872f0c5e17e42fb8bf709962fd25e6cbf9009a01240278bcc97f309340178bf8984317e43154bf997f2163c1a284950cda045c6114c1f8b0a097a607c33f03c23b0413147318bee10ba0ecc413009200bc00a91af17e212543368117068a163c0ec8c251da61f5c3ef87dd10a21eec44b84751d8e1cd435284c903ae3b7460f41d98b1e0d1424a866d022e07643988c21181e308e3eb87df0fba21443dd889708ea3b1c76f86a4981f09345fcc2b9114d1cc61a2824d092a19b408b81e31d8e1edc3dc88510fba11d445384c909960ac46078bf903bb180c21841d98b1e0d1424a866d022e3b4c611919d0fbe1f7423984750f76225c0b58ec70e6a1a9435181dd03b21cc437281910f7e21a421f84d4a35f012460c51ada02e097a8d5c181098d46a60d6819d0461469e29081c90a554696290852b2347072427751a18b4e0164134519f8c16171a8cec34510b21f8443f43f98b4a016c1fc519b8e421d4a8ccc5a50b91465e75a879ca32b0db418b4c2398463b4a8c9c76f0ed2464635a8752a31f02bc05883b4a1631b6c858518d8086098a5eac03b006a2f528bfc11b064e0bf48bf8262a11f0d44847518b804603628c4c4d71ec9461e44b918585fa21bc1e186a4a307008c06a51818b1e19bc13082fb22ff1ff43eb517d8b321afa007c00f05f945ee2fb862ea2f31c1435d480785fa201c3ea51779f1a1a928bac56522e715c435b5171882e0a128b7ceb104d145b600e80d4a2d7005c01180d2a1a70164869516989220fa28b3c6e50d454596163825ea2c716942e351619dce43728afc67b1ea545760218fed04bd3c9601b83e91e4a01ea8adc04322711f4e41887d2a2b30e244f651578ada18ba8aac7af2285454e2b6862690cb212c43251518b321adc2b88626a29f048418d514d82d642ac8a5cebb031945262fb8f0ea28f16643a786b6a28b135c2404cb3893a32ca89dc043227609828a1c05b00f945063728a38a27f00fc0c490d2a27b15c435c513b8fb21e7c7a151399fda098289bc60b110544be02083e9225e208a898d13110fd44d616880d4a2670aec12f51318b4a1f64897c79f225b194c2e3512b806a0cbc43f4885910a1722894c0171f41449e2c2901910fd4496773807ca2473b9c12f485790ae1f7a3d2c7a50fbd051601f833903120512890c5f71e01447e00e80d2a23b165c7d3511b8b4a0fd288cc4d71e01445e24e83e8a22b16747435113902244463e3818ca21f1f7444b869ea21b19ec35b510b825a1a1c18d51098bee189a44ac5971d0d185e44a86168007000c002829310020bf2883caa3220b0e2453151038cfa0c523d9c7b30fb54406382839aa1ff165435e50fd83fe309a87dc74f0d753e5e7cb90c8a1f3166c8744145828a3afc43f50f78b4a016c1fd50f5828a3afc1304f438b4a3d0a879c4ad1eb143c6091815ca1df167487450ed84c61a8c875c8970fb943a60248fa0a1cf1b240b690c91f2e12aa872c67b1ec9438e1e98717110d406e12b825505c911f623e84b88d0b1a1480d50e18e2e1cfa86fccc71be60d1469146c1805a35cc36050dd807e096a86dc2e705d20a64138857aa1b317e431350d78d8a05ac2555081847e03848408548a1ab00d42c7833b21a701f47738260a1a316f420c50cf83a61cac27540e781ce03a401650cd89ea107473150cb8ed63a2c17450c98d9205b41b450c782d61b1425448c18a2e2302862c7e10fa9430e17b868b06b943062c883e891830f0c46050bf90f221ec455889b0dda1d8c32b48818a9242ec409888086033aa4016830106f93bd605282571de942f61c490a8a1770e240b490b98d8e0da285bc69117d1269e27b850f134d42d67a4825709de02b40e682a30ae600b2859c6110e8142c60be84b8a15f1c5478a50ad847a0642855c6c50dd127ce0b4816b13e542a60b490a0a14f070c1004e3198da22e471884451cd504ae0958127046142961038f4b038a0a8a851c50b0a1a14144e650a18f0e3fce11e8ff2a13f071c118509d8a36153a824c0f50c7e412284dc1c70769426632580f708c1425e7c5869ca0eb05b483a5095863a41f468850938e323f0a848c1c71ead423e33e86bca11b071c819508b82da1b2410d881106cd422602280d0a107420c0e68312a10f166435c50778c9641da842c2e304560e02841cef3062a1a14275508188ae41fe425887a8e7b141c11e873ca0fb0484189473d9f4a3c3439e4f158f063c5283dcd7305d141e61f283e309d141de07b82e8a0eb1b241b3507388be3d247a0484f8fa2) (ReplayFast.packedGroup 6 0x2cfe005833b23c92c5e58b840b00160c742d285a7167e2d24382859d0d7a19f45aa832916e52cfe00585a506862dca59ec5370a761c142634b17801616942d38b0d23ca3ad45a4834116f12aee0f287391d8d002e2d28b170b4a169c0058abb093a124c5a491b111392aee0058041167a479255cc53b0a7a2aec7be8ab8967b154489c400b8b4a169c0058551161a47948da8eb5008622745a4849122712ce68758260966f09ec59e4b3383fe148a561cb551efa2cd244ec53b0a7a2d0c7be8b9a8017002c57e889d007e479244ed1e500162bf42d385a500ca15442d0853b0a7a09843ef87af16663df42078ac303122272599c5a51731002e2de800b1597069c146489d9e62014c03e47d58a7614f45658f7d1585002e2d385a50b7a04c48f28b1115be1f540058b9f0b4a227458bd1df08162e6244ec5390a7a10dc78d8b948fab16f43b685370a761ddc3b9c70d098d08be29d853d1efa2ce2032c53b0a7a2d8c7be8b36800714e48908003045e2b9c3b98229169614ec29e80651efa2e62032cbb91692160458b8b3f167a2cd4599824d07b619bc2f887d50fc244ac2078ac2800708bc5738b0d16222ee429c85a10ab615642d385a523ca2d2456f9121172a000c59e8b351e62014c00e8065158600d489587d7113a2ccc04f8799023646d45a1489d8ee608a42fc82cd1139000e5dc87730a7608a429e8f7d00062d2e2fc82cd014a22761d982a2800716945aa832f0a7244845ca85570aaa2d2c04f8b73073e0abc14980030fd61f5c44e4adf8a7614f456f422f845e2c341a6836d20fa2c443b98229076a47cc8dd51f79d621ea28fac5710ace18ba8f9c0a50096048412c836d1d4215dc137802ca3cb14ec29e91e495cf2c34588853915ce2b748908f9f23862c8c58f8b7d886a2cb2117c779045e0ba25b5cb6b06662df275ac70523c52b9e8f8800b161a2c44573804b063a3ad438284c502ba04845a2cb4506420ccc5a84eb5961a14ec29e8f6323c6069c20c8f7d05112d165af8327169d1ffe3d8883280172c345dc87ff00161b7c2c28f9f23be172444987e104ba0adc5b8400b8ffe1b7c5888bb90a72002c89080430b0a09843ec879f0b922e548e1843516891ffe5dc8585161a46d458885390ffe010c005826122421f7c41383e9238647cc2458bb48fff47d45868bb91f3e16148da822d0eee477c5c68b3b23c60dfc5b0883516a619d408d836305f61ffc4018eb50fba09ac0008260a3eb14f429d8f7d161a3e7c7b181a7083147ce5e18435174d2b9e0058ae6a3e33e7c58651ef8a7214f40538432a26720a43f09132a3d307fc29b85390a4546fe0d38f62a377002c8e08ae6a373046c33a880696232c448dc8779045e0b9a559c699156545a6011815e975719b43514b9f8a7614f42d385a5168d2c4658891bf23d245a48f78bab0ee61db48dd8753233a2e7a8f7cbb90b0a2e843ec879f0ca610fc5ca85c6a2d3470401d8bb90b0a2e843ef8827171646d48e18439174e45a45d651ed8242055a5d0c03b0b0a2e828f4d1e9177a46fc8e091ed163d158612885f10ac21fb445951ed88722e928f5c6230a4147a621f8b22973f10e45c84b47973e3df45a351e78bf20a8a8f2c5a70b4a2c8658b8f7d164146fe8df8b10975308042924b1197522c4257ec53b0a7a169c2d28afd1efa2c1a5d4cba9087a2e928f1c1a91ec52e5629d853d0b4e169459f8f7d172944467be8418909f213c22b480ba222202a8f0c1a91635477e29d853d0b4e16948eecb3b1efa2e0a5d0c2b904bd2d2629d853d16923df45d04bc982420c625d4cba9179247048ee4bc9887e2f225a2c53b0a7a169c2d28b451efa2e728eec439171d2c46584843d1621476e33e812106a20c628c6c5912319476629c853d1e35475e29b85390e9e149a8ced1150a6e088c11485391f3e46728eac40f05113b1e3368aeb1d8d474e0268f85238d47462418f5f003e15bc79851cf97c21bb23e7c8630f9d473636f8f62a3973e6c7d251c980ca3cc28e3c7730eda14dc29c87530a4147162b391288f471e8c41251578ac6455a265c0b5044608a429c813103c6080c265848f138d470e3a791baa383166c7d351bf816a46f629b8223045214e48ce51bb8a6e14e429051b98a7214f48d9c0b10c0610ca8d7c67d063143ee88a87529f0f14e429e842d085600542b28fa081cb1d7c7d240e381c603943cc4edb82620812612c53b0a723b7257ac04f02b92bce090815c95d73e1c3524ae18ee61db47d38f9f0b361d4a56dd1230101002e57a858315ca2bac76d8adb008246cc1f488230f3e309436f804123660fa441487b10f7a3d8c0c08ae115f20d0c6c18095001601f455e4ae18b321aec35e874f0cf619f45798af115c2079408b8329028d3b6e5758af5237246bc8da8af10b0646ec76d87b11052224c1f48c2509161b7c87d8af2a37714dc11182290a72056c103874f0a4146e68da8af115ea160c29b853b15f246bc24883e91052208c3d8879f1db6309436f84c6a36b14ec29c918695d72bac8d7c04315b92bae18e8af50b062bac8d783e9236a20a28dbc1811ec546be18e8af50b0646bc7b186df184a224c8dacadd0fc209828d7d1af15b946ce24e849315f22bc48d8c67b1ebd46be18e853b04c21f7c3d78edb15b60d54249848515e12bae18e85830a6e14ec11182290a72))) (q (q (ReplayFast.packedGroup 6 0x11ca158c34f062d04d601f8ec104c100360068b8b07f604d4005849e826b47c41fd8033026a46c45d88b29177a045c2c2905b15de0ac45bc449f8ab22ca21fdd1f1236243bc569859d1f42013455e919d1f0e2b542658acc830f27344e4400d830e127c00680030b0616f41fd8b1115ce2b745728af700860ccc89843fb8b0604d4020811707d220a43de87e108d62c7456e833507f5061e00685830b7a061c02184cf15c62c4409a83e910521f845d044cf830e010c006858316823ad4586813507d220a43f084cf174209ec55e44cf830e010c2c180031d6a2c3409a83e910521f8400588230f3e171c12f805b05da3c920c3c00d15ba061c58d43fb83c2051a0c3c0030016160c2de8b11007204d41f488230f3e17242e3878510521ec441088510f36127c08b868b0a5a2adc3e78ac100b60fe48a183fb1e4a18e40c18187094a42ac07088a911621f4444384cf0ce211d224fc00d0b0646c42de8af1162200e409a83e910521f845d08b2a88d70ce4130400d801a46c45d8400d800616f4006846b161a2b9c75a8b2f16da127c1998b7e88d71a8c00680410006160c09a83e910461e7c41487e10f7a2d0400585390b921b7c3ea91210b3211ac234867d0d721d3c3b9825f06720cfc5748b5f04f62b1a3eac0030b06010409a83e910521f845a08b2f04c2097c19c8ae916da09ec56b477396fa2c8a235c117028e09840eb846a8d4700340018583063a127c09a8041022e0fa441487bd0fc2051c13081d7165e11ae8eb846a893f160c29b853b0b7a2c345738b2f0086098489d87df0dbe1ebc2638181034e450c56b400d801a3ad458680410b0604d41f488230f3e160c005912c88d72cb40f28b1c88d311a458c833f16a111a61968329163900362c1800b001a11a48978b0c88d3160c234915b165111a6234844108d511a62c1804322660fa2006c003026a122c5868469001a11ac5b5831d009607fc2d18b4488d70c740258b1b165a07fc58e815f063e048458c44698a6e14e401b804315822cb40d391bf03fe1494358815a801b122c2c183d9001614e424f86a30f3611a4441800d049a094c1fd8b1908ce0d4447944698b06002c29d853908d211ac33a83fb1492016c1a88ac5163246fc36f913a8d4714dc29c87d704c22ccc596449f8b0617a42f591ef22622c8a210c24d114e3cd44594135826a1dcc210849f067e2dc48d8849316f5127e21091b10ee600fc2c28135000614dc29d87d5093e2e34564848f04c22e3c3ef86a30f5e1c148d59142893f46c401f85850a6e14ec2498ad3093e098438287df098e1ebc77047d58ee600fc2c2826110ba1b7c3ea485d8fb21e7c2c2800b0b911f5629b853b012a131a3e7c5370a761c140d784c688431dcc01f81350262000c005853b0a7214f43e78b3b17260d1424a8b8d07ca3c9c2418f5f0222008c334857108662e142108ac904f62e4c3b687770b7a0d6c386914116c11f3e3b9803f0b0a04d40988003001614dc29d85390a7a12747b883e51e4e120c7af8b5d0222008c3348571065a10cc5d6913b0dbe131c210809515b110862c2824d07b2016c13087d70f361e64441842107f11dce09a8773163e127459847738ee646c4595449f96d204c45698f69093d1dce09a8493163d1a8e351857f23862e42351cac9006604c47b48b61093f3d8c0c486df1ea104d609a85671ebe16743b9859b238d04d687480030a7614e43518e87026a44a42414135826a2b4c24a919d15b104d60988bcf1f0e0f9c594805b09e20f64005824d0b0a1f3c8a18f510f521ec43d5879b11261f641fc83fb0b8e09843628785068a0cfc19c81350dd21e64457885d093e11a4441842116e91f3e2c2800b030204f413087d90f3e47342e446a38d462ed42478bb08ee71dcc5e5849517851dce24d848f178d1a8e8d88bb509362f022adc3f9091320c43ef40658eda14dc29d87771ed21dca001c00300c908be1a18aba828714ec29c91d080cb14ec29e8b20800712243ea800b0b7a16144cc889d00ca2d242ac822f02862c4456f80030519050e336803502860d1424a826121ea1f740c08897239a1a8a2acc0350b0a44b415d88930fc2307a117c53b0a7a2d1a032c4890b7a01945868eb5051901964cc889d00ca124c24787cf08161562032c4890faa050c0a280650ab612243ea8143006a161487a833f045d266629d853909063d7c00f856f1e622e623e7c53b0a7a47722d1c12102bd15665c1919d1739129e7cb84a68287045c08a8143113a1a1c2ac455b83022cf2244c40f1731050e29d85390222045c244889c801716842d385a500161f548e48b4b23922cda005c00b0b4a169c0a18b4923ca0d04117c22f16e5156629d853d1585050e2d285a70ab23ad457e8705162e477c01b8ab90b4615442ab85370a7614b48d884c7113a0604249811707d2208441488510f7a1ec42398475028606ec040807d046e015c02a87cf095515662d285a7001608b429d87770a7a019459f8b490ab22c348f2832116863df41bf8835166915662d285a700ca01cc0988f69031216942d38b3f16922c5c8ef8037157215442ac855b0a6e14e429e91b11ec6227436f8493022e0fa44cd899713322084414882301c61ef43d8879f028601f42e681bb09f2015c3c48eb6962f16942d3840b162e2d2e0328b43801616948f2833316e5) (ReplayFast.packedGroup 6 0x282430580930bbe0a3474690cb073225ea865c60b0126036c7468a070126177c146828704ca1e24865838312f6282c4f68395097e277c5018a0121921a6440688a92155432e1c8897a95b700d456d4e8d9d1a432c305809301b6281a865c60b0126177c143828d04da0e0c3c48ff3205305a44f64e8d9e62182c07c857d006a097c3ed87f905dd38ce09482309b1f3a3462f8c51086e3152642c1d30396121a40fc03516d2016c774460b9e62207c786860a98eb2234622ceb10585182e798881f0c1628225edc25f0fb61fe41784b6d82fa0dfa305cf0d17b610542ef864b0afa182c01d825f0fae1fac5b68653056a10fc2228e330cce363a5b6c40f0bbe182c2be803b2256097c3eb8eb11cb239ec6b18d7e8c17177c32585650afa323c3298b6d18ea1f5c3f5860b086e40a4642866718892db612f8b6d008631d26c8d16f0fad2f6e5ed8c4705ba177c1434bdb8aca15f432585df050e0b746c886530c162f6c3eb87eb205236525edc25f16da00d45ed5029856a22cc14890cb19093646814893c9b1712446c8481f9e62207c15b82bb054e44bc02280d5014a362a8c8c7710ed61d5a897c81f1e620a9c15d82b721d3177c14382dd1b15207e40f8a09012a01142ef80d521d230d2895c0950bbe43a613d8c3d206f09b44f6897b225e0e248748a0a903f3cc440f8a088c2f185c3ed481f8bbe0a1c32582dd206e207c6cb50378aca15f43298c151b2a00d412f87d70fd622cc7878e64903f159460b8e7b006a207c3eb87eb116640da755ceab02010b0e2d482c29d8300d47604ff58e1644aa44fc631213d083632b8ff5113d07c64348b3c83df07bc10681f084ef1de4754909f04623fc40e182770059064e3b8876b2321063e0c9820f031d07ae10981ea9e1b0adc15d82b918d12dce2878b471e1a2dca789c50f168e3c4c0f851d7883212fc8e9cf7d1e420b8a8e8c95b070e25328e6c2ed12c1472655191c785da25aa56bceb115ad42ce4c8838b154530f66f886531bdd0b061608c3c9ac7017456b4d51814e035269dcd3b1aa2351421a8d62987b343c1558c3c986b03bc85942c185820ab461a480b9ab20ab4686434b869604f440551c382d605a45354bcd8d262f342a451bb95462a74545823f0f0e1a642a48879101222ac1a58671132212fc5484ab38d262aca8dcc6c71709460654e8a7f154608fc070878708b241fc2a45167847a1b1c0b487870a9221e43e1880f1156459a8bfc0331d81459e1b3818d06621ba28b2c7a900f545063298e3ca27f2534492895b12ce25840b48789047a04f484e513b99ea194c679434b827a1a641a55139987603f45f851338f0e44c611e8548a1b7436c505512f93be25ec136838513d944b60b48ff29063438c45447e98fd220c4776512b8e0a167a87ad0f51ab144a626184c1073543d63298d56a1d7016c79250e98ed61dd435985dd0e193e5e5058f9713d92fbe0198beea1b70e1c4f650cb812e10ba859c0a505c542be09b909d9f361522845c121062d414674481569e9f3d3c03d50379e1e399a814cc8f01fa305a802c9e1142a1a4c50940d180460342735c41d1cd53cc679890048f7309b43dc49a5827a2692802c5df1aad353e36386ec9a77353c6a0843b1a75353e21b84411a9d3fa61a682009f632f842a44f978f0a1b1c44cc6570dda22ac44c4f8781d60b8a7b8c87b1ed3226c32b4f319ab23cc415f8d309ebf035406c8f5181d63cd6121810e9e63194c5044f279a7a111461d4f1d808a024c06a4ee1814a0352763d0bb0d8e2fd64068bf4944b1a6c34c8a249d8301648d091f700f53ade02280d49d4b3ac48d04e0d9c1a0afc15e8c3c9c1b30e41608d369bf7090c08344cf822a133a5fac8a90dd12f563b882dd07612f2e0e1812e8eb709543ad4bc387ba46e25d6c4951d8d2e8633a917e8d83406c3604b9f98ee436a5cec53321152e6e11e9028972b15dc78e4b918b02459a351c4f30d45129e0b684a6845f123c1174b8f865e46025c2c77f17e92dfe2bf912c96fb13dc8574b798b0644ea5bac339227d2dce3c090b28e7b1e0c39e4ae98b562ba25b6c03b22c911ae01f846a96d703cc8654b3d83823fa22a2c52f0a892b7e3c388c8856b0ad459e417982f22b7a5b4c035183d2d8e88a91d28f7305cc3dc4b6180862f5223ec6d308f92d56122909c969709148284b478472401245ac3d7116922ce12888b2914f09344534b438a723a925a0c5a50b4e35da59fc2b7054e3622296c4950a592cf604c85ed05212cee26b8430966f3a240af4b3580860982596c5ab0b5a1dea591c67d069e1af21b3c6c706cd2c8614a8c22962f146c7ff4afd814a02841734af79f4a41fc22c4af1839213aa574c5f30b2615ea571c06904612b7e139837e95af169c1344acd959a2b5619683451b852b3667b832f19792b0e3428318957714f40768230957309541f085b91e212ade55b8441086e383255bce01087637ea524ca49156e28bc09b898a956f04fc09c8980949325c44d6813d1379273630180b10a3a10c24cdc6430af52666070863908b123ce33e86b6916302bc26f843090bb029415147d58ed61dc43a8477389ea3e8a35cc1b3044e3ec2351c8bb2082150a338c787215515668e284828a5b00fc1a28ec6899f19bc17d44cb8f0e08f481b90c6893f0d141988b1888e70b3406a43fb90a2)) (q (ReplayFast.packedGroup 6 0x282c11e881110f222ac319864b2422128c5ea8455941627b41c484548ddb427402c8879006622ac03d86ed15ae1ea25eac0f917a91ed60b490bd11321ed46a74bd583021e2417789ed1d1a1fd485e8ea51a9d23461838bd488ab08f43c4852f141627fc4f686c7217a0f540b488111132427443c8875049e02e402c803311562114443899908aa01ec6a786e90cd617bc46887a90b8216fc441521184da00443ba921120ce2db41bd825705be485c18182ff18ee009c7f85217941606048a59216a4230e0c9089216a433024c7a85217941608f4408887911561e2450192091401484613686450c92192c008877502fa0e049088093242642c490ac40d050d484e12c83e50d0e15ea908c23d13fe204443a8845127a09644cc88ed07de15ec34390b0a0c7226485e90631a9d483e278850b0faa28323aec6c902da1dc43ba8863101e1d72906c0eb1f7d1f1e11e87c6a4170e3c386520982d6132c85584952139481e12b82551f0d41d611e900d10f2218c3e186c502d612ac850818d07e600cc03d496f8f8225dc4be813f12dd1d76254907508ca0bdc34446ef8cf61af2375c6ef0eba1baa902c68b0ea5480e32092018c8a470e008862a9017470c40551f98f0647e28ffc395051947f611c892ea3f71e1c36386e9115e22a443e884d101a1524108820f08b20b0c1b451f98a1615027a3c87910ee22ac45186e90ec23d1a8fbc50b0a0a28528f9cf5309dd47c627782250971470e15d91c2a3af08f40b48f968d371a6c51c51c39b2e0a9c6ac51bb848603628bfd111050d415682a90e0a29725ec1c589de988f045c09a47cd817e0f2c09c87cc8583311c160512b881e0a3239ec23d170a1a443b0873c83df04e40f750ad8a3a3ee281bd14b0dd11f3630a851703de1f343a04a45826e2912806c7870a913e6e45b90e0820340340804f979f36150a008c64100213c4e0be8380948b0f2478949cb8a1a02ec64549a582da12a23ffc34118cd1fa661a8ff08f8b1fa43e289b28fd304dc09c8a448f8b04f44e547c18f8226944cf47c1826e04e44f047b5a2fe4272339c26d0509182e5668d5b19460cc468b421580b643dc3ff807a832332343728c9081731fa416140118022085404a89910ce60854049864b002201cc30585930b321dac3ba80b90e1a0e4c25e83830982470c53f8969153a038411d90ad0f8a1ed405e810081730044339821501262a8c039860b0b263e5c04d89c1012625a405c864b14fe164c3e0823b01c201cc25d8a9102d606443e287b502013e5e4b4823b0c9629fc0708aa30f822a743c38549217a21ec53187b50276040451b82bd057246ea5cdc46709511f061c18389050a09b45314673802228220b3c38d06bd059611e90ca81373eec3164011802213048eb8215012a026c1768925238e0044305862d02ca256c0b4838905da0254492807305da3eec06b892f046a02fc8e681911876144c09c87c1056e1f2c0f74165812a0bb4492859304da04ec14282ed129a3eec06b892f20da02fc09b8c2c827709b41c682848137475c5058215012a25ec32589ff0c16026c008813b0c590466363816907aa1e1429a88eb11ce3e5c0c885bf0f7e203442287a7110e0d9c22b83a3023217bc3398806827724f40398633027612ec501413b847603840b586c503221efc3e2884510be1ed422b84a90202107423280bb140a2d0c4d1409b8b260e0c81b828480230854039860b0b2616643b5877500220bb48eb89670f12026c8e3870d07260e0c1cc895b225a249204dc2ed12ce01cc04d80951249026e3c482ed217a256c136828507060e345cd894d027a4732008c2150c16164c2cc860723ae02544bd864b13fe01cc3b586330eea281c3c4801114161c341cb8393070644aa008c93d01c208fc3c488eb11ce42f48658811210227b42df887510f609b442287b5050a26640808383071a026c8508b9b13be05ac0b28167027600428ebc093042944fe7ab8225070143a60b483668f3b01ec3d5879c9e6313b427381cd1ea50856325860b0b36164c1438f31042a182c2c9828705ba192c2cd90e9083212ec7be50e98b260a1c1368a6304ca166c2b191d714b72a8c4c88a9d13131e1c44c4215a1d2182c2c9828704da0a341c182ed042a26241cc8397098244fa4c4c60b0c96164c14390e9042a0bb4136895b05ba166c2b191c70f0a099420c91d71efa249425d8967113308f444042158c16164c143864b0b363cc410a48118f121522170c1690319091e3c48540842b182c2c9828705c209b414683830c96166c10a42198f0a226210ac2650c66042c06d8247021e02d4119824308320fbc10a821913262a7c4e18a8d02d21e243e3c54902723e6a10cc7850d8e1f1c4c48971131e262c28482190a911f1e3c28169217620443e38881031a26fc09c8a88842b261452d8a65136e298452e87850a1204e4467821515ed43a6504860b0b260a1c325859b1e62182c2c9828704da166c2b190e8a3df130c4bd51e58a3213b2874c2dd04ca192c8eb84191efa12ec746421995ee21e410c880f06d13a36503897b047a3a32798c419097a3df2746c97b140e27b450587891101182e7988e8d054e0aec15b860b012643a28efc5a5224d477663a91629e9f3d3c8b1516f9d1205fa897c3ab046144ae5cd8ff302d2289c09e8a5ca1971e247b885489d1b) (q (ReplayFast.packedGroup 6 0x4cc15f82b705520b2c34b8243020e116442e8d0e88b30c1c74742cb87961162099c31d047a403443b87f310f222ac3c480eb01f219a431981330d2e090c08380b50e26299c85e88811a9e184c1328ec11f0e0a3c1654713847a403443c880f10ea1e2429786110e7a059452e83d50d8e05a485e888106ce221c84e91a1022a1f945fc4697847a403443c88ab101e21d43c4852f136e238c46f89c507aa1b1c0b48d4f06ce221c871909d0b7e170408a8713100d04ce3c4813308b3299c0b487c7151d04ce319873d14ba04cc85e44238736024c14683f18c263d1a1a4c07b0dda19143ba8093068f03ac087810b043e3a9203dc641068e2a8c1a3864113220d241a3807b0c820da45314349868e1bb432089910c821dd4268826d146e0e2c1a443478232471c08c82ed124a0d1c08c82ed00f6256c1b4c38917c10d1e08c82ed124a046417686ed0c9618cc3ba826d09a20d1c1c5894c80f7190403d8aa300f60fc41c186ed0c82298c1b4896887e71ab442143698f0e14fc320864b0c6608fc52d900d10f2472c8c0407b8232471c3c4811905da0fc41c186ed0c9618cc492895b11a6257c46b823d02d242f48068881213a016443c88750066203c3ae884500f60d9c05c84590f520454071420f915e21f42a48211041e0da21f8c641023247243ba86ed09a209b41c186410c960464319834713220d263208969047a1e1c29f86410c9618cc3ba918107de403443c88ab06d62a449048a8a868f1e1c33482ed124a234c4af894d11ae08f4806887910ea218c40488ab108a0d1c4b186c502d6132c83a920907e10d1e0be896107021a6409e82f7068e0adc1a443f1895642ac850909d022e1ea41f883f30d2e00cc42880e311061e6423a842308ad1bb6008922f240e024c63b922911321bb446e838911ed1bb691786ed113300449179207123231da376c093245200449038c7701f21e1c46e88f7047a40343638169217a1bb444c5229802248bc9038c7704da48a448c828304da0e0c91885bd050d48c63c388dd121208f48e7d00d0d8a473a917c641023200449168c7702321904915522d92260bb446a522b922a0bb446c508584ae095412c9084a4531dd40be922921620f8463b825504b20e02914c6450c921dd41f2921318ee09541c048058f062012913c74f0c5d48960a581b0a4470954141522188f21a2290fc5e50519487611f8548a437308c29148c38a6a2cf438c88c2a40b481481bc1690d8e40da90bd08f06f948463b8876b0ea947ee115810ea0c718bc7e34831906242aa5f0c23d201a2f8483151cb8eba02e2831c78720c53d1e2de81649e7306e41dd8f38970b12f42424805847a04f428391ca8e2308f45c24133847a14bc363816907aa1e147a3850f1f4a21e443a87c3101e438c443818d06ce42ec388813300660bf402c807b0f5e20120abc04b02ad47e62f9862886f7095412c837aa3df2f843754f998022210e3b8876b10853d1e1e48f4683d708d47d2887910ee1f0c3e581eb03193d1e28786931e8e3e92461c86b11852f0e0d984ee9337024c14648e9806a3ba45b448438ea61efe2f9862a8d2b191c4cd45ef860e0eca1d1c77f0d221ba21b4c8af11522134406845901720da208cc1190745062e28481390a863e640c543a38c8228221b5c17d23f242c210cc3c9134504661b584c106d63f2c1b591ef140247ec3ba80110c9219144748a0b1406484426889ed1d1a0c7449e88e70c9627fc1b586410c660e8c09c89a30c56046450686ad0a3e1f5208cc6c51d1a086447383a301c208ec3c286910c1e14443748119115e03f44338843089e124c86343a387aa1b140b580e104761e1429a818d229a1efc34a880d108a217c44387a706ce266422b90c70bde0e8c1f88bc289a30e3426852118d8a05ac49e823b0f0a06048a589df241e28023aec8ab0eba1a2c855520f827a1a6481b51fb89760daa8fcc6870701432e137807089a309b426850af82d208f41c290ae86d70dac50342198b82183410c4ea584da0e047c3830d10b92f56136828688ab012c0ac436b88aa0dac262897a86d711545ea836a9ac71ab43fac7710ed61d4a3a0c81110ee228c3c4860f0a16432c372874089a30c0c1bd436b8eea004432586490c8a19042688d6301f21e24297897b13fe282c1778a030f721fd436289ed1d621ff43158ea5070e277c1b5824723f247ec907436b82da0f543b886330eea21e443a8863101e221c25484ab08ca0b0c1b582f702361a245fc91fb8d5a2832752c63323f61a2c3ae920f10f215026b1d2071d4913463258775141627fc4bd87b913da1b1c1ea87890a5e1dc4319893d140608fc070908102da204420d887910ea218c44387a7095206cc268846509de28125eac455097e25ea22ac4551ac62f528acc76b0eea0e5c355870c97ab2b5c4f986450c9200443b5877513da179c4748bd507060e1438686ab13bd2f5600886490c8a23a411e881110f21e2484e8a030eba1aac5ea48e991d23a96476857a9ac712f422a4bd593be04f45004ad784da0e4c2f3828488ab282c56b823d102221e4455921113e63a34325863317aa08f440888791156203c43188750f123a3484e852f13da11541ea88990d8e459c6a78367099642ac90484ab110e17046b181150cda1f9c44b880317f21a9256bd21115ae3a368ac8a0a95af) (ReplayFast.packedGroup 6 0x1e1c8e74aa3a2d6055a54ec41705052a5e09684868ea314643a8496ba3a225aa54ac1511eb52a460a8835e92b725ac492838912b529fe10e854e94fb448c03e4a73803200940694071880601c252dc3030d112706009911e93270534100498d8ee21dd48f84985a02e09724b4c50f20a925960e38fe90765258e2cc862692bf1de40928e3291c70df413d838091bf26fc53883c31541235e6e183271ab5234e6988da5065e386a468c12302b1227e2568418913716c420448999c32194c70b41eb8a1a07aa443cc150ca6305a440c67d062d21f60768462909328dc53983bb1381210e3c38a9c81d303a4038483180b62332406c0351dd2096a404c239047a25c2403cd13050d1fce12180cd020d07ae3c481ea8fcb42cc51b40218042007400982731d5201c23e6c3291b3d1f1e55289c1078629ca3dacdd519860cc46cd47a999d633d421b8cdc8ebb1ab46ba417982f22e523a0c21f23f51c4e4c78235137d18ee2fd842e899b028c0508230841f106425f8408841b01ec261807b041e046431d8633099a0bb48e389670f0e473437685bd0c26141410646ed812a47fa266c77500f6190431d87b90c961dc43198aa3153a298c4b48a7f0f0e14bc1ea86c7047e038490e908110f221d420d8863097e2a440b684a90f4e11945e18bd2841f004408c864100f618ec916922b18ee1dd43dc864b0dda0bb48e3895f12b6259c4a683870d8e0f5429a878705da1dc4319820f0eba212443c88891022091c108823909e2115c497841b099a3ee44b2420f870e1b1c3c38633041e1ba434c91cc8ddb190403d863b0eea1ee45518a9d14c628dc4b483870d8e1e1c90e887911561ba434c8a8a8caf3a9c912802c8c77483403d44d1848205441ca8f67040a023404381c3038a00b412c83548847087482943f38c7618ba1f8c04b01b20d2e011815886932cfc69882a91a190d1e3bf850b1f4909de2848f9680f7190413b899104ee01ec08c82ed131e3f2c492427784ee3f2c1a34277869209dc03d864115462a743ba81190c820044916922b18ee0fc4322864b12d22a2c11d87bf017a12ec548816b07e60afc15d834b1ac628da1f9c3f301ae323a1f9ca7f0a3e1f5433d8b43152e10ac32b4349868e3f2c1a443f1871644142688a368693192c320827714fe14d45528011023248b49158c7715460d1c3b886330eea2a2c1a483f109762a421f8c69112d208ec3bf86c507e228dc2688459220a20c453943f182d61b141c5920e8693190413b8a8b154a004408c922d245631dc551877513820fc451b84d1220a0d24531434784ee01ec3208a9c84ef108c7e592030022108c903811900f6244463b8a9f0f0a192c53e80eb07e619143b886331512184c04983470486041c0618f0f019242b413b8a9514c213ec20e83d50d8e0e246f488c307361164538434781262a24903891118ee19143ba89bf02721bb41a38a608ddb08d43b8876b07124812211c11905da471c3208011245a48ac63b807b12ce192c4af83f30c8a2584211892f0a3e480c3ea867b1686259421586130caf13ec735442382320bb44b080110c8248b49158c770f0a1dc43b58775046a04e4901875308461a2c33e9037229a256c4b1826d1e25108e1c58389129a13444ad43f387e6108c03d8fcb0cad1a5e20e8e668caf2a843258a7d0a6a2a7c3c289110486481c07587710c662a2404981070192030c13b8a610d8e0e240b483a311522034871836714e20bdc74744238ee2046417683f312da0044320922d245631dc21183c70782253422c895c8847004432091f902320bb44b686111c310fce08c807b08463f2c54f89bf15420fcc544442382320bb48e3896d125e47341f9c7850d221f321a4c77f06910fc600891f9063a04643e28ab302b61aec65582bb1a0d0d2611a813902671a4481b407b8c8204cc4c881330c822a8c1a481330dda19043ba84d1220a1dd41a486ed09a204cc03d80f90c82298c11e900d10f222ac3c387b4869301ec049813300f61bb432086450eea0d1c1cd828d050616f41328adf14c504ce099899307e20044376864107e60464099863300f60d24532809301d6108c79a89c2884728e43c490ae87e30464099863300221bb403d864106922994049823d0f121dc455391f90c220fc434b89c307962d1c287842316fa21ec78a83831532226c38b865714ea16f418381d305160b741db469788b229d41e087171f79108e0b487890f8e2a321f8caa702320e6c74d8a39078e374a1a4c09307e22f52165c50d119d04ce08c86ed00221dc431983490266261436382cb1d36108c4ca86ad0c82210a211c7890a5e184421189710a1611644c383c121c63e6a211c6110f120f2c5a38b7310f61b947b442cb80f604cc049834901d61bb4320801105960fcc03d80eb069204cc049898508463cd44b844238f1208e44c086c70a9221e445586e90d32262a165c9850f12265416589710486041c06180c90a161b1c2bc85770a5e1de4319854110f221d43ae90e3131a227c4c342cb847246e44c541658b7a353a099c349023201ec3768641002218cc049813307063a6c1c482cb057e05942de828b11a229641e083f314cd0b2e16586ad1f310b2e1c4823d0c661d04533413380f604641a486ed0c820044319842307e60c740498789023203ac33486410c8a00443b8863323f2))))) (q (q (q (ReplayFast.packedGroup 6 0x4a5e4358860a52b19243bd52939d0219927c7c2391f1d479628c816083a307448f25271808a49c27f1c4c707fe3f8c230529183a61cac1d9528f843e0802946c56b0af21ada945c5950d6d49fe1f1859924fd47960e6802c810302042bd46478802191c2304fe3845612e25b9c1d31fc529fe3f08b728e4f1e3c28c8a7f23c91c8e39187270af54a262c7848d0e720d0485752878e3e1d52076c0ed08c13cf62c68f3ca50b02bc218434b802a0d2a369c5ad0da615ea941c78d0ea54a0625684d7167615c4240527f8bee15ea2f8c6410ef5109629a8531013e17c4212527d8976102293dc56d0c55170e2ab85c2a4f3007c0ac44898912446a93bc345215949d60ff906a9e7b12441f48f3d24e714c4299866d08dd49c6053802ca23714d4299911aa4df3cf42988533022e11c2936c12300590fde02d83f6a4d71f845b442fb8cea0bea934c59104bd3bae01a80d901a60a9407c8eeaa4cb1f5c932526790661e6c3f09265911a2da430991628957204482584aaa45f1aa43578694a0c31b443bd4fdd8c363f72751c641231534be3ca8fab1a5e41847728ea301b62bf491792638bf218ba0eec0b103b94986367870ca4bf1dac230518380223a8a4cfc0172305009600c802501a924e64cf8939017e24aa4cfc0bb017a267a92ec6411d72494692882e4a4b71a1418a50ed8b1e43b234dc6910d3549663339253085d19fe341867f0ef5495e2468d3e9abb12446ae52558e62199c929c0ef05cd494607782a2a49f19e433b877aa49b1c5427e873aa49705340aa8d72a4931e4477250619f561e548308d2e8d971b34365857a972b18745ca52478bce0e5c14645db8f223e0c36586a90e19174e2e985daa43b1e2490e45db8bb63c42575c3ff21310206012843080ff11fc27740018102000403f486f8b1a21bc3378aeaa48b16d43bd5243829e05246b98231038a3fea920d01b005a35cc03182e8a47f095417550cb810e432a91ec3bd14d948ee0b981b09d7f00fc13081419d7e05028b9c59922e618a291cc67b0901473650091cd151534166828e4ea393472450545d18ee21d9c2e8865e8bb31dc43b386628ba317442ec8f10801b00345dc518b8bc61e44332407981fa0ae48c580788f4b1e9412d4f4f80b6194c2bf8f4ea46f166c31352358f121e0c5525233893a3fb2296c58f0a59359e2c88d66a1c307fc8704cc38476330a421c7851085479638f91e4a1d30e24874436b8db60daa856c03510fd1166392845896db1c7c856447d8db62db20bbc17708f9213e29a884ea45f011491752318e9e0d7a917cfbb01b148b66f8922b98ae11146ec52098c960f8c904863aa453110c62b5225882e1982907c5fb085548260128c76a40b124c7f64f699ed231da901c5930c5547ee7b2851d11a147c621a8c80a20b140c2868aae9d0712546384d2f84923cda682ce8309263412655cd2f18713296652910519553296248849d19494746020804319453e362c68041093a3e343534ced88ce33b27b8c7891ee23e928e7c58500b63ba213bc239027209da8e5c0591019471e1cf8ba09a5f34ac21c8d2ea3733e043984c1d892e122c60e51a18b361efa8c5cee704b53fb68c6859100863fb26b4c58d1ad133266628ccd092233226c1c1170926360a8c0c35f1fd20d5a8a6c2cd1f0d448e1af836d06b93a162c28e849acf16242c18d669c9b16142c585911c99447e6ac84371a9937d62d3912697d700dc77c41938c4a064a5f3cbe7093a124c6fa4be79bc212546ed4be3a23e2f8c5f3849117d5447e88f849d0926307288fcc0b092a301a882c4931abd438602588d0a167005c8c550af8cda1a92850cd3f194212546a350758ee21dac3a981930d5a3a0243ec6431e0221f27cdc58b1dd300d4774826096fb09645be4f0d8082127477c4ec18cda1a7a54bc687152d35de01f8be296e7162c1304b4780b601646bb407ba41a1dac76087710c8a192c903807b05b22d1c3ab80cd1e1e0f940498b729c1b3c34706407b9f3601ea5b9c0db08462dca82ac6b50b3d40de1e988c299f33a344bd4809827208d41c490368e27202438947798ef204ac2414ce199f212446704ec181d63efc7e492070c921dd47e59203019603141668f8704de4154760500da01a131a82ac3df07c20f940498741083212e4829c5e7098d297e85d8a5e9f37179c7cd500d931a148a7f4c12102b13e6e3b58775072e3e5a7ccc23520893e5e358870c9ed30a541838f729e8f0c6c1ae4f35852a0b4276acb3d15312f0e3248b470d5a2f0a760c7710eea00b45e186ad06120d7471ac1230d112d1e3b8876b0ea6064c3568c7687532d1c76a83a89c630a5484d4c6d839a3f625e6c08d0519231e21c8de4902f1b1c1c387871799204e8d185208ce31e1c7d88670874f24bc4b640b3844a08ac0598ea686cf0f4c363838705f2231c409881706ce084c1d348b998da38c445c8447088638d2755c41d19013a9612b82ce92bb3b44858426b80ba09aa497c92f07862572747c60f21c139ae1ff84b89c671ab41ae4dd387760ef44e24dc99b8a374c21b8dc89b3f01140694d9b814a0b426b1c28d06e60a1a683c33f19ed330e11a892e97f317cc3134be1812a0a1a5e9c15906a92f0e2f98b958c4a15ea5bec95f00592dce2778522967f3aac7d2475d8ee21d7431181931d012b7e09081569567) (ReplayFast.packedGroup 6 0x21e443183e507c607c44868b7311f61cfc47b8fd5097a242239fc6d10e7d20f64e584f111b24c0c47f823f02da24743c18fa510ee228c43a83e507c607c44868b7311f640ec29a90e30d861b3c48c883d12121b2447b85e10e7f1e4439f86071f291cfe38b873f0e760ef4345920b11e120f636784bd12311b3e1f083e50d8e1b1447b90b1121105b61f283e303e224345b988fb07a614e44e584f111b208fc98188ff2076038429a878d16861c7c472877b037205b448c87871f1e40f4476416da0c21b3c47b890902da402a387c9cb09e2236411f930311fe0384387875f08ae2114804470f91b24c0c47f89cb09e2038411f80e50e1e113430381f1121a40ec7d2887510ee21143e584570ec620f448e878d1dc920f61f283e316e623ec27881ed11ca468c48287671f2a16f42f090b712311c3e98188ff11b2038411f89cb09e203940f8890d07be0f8c1f280b5017623945b691a3123a241438787831f4a21dc45184490c0e3c0a224c3e307ca112439d84911cc107c64e584f111b208fc29f930311fe40ec07084c9083a07c430380e5089a02f48f588ec81cb20f4420884510f6039422b41f1a60623fc20e89cb09e2236411f903b07c607c49528fa510ea434447680bd190e0afc63252a58efa1e1c7ca85e11231434698188ff10d22cf447d829505a907c646c823f2076009c00d80d501a607c477249cba606272c47f41f189ea4c0c47f877d0ece3e94718887503e223ea4e5c8d9004e006c1f190cd121a4bf447280d3139540ee48a88d905da23b498188ff0c7203841ef83e107c64c14488823f0f124344987891d254a183c2858f031ee202d42de903b167d4c3e98188ff07ca2d0c846890d11f613d410850d18f12236411f863901c2009c1ef801b07c20f8c47280d30a1a02ec7818b3f0c0e01cc8688f70a60b23fc75588ff122a2474952860f004e0f7c00d83e31e06399c71e80d3083a10d4982890c9d572364013801b07c63eec39388e501a6243405d8eaaa61b08ec985c4c311b94c2628d92fca60f130448c53058a3639da981c64b07c20f8c22e5301844a087c10252ff892639b297ec1c920f1118e07b8462a5f7070c0a68204a5f31a0c24052f78482427a97acdf31ab60ccc70d52f38e9a1d1c3bd52f18b324bb27c7c1b90a1a0efc05f8f8e9e2b33dc2498e72938f13d42868505138d143e28782391e294bbe2f985f50ef5454e2b19152a2bb16448ae52cb8c824b2a816c2db205a479a976cc770af617e4173512f86ee44ba975c7c512ea04fc4c1410da05e090c118810d01863aa2974cf570c594b9e2f985f91f594b96359859e9c9b41dc31d8e4ca27b159489e52e3829a0d72970c4371bc9393633382e49acf0a641684a6394c626441c28a369a8b19ec2434d439c9a359c6a2857f1a854b7e35486af0af545068a08e3aa5bb26541de8986a5b741dc33352d9879229da96bc77105c94b561a9815aa5a70a9406a52ada55a323268dc791252531b66368526995332a41948d1a9b6315c46d852d195fa0352967c8f306a94b36330820d0c5e4b2e3c68664a5932bf406c52c7829a034a962c0c70695366e6cd82d883b7076c0898146a4cf1da43ba8664801f0e7c0078292a4cb479c05482e8a2b716448ad519f8c7e226a7a7c0eb05d13c4e2fc82cd10b92196362816b0c72038422b8865095136ee36d8f129b73135c54b4db587fe03b26d8c2991e7d11b602d83dd0f361e6423690f6807300e42228dae806300c47a744dd8bfe13742184d1983ba3d0421640399a320f6401c843f088e36f465e8db71f4e3e7c88e857d0ace370c6df91891a2e16946dd824d058e19b420a8bfb16d249943ec88830f3e467a68cc40b1b6534564288474807310fc2238d15002e008c7d08565007211949654d15a5924b1421f84471a2a00e69628039258e102c68b8dbb1b6609341638b6907ba045c02d881f0fae02dc3cc4d159ea612b468a8dbd2586104c6dc4d158afe3d4c2518d15258636d468c4d158afe34549338db09b6b36d4933d26721ed45568aa87dea5934b142b885671f42005496452cb9b7a36dc59d8dbaa59310fc9638d171b6e0b1c5b4842f08161f5c2288db30f360fe2963c4131b7d4b1620a8bfaa587135c24352c184da0ba20f6c1b9078607b24aec95d1d954afe2b285710d7d4af604a809312454aee4d68dd31375439626b90e4a03f14ec80f52b98f1a3f7a95bc68506353da62898f388e33159c313419383263da226ac5990c55084620e871903822cf426a886d0422212c22b417d82fa1b6c95ac26d070149b625b8408a08342441d987250d7d216e023926c89433e94250885b10ed13567d2904109a94ace303844c8bdf1c942f74e8f8f023a3a664c5630ade1afa5f3cbe719914abe9578c90a5632a5c85842fb82360bea794cf291a994abe71f84451cfd4ab671d84451cf54aae2fb8430a55317542ee857aa2df45bc11848c798ae231c6ec4d69952e43941ab47b38b0635a2060c03b04c61ecc06052a78aea15ac31352a58ae615a4313523f84ae48fa2f8c7950be14a8e368837ca32f40bc1004269a32e09a2950ce89008e2cdc0ae81f5032909465ca87528133094404c87989e9f03f47a74b398b1e2ce4857529f8b36442294ec1cd025d405e2c28b69202e46626c8cd9104bd4a6e0e482450a36081294cc4fd1175)) (q (ReplayFast.packedGroup 6 0x1b540bc48d5846a2912304c51322090ede0e1899280e303d403843a59e82474a1b3d133071223fc43c42f98f1e4052176c54f043e0e020b2c60911050096012920711a90096012890d04b2095412b82ed122a406c77788fd0eea421447a891311f2243c3c48165121223bc75282d1077a0eec17c9149123623846db8b6d083a242a176d01b0eea421447a802504b2406c3b8825704aa0b8c11383b70eea4214777891311f21e24487838302ca23bc17c8d6b1a2e0bb41b388db0736459c2f38dbf0b0a169c2e487e323590d9e80d825504ae3bbc012891304b21dc41718227076e23e43c4890f02ca23bc17c8d8507060f5406e8633047e14bc1cc891706ce0e945ce84bf120d243e12a828317ee025403988db217a179c48b416584aa0e0c1ca839711b6245c85e913300e621e414388ab02c923f648688fc804b009448749cb84aa095c777491d8876111c64049199a2e348c1918ca2922b096412b83af0762089c3b8923e92231c5c280841d1f85243607b864b247d22ee94b88ba92130bb408c470f8d921c3a012c0190ad63e84903825504ae3bbc80d8579241200945398f030ad615d412b82cf0c5500962b5825700323eec9538fa11e060b44012490584b2095c7b941938036064a47fc6c702d21f0c40788ab031a43a43748131218518ee325863a91f71bcc37e877a91ef07fc478c0a71fa505061a288a7007e0502366c6cd0b7523b611082270409145627f85150a122ad2472c3c3147523766338e1503c6334a46cc4ef09d21c7c29548c38b26189a45bc26f01d122b62c683e891473f341138f928c231b24308487b8f163e5a436c66d092243b2420c093248d20f6368837e902b119c25482131e5d1c4636387109003179420c47639d26316a3afce010922387239fc76f0ea91cee3078e7e8e230e24388470f8c224a5c94c469787a61e1434b46cf992238fc21c8e688d732adc7078e03086a388a2b4cc6f0ad2322234bc6391185184623389a48aef31cc6498491193115ce67b849119b915a62488c908a1f08f484e4347847a0d1a27cc0eb258111de1ca8a9085fb19d417e43e58c723dc21f1c4391c210f0620e88ac875308a43bd439f8b222cd217ec11b073e0bf44008f3a851f14cc298847684d709342c585eb218a098a080c23f0201084601a85a91b2107b62d4826a82db1c34048c76f0ea500ae136828280374c0c1e0801b11fe239448e85350056245431c8781012205b447d87170a2e183c74788b70a1e438c48886cf260d05b6048801b078224740158915260623fc47283e307ca2dcc7db890c812300ac0b683c100362474472856907860f2c47d88ed1f9e2fe479a402b803605b41e0891d11ca00ac1e183cb11f63dac476402b878205b400d88e5004e244411c8fab051e24741f183e5075223ec5b98f6b121a23b438a8fbc804f1904697401b82da009c2b983e307ca0244015890d16e6006c48a8fab0c460a8a00dc02b121a07b438f83e307ca13bc10e8905012213c45b988fb0782239400d8911047205b42b485730c9a151c31588770f963da4478807b1f5a0b3479b402b81221a5c3a6802b1fc22452015d30311fe006c04886970e8e0f04472891109f205b40758577005615a42b9864d0c721e24315821111f63f3c14a8f5d00f6184417146978036244498188ff07c643321efc0930831006e98188ff07be243420e83c111ca00ac00d83e307ca1a5a048c3c111ca4c0c47f802b00360f8c1f2809107be243420e8697920a130c25d88dd02b2242409c8cec87bf14640f640918782009c1ef801b07c6024406c8f028123244498188ff07822394286816d0d2e23ec0dc823907be0f8c1f2903d1e06245405a86390f12151c1088877121a1f2c38f84ef120a108c822809111b91a5e075857700563f3c14a807b05c63dcc308c26d062d0f060b68fc10781114e32092c0878315a42b983c120c605b41e082431ff10f06476930311fe15a42b98915078218ac30983e316da1a5a1e0c9150ad215cc48e8629260623fc476861107c60f9422983c111f62dcc34bc6971219114e0b6930311fe009c2b983e307ca383c35c82a31f5a1dc48d184528d734c0c47f83e307ca2dcc229c41d121911263ba82e487d71e1c2a043e19cee38e40f8c4371cc507b61f183e507d505b60b68641207505b698188ff11b20f8c1f2816d11f62dcc486841d03e207b405e902111d907c698188ff02da23ec1f283e316e6243420e802700360f8406a80d31f9a38c411589050ede12e448484671cc107b61f18c8082db05b4488930311fe07b4755891c83db07c40b6891111b24c0c47f903b004e006c1f187171ffe239406982370176145c1e181ed19061f2420e88150d7241e448641f182da244446c930311fe40ec755891d261a13c41e9930311fe038429a83e107c60f9438b81f111ca06e41e181ed0f92205443487a7167a058c48686b909de1dbc25c890902d64c2a0f8c71709e21e5498188ff01c24c244868905083a2cf443688691082212c45b84570ebe4134224416d91b24c0c47f85770ad20f7c1f083e307ca08fc4e584f103e224345b988fb0e1e05b448e87830e2e3e9443b88a3107a114c39f8919120a1adc348873b086e38b20f6c0bb03d91cfe81d85e120761c3c98188ff107a114c3b189cb09e2236411f816d123a1e0c7d288771146) (ReplayFast.packedGroup 6 0x2d9c45f8bb500162afc8f191bc957f00d41b186df0e162bfa55ec13115c9002e00188bf176a002c09891bc8017000c55e8b67157e2c440d4870b1ec5000e00188bf176a2d8c56487cf157e002c5608363158e2b4c3ef82b723192b4e02188272181002e24e849315b246c4569400396ce2c545dc800b117e2ed45b183630a6e14ec00187cf16022c3458c84c70dbe449a58ccb1f06c622fc5da85370a7614e426385210dbe1c143978f8d16611f3e45f91e91769000e5dc800316ce0d8c0c081a916022c343e7912521591f3e1b18b1f0b06360c59591b1184a2cc43e78b18962b2ca445f8bb516c62e2c2c8870b23c62c4e58691b7161f0d8c6c18bb1236230945e087cf16b52c263ec879f22c52c0e1b18b4917261644234c03521a500361b18bb9001a11a48564aff9772002c89342698bce1c32127c3db049e027c1344afb822a045c5ab843717892be63cf8b7e95cb22fc8de8bb4958b2c14584843716251f3e2c68ba4893f15bc35e44699dce2c6a1b1c36315ca1f3c572836308d20c7445f8bb5093e2b1c5608ac5067e19f455f812121fa2af474f8b10893f2be4572800d17720d8c57f849f1d6a2c3224fcae5093e0d8c234831d0a6e14ec19f8b7b0e0a131c5a881810b3a2c6c57d8b7095ff2ee45728003093e0d8c23485370a762c645958b0f00661c142638b230302167403e8b1f15f71ec4249882911692be6572836308d21c0c2ca8af916462c6257ccae50b2a0d8c3818469063a2d44591833f1d6a2bfa572cae516622e0419f846916ba2c540908363063a22fc5da81a921fa3d8c57c870b16212b961b185370a762bec58e834516062b943859056963700d402c807c95cb2c741a28b0306c60c7445f8bb516222b940ff906c95f722fc5da834106862bec58d8b1115ba07fc76e4b1b86820d0c1b18b450a6e14ec5e3870b098d127e23291b1236a127a1b1cb4506c62dbc5af834116352cce01182a286c72d142348b4f045a1ddc599800d04ca0dfc41a83629667303c2ca8b4508d232cc5a7446988d20ca41938b4506562cc458d8eb515f52c3e45f8bb50a6e14e45868b1116662b72234c2f708d22c3a772c8bf233a2ed2587c2f7161d3b765a2831d178e056a587cedd161e2c7276ecb03168a3ad45af4ed38516103c3664b518d7a19f45a84cb38e02423a5a2cb4519653b3e023809523d92d167678383045a1ddc00685950e02303c90b8b449d9f3b3c1c183629d9f0e0c3bb822d04ca0dfc5a28cb399662cc419b8b1c99670cec1998b80968b0e0c41a8b4516320c7c58e4ba5866232ca580cb01008200dc55f4b01960a00cc564436386c62e94580833316052e9619c833f16bd0d8e58d8afb066a2c7217dc36306420bea587cb0f17020c9c5ae4b0f865e0d045a8449f8a7214ec24f8edd174a2c3a5d3c66d0cde3b3c5954b578a7614e45ab8edd174d3b3e6128b1890df0cc44374c0f845a088c3808f63082e06c250dc50709e6286a5e3d1e115f5143e0b5850e974b2f1c1a28b2a893f127c58a8afb065e2bfa24fc49f16ba0cb459849a58ae2159c31548bf917e2e9421a8b8b134a22fc5d2843d20b62bba45fced3117d2ef62cd862a8007016402d8002971b004c8b64b538cda19bc5c68c2516a5269645f8bbd08762e9245fc5390a7a3c6c5de844715dd22f66078970902b22fc40e88bd10c62052364c6c913491ace35986ab05553b0e8c585e322b2245a755c66f0b0e1cdc2f686a511421fac3fe800e9d531644021849122ed3a9e611831a9d4b36ec1cd4e9f8e0643fa35fc5950d7d2b8e0368ae29d1f1e247d7472b83a61cac86784850765151e28585469d0309047b6820081eb03d40164e2d819e031c3184473814a11ca23ac11708e9384638f87529c1f1db43b5823115fa23f2701c7750ed61c3245dc33304b91e9612687a48b9b013c87845cb8b5e09542ca86fb1d7a493c30082aa8aa317342a885ca8b6316c492246119176184268dc095248d006e00d8d1a9b6f006c976410d803604326d8c01b25e1361600d92de972b006c5ca4d73803641ea5e1c01b178535ae00d8db090b7006c42d4d2f80364aa2676c01b24e1094600d82508103006c040472380361c8a369c01b0da5074600d81d09933006c8cb4c9380364a4a643c01b2481174600d85d09907006c8184c77803640ba2e9c01b0ba5176e00d85da8d97006c3654c738036492a632c01b24852fde00d8fe4973f006c9174b9d80363f725bec01b16f92cfe00d90748167006c059475d80361d7259ac01b2069008600d80208caf006c32b44d18036134234ac01b0d292ba600d8ae88d83006c36040e78036039a55bc01b173d0c0600d83009523006c7fd4a7380363bd2522c01b18ed264e00d905892d3006c7ed491b80363e0a48bc01b1d01245600d8ece9227006c79f475b80361d6a487c01b1e65243600d8ec29217006c78b420b8036082a484c01b1e21241e00d8ea891fb006c7534631803618c22bdc01b1d3d00b600d802c8557006c2bd42a785560a9c7fe42ab9a1a0aac61d48f98cce34649079252916f1dc4332478384721e0a041c083116d0f0628083c08af303cc86541798af205e247ac04324d123be2da926c8f6716443d948e18b0a11aa2f8c5370be101fe0e6807e91b7006c0128d7290fb08fc59f47838f0625a20c5c235031503b643e80ec82f3))) (q (q (ReplayFast.packedGroup 6 0xafc6ac4685857a0a949008afd01aa0af41a485f905b60a949008afd16a608340868013002e012c06b89a50c5a18ac2c9841911de1a142568f5291df3c4c4e681fd157a117c477853c8d0b3d548e643b3895a3df2106c2bd054a011410683b31dde3de477043b3966e3eac08292250c822bf40228c871e262b0c0e5812504fe0ecc3b38664841b0af40228025054a083461a8685057a083461a8b5c841b024c15e8045054a3b841064b639636328a106cb0f057e0aa415e8045021a00941528d0f04fe09c413d92d10eea1dac008820d0be647e46c2870c8d0b03ac08280850fd20ba401681cb0ee21a125aec04525a52cde3208afd1d6d0af60868b0f057a30ea4a8c593004a190475c865b24ba173c1138950961f0434698468596fa0eca15dd1bb021d0ae6136839a856f029423481f900d614ea086c2b7021a0aec70c410d804a0a941a485f9161e190415c8f13021a164c32d8b371d72089c3424b378cb6164c78986410bf200942d7827f055614dc21181c701ad227e2cc922683a712745ae410d86920ae40528f13161e19042fc82a5259619943ca810d1ef23ae483b8b53044e08848a4862f01ae3b842b3804b040a3b84022899f0a422dcc44f8f52821b2c3c1a482b9056e0a9496585f90c5e166c6fe92cb0bf218bc2cd8f130c82199416d810d08324b2c78986410cca0b6c08687950f222cdc8a481d322412d761a2915a83a70b6c57581d3098e243c1464b3788be3df42568b730a422d7a086c0a5004a01140318ee1005a036408281cb19060434748853d1c1e2c72587cb3701d60d242fc82a5161e470c1744b0f869217e4152920306922cdc15b82a516ba024c14682711f96024c78982dd01d600947df8423021e090c3168f57134a42cc5738db1232a106418e83971bfa456c2638db50966452455e8b0f1c292c6658c8e1a96bf385421a8e0a96bb3f2459b4b5b8d9608c259bc3490bf20a949018b3696af1d243bb4b37854a0ae41a480a516a60adc6fe8b37050e0a9415c8349014a2d4c59b8419056e0a342dc82dd05b602945a98f13004a18b44d280d7133e3b847dd90911b62071c0259195121e0c741cb915b098e12b42598e1f157a127456e4b37854a0ae459b834885730adc15c8c6696a7013406a46858a6e0aac2d686850c5d2d463bb82aa969f158c2b6856f00364b320d5c1ab0336050a5a4c59318412d1639283b2966f01147704b31899a03524a8c5370555249e63b8142924704840164137826e249c491813f123d249e09c813d125504de4938951026e24c2597c227045604ba596c38714c12cae86d89de965307442754b1f8e46139a58ec12502fd2c6e19c833d1ab52646883899096330d146694b158b6e0c5a276c72309d92c4e5898339064232f2589ccc7065a3672588c1cf039600b2587c435092e39a2586c593221105d60ba812e960f08847f54b0582e6050a581cc23152d2c060a5815311b52bfe075814295f7125460c4aef853e073c80082e695cf166c6db42eb91b60baa572c06b00ce050a571c581222d133e2c68d2486630cc42674ae1804605723adc75b03e6050a56ecadd15c233f424b8cde95c3122c2468ce695bb33846814ad98e421d52569c0f71df52b46056814295930d149194ac5828631dc562400380062b8a2e5c0030b9516c600185b091f7000c47d4ac78006496a562c00320a12b0e001902c9583000c9774abf80064bda55ec00325e52a56001912e821b000c0864a73800645ba4c9c0031d2d243e00191a8917f000c95b48a580064a5244ec00325411f3e0018ac28ef7000c63244cd8006133233fc0030cfd1dde001924e8edb000c830475b80062cda0cac00303291a7e0018b2c8d0b000c45245b780061a1229ec003213d14ee0018a728257000c09545398006264a29bc0032039018600180608a4b000c7bf446980063b321b1c0030b6d09a6001875a8463000c487422d80063af2114c0031d11088e001877a8287000c118406583921474821400382861b7c00184171772103c5cc806506c62de4594414380ca000c20b8bb90b0614dc29d91bf161a46ac587406597161054001400b83fe4b52001cad10016000c1c188bf176a14dc29c85210286104c57080648287002c0018b29006a0e0c1b18223073e1f7c3d78143045206048a18b0284531db43bb822882870d8c0018b2922b614e429b88bf176a1484397800b07061db43bb800d093a050c0c0822984d23d8a0a1c363073e1f7c3d78591006a11a48a1889d236a050c58342238a7214dc45f8bb50a421cbc0058003165200d41b1853b17262d4c2c782610fbe1f743d788970d3e1b7c37284c7177206042069143170500363368ea88017002c09887cf001a2c44577400d8a7214dc45f8bb5001604c400685230f9e000c7728383045a14ec29e8701098e2a5487f857108563c0a006c003070622fc5da822d0a6e14ec29c8ae70e9e1c0429286bb152a131a005c8bf176a467445f8bb52362000c59483630a6e088c11485390016164429085230e9e075c10091d9158a062457d8ebe80172ca40018383160a303c0c4800c8007002c55f8b1f0826000c56e8abd16212afe001800b15ba2b045b38363157e1b7c385870516222cc45d3849d17d52afe001800b16ce22fc5da8537044608a429c91e3162616242c68b2f16621d3c5d4400b8006) (ReplayFast.packedGroup 6 0xf044fa43479ef2099402a8db5141a297c43c834694332db450c4219843228323c1c3c30f053cde33d812e9e67009448440af815e10b2796c67b06b93ca639b8c188193030c064802c9b1336247058d311c3610846694f25a3ee284208cc05502313c5e0bd8c7e9e23046433243658d8e203c455836506561ba2782c7870d3247bc5ec4ef5878627f2777c77721fd27ce33d8160831b27cc0c64ee5829a3b760aa802c9d9b386463384451bf937fe24e84951bfd286e0a9814b0059285630b826284d719bc1ed826a934f269c50d8a148e7b281c505897b141a1cf45004ebd804a081c104804718ed3ade1e389ac9d6b31dc53943bf877e26b2359c6f50d6537462cc86b697fb371c5fe8d1f239e3742754c907005a050c094838080ff00b4398807e9d3f07449424e9780461cc2748c35d1f220c6a00dc79124ce006c2cc870c8d672b04359400382123cb40014e89883216c41074e0f9e5230ea6fcd2291bd9378623f81609b3b1e3432e877121f535b627989d29a7f158c2b786b6886702bc0e884329a7335c421b8d789a5f016c02c8d6c9a4b00940164d0f8cde356a685c601044516b62d686dc99670f2c51d49c58eee16dc1ae43c7878a0f1c4e24b63820a32ca58dcb6316360cec67b4d0382d2444c85d4cfd83520e6a670c5930c5d337e5c98380999702b41514085810a3f42659c103045215ea5cccb991995195e0a98656993f2b043154c95831233d2643c2dd05051ca639287291a5d320e82586c88c532b043144c7f8186320a32fc78d0cbd2b0e2cc913d0c51036626680d8803b00745614003800610224cec67f1ea522de3b388b68f8b1f14975899c98fb1ddc35e85630db931b65c98222803f007400f476d8f161db20abd0b302ad319616d83809867190401287910d96088a617cc3b22b631ba612cb8b0831303e24c8adc965b2b7424e8e4a93670e544d9401f8026007a36bd01f0dae0aaa54fcb2d153d29862b882a2939f29844e78a9e97d741cc7be4bc7847a24925e2d25518d9297e431880f21ae297a5e0c7950cc92ee61d28418976b1c8c9104bb18926127464a4ba982563d4a5d3cc2b186612446174ba58cfe04ba5cccb990932126c6f04b999bba12746fc4b938db21b541554b8b89663df25c1c78b004a1bd44528d84970305fc2664b7b8bfe088a5b8c2a105552dbe39089d496cf1bd437f822296bf31fc2488c7c969f1b741114b25a4ca0b92587c5f905552b0e011817e831f04f40c74a95865e3132535c5af13b3083c1cd49d58df21c2411149cf8712263a4dcc3cb132926ce110822b160206c24bac24104012546317871b055523be365870c90f706640d181428323064462b4813829a039a3fdc5bb12111ef65608abd0c5d1b8625a84188d0b106425684c68cd7199c78146558caa319a15dc2bb0ede21ea32ac0fd18011946012878d167e197a2d7c419097a0e9229bc5b706f2129e56082aa869312c415f42f5895a0afe46c8522857b2d7c6fe42bb8d6208363c58752803f007c643410d8ede1d9c38640559586043410682a500aa3bbc2fc8951050d043602a820d057a0a9408682ad809a190457e8f5e855307f40fb8142821b015408685e50cc20152086c2bd00aa0834152810d0b2616bc32d82a901ae0ab416d8348855b19040128f611b6e3c4c0e385368553009407582a91b6d043615282bd055a035c02a864115fa0354025820d004a2d3c965866508321d9c3ca810d044e088407b8f21040a45242568812821b015432086650f2a1e443b3820d08320a9415e82ad01ae2bf406a804b0026267c0868f610bf23c4c96681c71d22159c15d81fd02862a5425a831723fe05fa15dd301157e131c57584ad2292468c7aa8a8914f6433454342ad857a01543208afd0c9a083408682a501f203ac0138ea325ce3efc08792cd0486166406c802f00960ab46958d39193e127417a88ac855b0154965852b057a0a9402a864115fa0364025820d08320154965810d098e12b47aa8b5c855319047d584230a6e3c4a119c23316a501560868d3100aa0434477405580aa083401282a5134a0a1c2c9862b0bf2244a02ac20d057a0434152868501d601540268233055234dc15682bb1a150aa615e804d01d6083408682a505520afc68782bb814a0aea119d2e71779015602a8b0e845f155c2e34055821a01544774057881a426202ac10d1a6208340868bf1054a0af490089a50c5a1a14973862b0ac616642c9820d083203ac1738f1308463d5c087824321662bf406c804b00ae015401783ef1f7e15f4132810d046635046a38ca1045e079469f8975095a062413689cf094e26e2119c2a50c5a1a14973862b0b320af4075920105ce3c4c39087550f161df4106810f04862bf406c804b005e08cc7df80db0b2615f407c810d0ca210d46518d5b1a9a07941a1822f229227544ba89b313b2132c6da836704da29aa328cd611aca329c24e88b505eb20a43fd82f480af2af43a684b306f22c5436e839706bd015615e82a524022bf4342820d01d6043c12180d9009600bc973862b0b2608cc2cc857d0c5a1cbc0868d3d17e22c9c07c8b251aae328c6ad86550ca212741a188ad1f1a3c9441488250dc2015c02a87bd112e076c352866b1e092d7654783cb13790ade05282b720d5004602680d515fa00447d046858d0a2b0e0868b0f11df)) (q (ReplayFast.packedGroup 6 0x2a841e589be953f2a7c51a4cdba2d6309a373c7871f621e1c3734cb999b60cf41928cb899b7336c1918daca2df24243a94b3f81fa3062331c78d167e198a6c5cd8d1b1636628b6c0cf018e459e47e8f5a95a302a456840d1802e03424dcc9b912e1267600b899ca2b30e2452c514f896642fa8a5ce71092633d289ecc89092630b2897c38914b9449e7a98be68e5b0eb43964df79bfa382c21b8e189bd311f42634ddd9bba458a685c1ff1fa5270e685885c936f26dc4b883891385317e05584308cbb00943c6865c98b702ac0a14447888e316c22184451bed316e62f844118b5379e7a68c23015d32de1958343196d375e6f48dd70882379a2ddc76f0b7537a66ef8df7086a37a2494c2371251449645486e69bbb49ac4494bf7819e031c5fb4dd79bba10ec6eb51178496444e26680d2888f377c6ee844718a1441633f8480a1f71ddc94550ed86ae453c1af50db829a09a286cc6411ad5435e291899d11b1434e39b8bac8c2f185c12f50d19ed6376245ec8bd1329433621f8de4926302fc05e8930a197165c7d0472d8c021cb2862c1ff01ad430e8ae8dc488d3095c02580a511fa11a2860c69f0555039620e80e101c942fe11185b10db942de092831a8d4f08a422a46a18d4e154c35050a18682372a35fc6fb0de208c43bb86be9bf337e46ec4f89867e0ca468b46958d2a11726b6cf890411145628a85071ad90f0e4e18a7507862a9a1e4c3c9145d427e1968da0a13b26f454783c314d9421653883bd154141ee6d29063865a334a723cd530926328a683c3411a0d2c6658c8d30994b3294850443d9c8e418c21e475d85322e4a32ec6230eba197283ccfd11bea35e24e4cac11185182630489c8a0eb353421f8d589a1f343c68b44019aa612446ad42fd9cda364c73182fd1b7902062fd8081080240d25aecb5d140134d665f8d3486070c0c71950718e921d0c636489b8c96226a835c1dd08bd418e22191f0a0c30894947505988be3df282bc1191e9d414639184eaa09b1dd4173504ba562131a822c11905cd306e0208c1aa0870b346db5041824a00b281ec631081e12e27f2c0270c593a4e6d8862c981f103c8584add84520572562c25506e62b1247fc8ff15ba126c6074c558e421a7a3b1ce930ec63f9421a8c54a033161480c825ea07701548ae50358bf610aa094cb3b0ae24b0a092c129024a050a818c5fb086127be4f7852a8ae74bac2b98ceea05f1e2c3864b7b881e42622fdc5fb16f50c3e1878380a05b135c241501f8e0a407689e8962a03739a421c8c90887b31bc21e8e2ea02b0cac1a08d16a017046455e5009887239427e8ce3b1fa23992800d0d9059d3ff601282309ff71abc1184f0d9946356c7868d3c9ff330844894feb8c0217f45b34fe59d263142477c62511dd1bf602186fc9fbb1e2c3aa4fdb9c2a322c0f08cf09fab42643354fd1887232327e7d29103b93f0e08c8fac9f7f0d1c2634d799ae230fc21c8d789f7b01ec55e4fb789ba088a7d7c51d04113eae2638ecb1b7242c27d2c0b105a930ae84c86668dfb00ec01f8c2a8de71bcc37e8ac112c53e5e03d8bf89f2b095c096910b053600b27c9c2cf0bf2230a359c6ff0d653e3e34a84609d5729141744db7a5ce3eb403d86269b6316643a48c9e9b53158c93d4cd797262fda38cc5710e3132fe66b833f064e32fa66bcda9065a335a573c02515cd35ce1958eaa902b13f440a41338efe04ca64cc0251b6d2b8e0128db0901b009464c477b84821dea1e3c055101908661e38218831f0e2c0c7490580822b8a0c9c905032535ae80d8d72978700945e149cb8aca35aa2e8c9cb0ba121be24e886e956f009455b4913804a244a177c05505dd0bce02a82f285e301541784dd38e4a374a158c67d05612bbe0778aee97b31e1c5ec4f8d808643022bcc1710af1349626b85650862008c2b384868c3f023c0448d248c33187c30c802505553e0e299907082670e240994bdb8f0a42fa2afc1c7208111b62af846c966b01545ed4079806a01e22b0c3db0ac10dee12c8b3486030dec1804b3f804a2cfa48bc621004a2e7448b85ba9eff22dc6194d819ae236047868cae94bf297c28889d69ef3428c52f89c89ed74b846f84f69a2160a749094b1b9636437a7b1ce1b1bfa12746694f5f9bb2331c24e8df29e6f19f479b40e581ca112a79fc37d06f6241a79dc025152225d2723ce63191610e471c4c0f891e303c7234f11853a0b4276acd2322ba37621e4ca8f079226f2725cf5909dd2fde1bd8bf69c830e2c5464e119be237642208dec9bcf10dc6f34dd3860e0ec2596c7910e192ac633382ce950326fc51a83bb14e1297e2898517156127ee0e5896893eb1d644f7ce110a45009e7e380271f920b347d548e591ca28a24d3cdd325b126862b886010b5a088a48dca751daa2a0247fce4b165a390456e40278bca009a36bd14b141518f630f878d1236242480f4027804e178e02a878d1e21176e2f1878d0cc2199431e80250bb50f7e1368cf8804f179407592070cc247d48ab8ae7004e44ac1ef43c19826062467843478dae088a013d20d1ef2009c02a83470f1a09f478843479ef20d1c75182b8868f3de41c180551d4609ec1c6827d1f8e042c21188b70c823d447ce82ad0e261df420c83ef12f6281c505834722923df425684ef134e3e9443c887511fe21a44fd89a113de) (q (ReplayFast.packedGroup 6 0x12ec1db492f93b2290463181e701fa24bc49b49d98aee0e9a1dbd059083103d616780f5076e0a5c76e49d38cce3bc20c9c193201d27467a081dd08c5265e6c58e5b1ca2108467446098c120a1c166800909762cca3bcc4bb004a1e3c312920b1f0215343bc4609801200943c78625050e0b3c136827105ba44a4484822305ee3e0428c841903ba117c5c544e5806e01045ee44e184ae09c416e8b5a88073ef43a6918c841f0b3408541479a962fca004c20f14d2100c1078295052e002420c85f90e32258c0ee866707fe03dc726838304da051c1cb84c513aa1374270919d0c1228ba0a3c797098e42fc272890e8013100c10785f9059a189c4b1857d08be1064143826f05b60ecc7be84a3097a12d44ec831d087a0a9429591f903ae014400486c10222051a2bbcc0901fa15da304ca3511fe04c491a9228818318241044009994a2e9c5f180fd13a200240604403841e29a420c820f0bf20b3412b89d303ba199c22d871f07fe100c4ea84c70352265c48749d393a610643128287157227544ecc4190b7201bc22f826d13b1274e10789d314d30b7414349d3841e095c16684190c4a0e5414383971c3a131c0378ab90b7247645ca834d06120144360499780a23a7a3dbd1f9236d18260a681550d8116be12b82db04de0a5c82043eba2a61acc8a8420f87d63e1c10782cf07d61c648a980cd054a16bc21184191e823eb40758ae307661dc429588ff076a35722d7c20f059e0fac06680cb14d60a941a9834d035214ac4688423075e3d048a48d5d09d2274c8de43eb87d60a1a1fdc0c7019e00b21f5c20f14d60b3c1f584190b7216bc7a0879707662e2c56089630b720e942518f4100de448c1ae9149063a009415287190c4e15f430481d7018e033c0168111028e32946c5825d0fae1fac4598e2f1cd22b2467541479b420ac40198135028e356c6a987b70cda0fea304d16b0a563a9c8d8860887d70b3c5358303a1b63802107c2870c4a29ac6db82cf004a29ac17b820f018e033c86d835d083216e40378b95061200b217bc7430e921ab484b420f94d6189418e82cf004a0a944e08e0108320fbc2dc8ab9172a3d042d786ad1c660c0c34386812292083c17b911109e22af431983eb1b16478c652858504ba1f5c3f588b31c5e39a424e8cea87d71c4c54489611b422a341f580fb108621e457b880f132e43a45345111a362139c304c609240138068b581a908a929ae535828696673d0488849d196662f8c4748ca4938f271c4e84d619c0230724e8c9d10c11352e6a582151ac147c62638ea523e20e6a914c9810a1e28c21bac375073529ae20c806f0b723d041368a6aa44f3d648c3856f09d948962568484a4431c6c908807f0a45485e0d48af2a41f0e441c98ea4a4172e5448486889d4b3a942635209a422495421e4449844e0884100430f88920c3a71ac2e512260b8c3ba877111b6048471a4e9191b60b9a6d1c0ab0e610e06570815d120e04841c0430f92260b8c115830f11b5269e363869686530ca465148e591ca269c95d4da197e23fb46024cab91a6357a625ce17180234c480b8e0691cb239495d43e39956312c6d0843907c60cbc6d142b199ba457465140f5876e3a42078c0f101e9072e7b98f4d03960ac2903c1e7240338e48ae8d54a33b2c645e488d28e7f1da439f4e1d8e921d0c356919c9c03387466a84931c0146e68dc8eae9d2f12047a98e971e61425e1b18b9498d714ac8d38975835225d2614c3e318522b2465543e387c631aa46bc8ad0b1a425a469c8d711a547e60fd81f50285339e19f834119cd2b8600a8ae0a3e346a4858480d80a220328f7c3ff098d47ae707915d1bf947a62c7910f04c5478e71d8e6f092239f28f0c3d707ba38da8ecc4b3095a10143448b94a3a746ac8de4f81804a189448487549b4334ac6d0832f1c091fee01286250ff5393e6fe915d1a6135965478517137931e6483838098e312b488247fb8eaa1dc43fd40718e3e3e040b084e7120e0744038873098c7318c63c928918e11ece3d9858f0b0a393a6afcd311fda37f26aed09d1ef23072605c4fb0c21301e6038d5f1815351e63384431bf9350633f8f58983b34cc8ae8e009817495c6a349d38a22144c27d89d2980f35946ae8d408ebf1d7c7124a41983a301c2468c0a89ef291c27b8a40a38713d452049afa47a2a3a283ca430a1a26ba279c4f30a0e2942842d085146918264e386089e9709047a551bf8ed24632341cc23152e1a0a642c5050a2626c2341c3b1075e1a0c64249d189f6144c4e851bd9cda39e42488e38a377072427449d793ae13f44e851b7802649e28dac721158d46c61a68b0311fd46ae28284fb149946a68d48a969e9708247a58bc8a353308c7684d5f892e122c6af4cd1907e113a614cc29087233428cec5b11729465e3ee881b07a1405601e8c3a91af405446b518d8ede1dd41a351778bee4a12581cb0322153cb654b8f2d090d3d6e2498d529c874aac291843c96332c646838d5b0686328a2ffc5ff1e1d34165488f5a99f7035c0aa8ce383f22cc24bbca3913ce276c1b48976966734147218cfb0922338a45fc601075a2ccc45f516d8e4613ba741d16d1d012ec66a88dd6974f2e9c5d88e8318f12eb60198bac9f6305240a781f511b621ea6d6c4af04452a866ec84911bd50f2e1e58a069353251405d89a88797) (ReplayFast.packedGroup 6 0x1b7c304861d0c4a1cbc00482a5004a1b2c382827b011e0c3c37e82cd004a29143258a411c6a19a48a48111163227646c08f0d007e47a412746fd8c4a182407a80090c3a009436584c10e0a09ec1cb830f0f161b7c3258625004a291433487710112023c3aa82cf05be0a5c333861f2442070c36681fb163236047868fd10dfa37d2366c89d04010c3e3668ffc81eb03d4312800901261ecc0d7827b011e0c3c004864904f641dc3128025148a02240478775059e0b7c33382970e4e1de45e1867d2252241c47147798eea1de4908854d16f91ece07a86090f650c3e1668025148a30d4520830f01a6073c1cd47b3801206bc13d80250c4a2914340c4c7011e29ac0bb82970c3d03d64a58009004a1e3c304827b01ea44a4495807f09761a0411082e88d030b3c33387270f1e441418e802501ea153c278874f059e199c39382a5201e383c34087b30da71b4c12e494b801209ec03f8009035e24ac16786670c3a189421e80250e8e1d347df492b84f641da406c02522d633b23c1c43d03ba0b3a304c40f00110c463c78f7481eb18743128b9320e21822038c91306222902004c00900e2230c2c98bf90bf209f4172407180e23eec0388fcb0012175c07a8025172a0b342f3827d00e21e3c1528783101a130c3a7867d0cee0bb41cd480d80e2130c07a80090b26175c012890900e21e3c3aa82a50c3a0b345ca878322d643f428c85e704fa0e6c1b08b9309761534241920b06de1334069802f101a2c64517480d994a32b45f1805904ce3ac43eb8b1904b51e0e4e0916b0b26175c01289090bce09f43c783950d5a0e346e9875509e2146422a912106ba3cb425d840d0a9a2c7426680d3005e1e0c83b86808f070c746528cad04b61a1e3eb8eb10586265a07ac071098600242eb8025172a179c13e80710f1e18742c980f507362e4c343874f0cfa0bb2343c02502b601443c7861d0b26175c4848c6d17260b3c3aa840d0a9a0a5c16f80211d5103d60c98009081a175c0128b950d5a164c48480710f1e1d5425d82cf0a320774278838d0bce09f484c831d054a383c340878306ba1a1c65680f523962f8a3c1c2a5230e383c5b0825b0da71f5c7588d7905863944715843916bd1a0652e8a8d0d8e29b45458a870d2e29ea038c00900e2230c012827d13950ec62818ab486d725544ac892b0f06252a186c4c706d60e6a127cd991cb639a402e85a9049d072e0f281e7185901c6004827d00e245340858071839601c4012800904fa1c8484d82cd038e18742c985e70bae2e5422c830d12ea0e6a0e5c0710396033c06382cd0c0e00242c980250bae2e542f3827d0b7a0e0c7a082e305ca3934520830f044e08843198b6d081a29ac0e7839b03520814278874f163228e44a78a35047e3dc45598a4a839f1ab418492e28397002403880250bae2e542f3827d059e4b6c5b6840d059e0a5c0e581cf035206b42bc880c839f0e6c8258ea483970e5435681cb05d21dd490884c702ee073c8308f2d0971073e0aa863123f1072e639844880e3002413e80710e42009430e8593054a175c5ca830d0d020b340e58f4d0762308c0e792131fa6148c4e388ff24011a068108070861b2e4c186913e80ff0b3417240718d020e4403f831d00e22a8c16680090bce09f42c986d315c62ae65918ea480e31a0403f800907220c7401285d7172a09f40ad80510da60c740ad8025026e2c644e3867b00e11b4e3a78b188d03002403f85e70d0200942eb8b950b260a943698b19164619ec55c8f55134f41ec19f832719791b4e2f3831d19f91a063a78b19063a41f4469407f801209f43408391071a01fc1668391071a179c13e840d23e101fe167850702b6014409b80250c3a164c5c985d7172a24242918abd004a41dc14b82df00fe103401046818012179c3408a39004a175c5ca82a50c0e0e0c28386d322d6309c4d3874f0cf6480467892ff1c71269e2de8a2f1ec621245408bdb048d1b4e34085070012179c1cd818104fa1b4c03ccc13191635ec6aa805900f11b4e00482cf0bce1a041cd80250bae2e542c9890904fa148c20681a900a241dc14b857900fd1a0601280090bae2e5436982cd22d61ab41ca827d08aa38cc8858681134e2b8e90882e4934f179c55e840d201a254e7a091488da7002401285d7172a1ab41ca85e704fa164c36992110e7e1034263817712a601446b54953804a0d341a58bb51c851b4e00482cf004a175c5ca86ad072a164c48485e704fa1874291840d098e1b4c23c8bb509720d3483b829702f6014403f494f9292253c4a58957134e254a55cc2b11f12393a535c91302ee290209bccf10ff604da283cc850a0d290646d82e293b333cc66e8cb5195e33ac2d385830ac124de137802c86cf08f41b3492f82b614ac47f8f792401207e0aa8eb48ff7322c07e8c128c132af43fd40f597c603f45d34009850e002413680f52251030616682dd01810fae40f8e0881eb182495383eb001212ec1cb82710c122ee4138826d04de0b3414a829705ba03d425d82a50e321b7449780c1213a359460e492f897627641db40f5859a12ec7e5827104da09bc07a835d00a212142d7854d11fd03d616e8297052a0b3425d831d254e0a9438c86dd1eb224bc12280f4925f24dc4ec8c0716c2290412d87dd112e24bc6a3875e948346f424b8443192127662a58fb6926f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54c012865703a2316c4a540f5801a01941af86250c3a470401280f5059e274c51591810e9a011c146840d213248224e9c35f06ae048401281a702a623c414140f586be0d5c09084551fa6028c07a430f8e32048418d89d314960c3c16749d38e32048451f8fd281eb0d7c0a980950c4a18741ab8121004a47fc14185d7242603d449bc2cf11e30a5c49b40f5938223c436088d90a464842006c4c314a2056c032800d14ae292c20a840f059e0a9484c80f50cce274a52bc4c314a2056c25d8065001a1c648b5905b131a3a6c18b91270c1628ba528c065098600341af91810096011c525cf9305191ed665c87b4947f2bbc18d4a2b86ae0d7c090918108aa011c1678283051a175c15582dd0b6d26ae833826d052e0a0c1bf808f120d00360068065131b19cc1368a9c801b130c25d898d063a01943c7872f06be0d5c09091c108aa12147bd82cf0eaa14640ee88c712b626dc70780bb191232440068c6e931b130c4b1ce9b02b60194152896312eb331c6f98d23159237624b1c06512ab10544a7c4130519252609283128763145c1d841d997ae0764608492f802e013c7a3492b99aa34cc1a28e2491bb14ac2908b032345228e84d921a842b085424d848d19dd0196004859b00ca189c2fc84e7a0b60b3a09bcafd05ce23b4069406580ca002482d84c1114601fc104800900ca1e2c3aa871f09ce271c20a84c5026d228e004905b0012166c800800920b600242cd8065004a187436585e7082a0b3c5348abc89cf0e5c032c009082601921e4c3c90caa2582227c415050d072e0e588dc84a3328c6a984951ab5064e10a8e6d092a33c2032c0090b363e8400b807f032609441ca8391097e019494f8bf90c4e1c642fa85f91ea60b9c8d188ed09861482032c59b1f42005c82d82411f220c4c25f80650412182c27884e7145d09460c980090b363e84024828720b601fc012826d00120e6c10482cf0bf248dc3a3874d04a1064e004807f0706064c1ca83910b363e84024844f050d15067318d551b2639e42108cf0889f09942cd8fa10092005c82d83e70c0e0b3c14a83130c1628e420584c3097e141c421844f1c2e19547038d31239e3002227ca811462150443c8877101e20fc864844f135602ec4a444e7945228cc51386111461064e004859b1f42012414382b90012166c82d81932001085667b8e73091e39e20c9c38d00fe0d7410a819322150856004807f20b6166c7d0802f00920e340128287059e005c1ae8f7b04a21da43a6878f0ed6102c2638fe3094646e427389c71caa39d43fd8215182509461b1825105ba27123f1c34d242d1ece8c381c9244d1bf659f8c908da7104c0044697a02e39f2343cc111aa6394c80b8e6e8c1309bc36044618e7e482a03fd1c100130024140807e81eb0a54472407f801206bc03f864b08c203d42f989630e321dc400482a504f61bf430484c1072e0e4c25e8f311d2e24bc718831511a6474c5174609801203d4304809300fe118413d87b30c961bf45fc857d0be6258c38c87710ed61dd415286870976153c74b8221048a0b8c8b582950d2e23fc4ba86d28d2f41b418e86d28d0f0024011808f04f6024c01284c70c6240f4096847b1d4a4b8c88b8e4288c303d403f80090c120e0c23084c1072e14ac29091a704f60e4c2788bf90afa17cc4b187190ee2024c03982a50c9638c43d986fd062a13bc09181270c161f8c05a82cd0552362406e9085246a04044a792bc88c300240d7807f001209ec2308561a0ee1bf2230c00901ea01fc5fc857d0be6258c38c860908c20b3413d8093054a1ecc61a916b03ae342c088876b0d2e12ec5aa848116321a1c15881350ac11a1e6528cad0d0e09722b0cd491ab635346ab8d531a1a1694336856088c30024047808904f603d403f85f312c6009430487b30d2e153423047e39c1e09743eb8eb11af20b0c63d90091c551186011877508c20b3a34bc4c70a4211ec4c6446185be257c7548229125510ce1138461086501fe03f8697001206bc1c9808f011209ec38284bd09820e5c07a80931456092c3f1916b1702034a3f1c2cf0e32228c14a831480ff1a5c00481af011e09ec38283970dbe03d490b808f21e201fc16789550bf2189c2be88d3145e478c7078d790fc641e2515c2e505d20b3422449d981e211824accccf068a381234bc00904f60b944ac8009035e0e6c07a87190d2e28ac843808f011209ec15282cd06f64b6c4ec82e89457023c0448ea11d9e04845e4861f06f6031c167469781ea1c644ac908700121a5c13d88a3854a41dc17282e91146199c16689d9889223944e9cc291bf9265e81e84c68d2f03d438c8959210e002413d82e5059a06bc13d808f1ad6048c174822705ca41dc333839b0456238c3b784ef0d8608844518089054a1a5c5178975935e47aa34bd06d1d7a13c446986cf14721a6c5158a5114ae1a5c51f495981ea4544004838d04f603d4304897506ba0c740478089004a0a9483b82e505d2272c33382cd061e3e54224895892eb0024047827b01ea18241a6831d004a0a9483b82e505d235ac4e58c731146199c166812312b3189c2be86d38da642748f546d38da6383a4aad2db059d253e4aa912d1291252e0e8916c92570d741cd47b3811e187c3bcc29714811bf64e9863a8cd3023c963861e861f0a6c182861e849f443c12e40f581ea) (ReplayFast.packedGroup 6 0x3bdc146430f872a0d7a0f6c00d0c5a0ea417583b31f760d2c95580d7238210f4006862d134a0ea425d81ed1b521b7480541ed801a18b41d482eb07663eec1a592ab134a3d943c791c1038a0c746d4802506c20e341ab918105fe011c8f3828d0b262ba4206853701ae0a9c3678669061e07b2239c05519f10ea61d483b3008e0034316802514961cfc23988d1098e0d2c81e4473801a292c1d4840f076607140a6861f00aa18b402384c70e7e47044d28a8719f22a047b284b908c23a5413d8473125d2a065b6871f1856463c54090ec950f0e344c64a4b87520ecc0238089038a00344d2862d0e8e47ec525852323023fa494890b5150309ec4974a4b801a18b44d283b30752011c8fd84c7181e1d1c8e081c503fe07ec02a8cf908c209ec4b28a6a8753003454080d7076647040e283a91dee10f42c98c211b5200943168909134a2ba43a688a3098e292c876827d1649292e1c68ecb0a6e11f21d4ca81076647040e28419149601541d44731876e0a221d4c00d134a0ecc87980d72382071418e8cf908c20d344d183a90e62144c8de4731985e481c65543a9801a26941d990f30c5a1d343a38523098e1cc446c84b302320ea2398c34b098e0ffc3984a81838a0ecc2638155001a18b44d28a810b263bdc2068c2116da40ac7b290b121da09f471a4a81801a07141d984c702aa18b48e089a5004a106437090f307fe12cc2038b431d5e31dc5408cfb08792a063a6874703f614941434a7b817624fa535c1191649292e1c6828c896f12dc0a1475b933e035c815831a87671d6c0e2838d001a36a44d2862d07661e3c25d86dd1496166c64f4a4b801a26943ad81c5071a36a41d984bb0dba18b4175878f06ba292c044827b011e24bc528877124220b7c48a854d0249294645f82229497274c7578a4b1842164c8bf4a4b82320b9413e83b693a741ac7a043b38eb6071400683b304f6023c1ae892f023249941828d6a925f046417243b38eb600344d28a4b038a1d6c1c6800d1b5218b44d283b30b36308457382271e9a24bc7d043b3838a1d6c1c6800d134a18b4528828708320b7452b8a6b0766274a535caeb098d295e3a68747229e2af2528c00d02320a1c3168f4108320ecc5c58abd13a51d6e1af81c5801a27743ad81c503520cda0e2c75b038a056a525c59304fa3fe2515c0f7121d284e50889f11312284a4f2c26d1bd125de02a86d68eb7003428fcb1913b90efe51483bf13bd0bae3c78519250d0716006862d038a147c0258d5108e62db481582eb097e07cc0fc804b01aa0284582875b12ed276e8d591c314851d6e02580d5014207e419b81970eb50bae00689dd038a147c025800d134a18b4239902b179234440fc804b133e035405081ff24222e341cd8ac505d5274e47f91cc8a3f0714006851f1357182c4ee451f933e26943168317063240ac2398c21011e274a0e2c00d0c5a269428f89ab13b6424412089e51a52484410381c523ce0b9a4edc149029e236c4ed49e58a3e3ec44d549db9792422c0b98abe9357003428f844920c22afc12090a7134a0c643168faf012a3a0425f83910c1625de02a89aa8a3f00344bb851f13b627724f1c28d13c32f541cd49db8c5a1cfc74a8d11256a0e6a4bbc51f001a18b44bb89a5179240ac0068c210b26269484581210c5a48444ed804717a9276e4ed89dd80aa277a4edc337232a35aa28fc00d0c5a25dc01281f503f6147c57089db00aa277c688839b02fa131a4edc9a50c5a2f24090908b205614e461089d38b262f524d5c9dd13c627844f28c0b13b52636136847c92ef26341cd898d001a18b4104851f1636003402a8976931b0034224889d84da0464174400d80ca0032334c58f1c1d07b67078d7104ba1f5c75881ed1c550c3e707825d22ba35e43eb84911d6207b472940f5892242ba006c0f5061e00340a68155004a19a4167829711e2187c1414669a1b6031c33482828e73175c138828488c33b545508df2861f0d7c07ac065001a03d418783e5029202541418269149503d64c68461061e03d451d8df31b961ce46f640f5801a03d418781ff03f60b3c2fc88c314960a1416d889c931b03d41878719001a34445e4812121160a54167909b04d21dbc5fb496b953a0a1207ac30f08c20a9407a85f9246e25d2230c02510910c3e0328625001a0c3c1f2814f0292118416682691c6911860a4814f11b600941678fb1242223c417443e5804a0254741430f861e00348468625004a0f9483e896b059a07fc0258e3504d209c4091846092d70034187802510920b3c8e08df9139a231a187c00d061e147c9088209059a258e0678136861f009442480f5059a0c3a424c3e51d350c3e012800d0c4a187416782090e9a1d1c263834705ba11f474d830e8ce708fc4a643378ce64bd419b833b1a6119ce97a90a11a450036032802507ca0032283d0c31a3d108611f91fc87cb26ac833867320de1dbc3ba85f90bbe31b207ac2a5059e3d048a48de5198e348c6c384211be5003607a800d12c50c3e4aa830e801b02540068065109203d414685bd081a104c84c80650c0e0c3c58d8a9f12d6141c11f8a2d07ca28da424c09501ea336c8e0800d00ca181c14682cf0b7a103414a8297213242543988507118e2a7c4b5823f0caa21241f28a2c861f3d7c86f8a2e81eb01944c6806501ea0d7c18783568caf)) (q (ReplayFast.packedGroup 6 0x5dc32086c081831aec8be867918650196028870500a201941a986ba80cb014438285e512ea061c02886bb072a166435b8677063a443459185e50c360a9426380c1050e103c20a84b904564c0477d840700ca10f413a82bc8183014435d8395098e128c0c385990d6e19dc88685e5054a09ec060840b1f42416c25c802f0412089420385ef0ff60e9c0a38e2107d6300a060c0510d760e542638187004a166418e910d1a7e2c8c30d864104de2bac0328b1f06060824060896286070a9409b8d61087a09d616682fc830f00940288599221a2c8c2f2861b12ea061c295424789ea2a6a0d7c6731469061e45b92670a42469c8d18065209218fc2148fe31e76243c0ce80cf253a03c20b3cd3f221a45b209bc3b1030d01967878ab080a301940288623001901460288247026e105c4ba413780a2105c13a8025026e0224047816706ae0d7c1428121126e4b14491416780a209d409b8247082e499c207862100ca09ec3408916826f069c0d7835e80a309d41818247004a01442e7865b0cb227145ce4051848e25d413a830306ba091c3268065004a47fc26384a300a204dc1838b9d0b421014203816720b610620b3c52b06ba0c7415282cf179e0eac1d6816707ea2a5c22886671fb1101e7bc90a314bd0fd63fd814704b61f5c3ec879b0f3e0fd472e8e5f0b02171a0b3c52b219e271c2034137848e014429586210c360094032827523fe131c8df830302ce0d74152910b026e102c25c88b7044a13ac4e3905b0a56101e3fd819312c104de29588ff1ab90146032827523fe131c181816706ba091c028910b052a2c0a028c6210c3600948df813720c201441d2c40b097104de310861b004a46fc16680cf1c5a39ac8a488b70c82237409b4051859e082483080510a4239ac25c8667080a101c4a54303848e179412391c10606130c25d8bc10832467c8db806900da1edc7ff430386060e941e4d16b1fa6028c050887b08a90e961238303238209d430d862100ca009414391ff051a131c1a5824b069a46fc81082cf0a560a940128d5d04e20b6c55b8229176a271c0ea8143096215dc1d3875e8607009413a8155029a0a1c1468303126d0dae285851713610c360a4826884eb09d404a82470bca130c3108607097e0e9482d91c11f42102c1468287059e005c1c88ad3061a0f24635866705b6243c1b5860b07560c4a1b5c4f30326120c7da88e50caa0daa1d2c275097e025412385e5083211fc16685b9074911fe13a82470986179404a802508660a34635830d079223fc32085e508320a1c2dc805100de2e74360847f0f0510ce04a85e503520a32186c1a918d6082213ac2470bca09d40329267086609ec207891712ea0c32219c2470bca09d403289e083db057487881ec84eb091c2f28065054a0a344aa808f116e09d4166843302b6367c32b80a3076a23947b18d5e8867179445b9267051a023c4aa81c5004a031c84d861f0be2131c3d9903d12ba2c6c23d8e9b145e276c2908b9884eb091c2f28065004a09d421989758c822f02219c5e5051a023c4aa82cf116e02240e2861b098e14ac320843d0f0610cc05884eb08f6187a13ac2470bca22dc933828d011e0a144aa81c500ca00942f884c70f66082483085210972135c23c8b9d04ea3a6c46347b395c243c481e4247801a0196032861b0c4217847bf406580ca091a279c4f31486144452a44f38a0a142c5234247804a091c2f38a4a86b34b14685424786b20d7c1238359004a179c68d9247021a380c25e8285038a25541ab808f024212147f4826913b22bc416791b308790d662798247004a0d642f3810d097a1c6458d81c512aa28bc84c8e9711fd13ce8e084c5098212f42f3810d048e00941ac8ae102b61c647ac8af1051a022404789231a2213cc8de8a2e848f009412383598c42186c2f086cb1659091e2608521048e00942c991530e461c645748992848f0a943d98a810a56469c290871909e2043425e84c523e6468c00b8465090a049c7c2835925464a4458d8a2f12ea3d8c5318a31210a091c6418a2695032c347018a8124a91ece29591a70a42454c38c8025153a2a7c2c984bd0f652a7e08684bd1eb2468a54ec52b03fe0b3c543c6671503071484c4a519b7a38541938d54949b4b3c1af4a4b821a23bc7ee49859a66369c1908dce8de702ac7c742ed85da483a2e4c585130a172227bc6f322a113ce27b84f314aa13f452649d7809e46024e5ce551826355480b8e7491df18743a688ee901b270440643b18a1a0ec217bc25505ed26fe3338de69377009c7cb49a1804a3aaa159c2b31ae507360e68de092bf00944e5492384b2248a3dec257161d1ece3918e4a8c6f1da463e42f589760bd21a4c22506910e1e2fe89a086cb0e1c1b2401b8036198229bc2590a6d14561ea8f82830f061c28a89d68c6b18d431b888289ef13dc52147318b261b3e2eb82aa8cd31ecc2b38f588caf2c6c8f68d108b73175c20c85b9050d0f16528877105be257c48a43b985d22c941138f56817335ec05c8e54838b103c0e243b398ee081a1d4c3c5077226ea0e5c1cb1fb50c3e4df83c5140d07b608e84b8838b1034146400d801a07140f684c3097e0254187815101ae26948e08395004a0ea4398859315d2103421e89a51eb2068c0cc814b02a20e546d4862d0e9a148c3de90d70cae1b7411380208753) (ReplayFast.packedGroup 6 0x86400482710f0508664fa82cd09cd022e10a8219011642cc11983930e120c5c1898b150e4a108c53483b484670854045920d100d08669068215050e022c6898709050e009c075827104320b44004871915cd0866143836d14d20a54563408b804e022c316802720b60022045cbd50116182c10a8219004e015444c89e88117085406282d10466167c12c87090e82108c143808b0832192c0758ab705ba2e9212cd20d073508ce906839b0e1208cc89489ee8467182c7ba836b01f2102c32d42159ea2042c06d835d042a096403d8397071a009c1438265116e42cc4d28a3f0466106452b920d00aa1a141f5425980f60e5c1c687590fee09648598f7b0ea61da4211920d25923eb402684190d0a131c17a8fe3137e3d2212cd20d0eb201ec12c839701160a1c1688423098e148c6da86670d8223c245bc0270c4a410a1e5ccad17c601641e547f7849223740758124879732947748be2842b0d741cb838d241a0a1c7a880db04ca08543fb805507951fde013862d116d085608580b5050e09bc06d8f5101d609641cb838d241a009c4b4830506122adc2be82150b3e0f9c3fb88df07861f1c45e923506ce44cc53388770a16183c66847f7854a0c7407c889905e61fdc3ec825d1a6108562cd8008832708540c9417f80da05fa46ec78f1ef61d4a1e5c97b14160f2c4c489ec918f48344f048b780aa22643db48a5877627f2308c3a90c220efa44dc4b117511cb62db872d0445212677a8a0c90031fd47a7479d87b2016c3ce47fb957a148c25788d88f6f009c50447b38e421e8e3c787528f0700942cf916e8ebf447c69e4731a45a368c46346cb8e9e23ba360c47b11b11a566638dd9092637aa340c11915f919ce34d8a2513d5196e73a8c131caa473c6aa46579b9a37542488dc48c970954037802c8c7f396460b8d59239e39ea1fac3f51e49127e2b1849e8aef46fc25c4219843215da2f0d09f1a550dae1b585e08c7b30645f8832f17f515de2bb89de8c432c4c48c461b997e32a469a40af89be02ba308c9fd0776268a2f8c58d0f450ea61d483be8bc326d42868a548653269c68b83291a6116862d0823b12cd16ee11a89288b6b16d420445a188fe263a28bc9fd13fe2cf450244f58ea616ec8b743c5991e33d40f08e1886170a6415542b39c2a39e473b8dbd0566364a17ec95f055505de50e8a2312fe42a44fc40b982ee0bf413d8095097a12ec1e2830b017205dc25e800c878b0bf402881190172023c13d8a6b05d235ac113830525d10c2e2cc8ab881730bf4028811904f605dc8c5808f012a02e41cd8c0f1b763b4418590d88173014417e809502320a045e08055071a19943c6877d116e05dc251808f04f601cc1c1840f078a0fd402881191d72436459280b90442267c4b28ad317890f1602a897d142244b44f8417782ee0e5c1c982fd011e022413d80510e0a1c2437c81190a222774535872505d20b9411083c511a50bb63a7800c82ef0bf413d809500a2131c0bb84f50b3245cc3a4874f1646145c35e91290cee0bb228bd173071a1ab428b44f5801a05de17e8095050205da271c0d703fa2cc217ec05105fa138c202c5e7097a106414385a100de226c5b742fd80a2101427a82fd0607166418145c784da41da2d0c27d17d610622bbccb31d6d145e6d486dd1b61144608c89d489eb101400642fd89c613d435687430e920d4c2cc8397071a00942dc85110be60bf401284f50b32138c35685b924fe0e5c1ca84c70a2e0ffc34a4517804a13d42cc84e30e921d0c35685110be60d3c02883b9044609f461242fd8b320bf2288c73105560d8c14342fd89760bf227ac405072e0032271c405028d136650189ed140a18444fe42478a16091a253cc3b19220d14616413393da25ec5058133141911fe11f8bc6830f267c0c34405880a12f43c8905f0bca20047be8286880b190495c84048853131c138863c876324ec4a383b11241101602891570bca10143b3876b0f2a106421484d9094e0a1c037840908fe117c839917709c6433a26cc0510ece1dac20c842922ae469c23f84a7897e278223fc28700de131c5158408885310641ca84c70dc20ffc2568395071a01448fa8055050e099492a8dd1234a10f467d83eb91fe0faa202c05123ea1794012918319250fd68fb851114410fae509897c87af035c0258ce2876326244a243ab89b236b2181c9a50d790bf64e286dd094d09d636c88a4828f0144316407987ae0f6471440659612097a028c2a5004a01442cc80650e9e18743a1874900f20a5c13a86bd0ade19ec33e8b570c9646e458f8303028e130c04a82831a3a0b744ed82fd1c290c0e2738fa105ba01241414147804a01e4028859900ca18743a18749052e09d442486bd0cf61d3c15281471da90a5e6c286cb1149061e025815c80f3014403287430c3a188c3a78599004a00245c18f9f030e06042618395012a2c8c273905b0d7a0a5c104856f0cf62d5c31d82dd163e271c5288078830f0194028862300121d0c30e8b830e921d3c2cc8025030e0e6c5c9826d16460bb213ac61d05ee1ab43988284830f18742cc82f70d5a3e84398808f050d051e6f68dd9091637aa060c4c50d75019603284f700a1019602880650bc2196c32c90fa80cb186c0288599018201940288599051a023c04a8089004a071476186b7028e05de4ba84c6828f))) (q (q (ReplayFast.packedGroup 6 0x12e47798d11145e3d7c02390f088bb0094112821f045638b43664279895a09e2198cfbb039a1c64048902f098e3bfc0b680dd01ca3b2c54b82799bd637646f98491066e28ba0b6c0dd0e32073413c8e9b0f160cc40b643eb9452424c519433181ba09e474d87190d521abc55b80ef004a29143c58f07039a346415d82ab04e23b4a15dc71d1fcd09e67dd89e5039a00943c586d10e1a1abc15d8745121209e43688bf71d2a20f215dc1cd0f161b4438686a90d5e009452282228513262c7208a2e81bb0cc428e8289039a1c640728355152e03746a1831d03ae34f46a98ca3022e124c60d40dd839a1c6432883eb066214741448355152e039415d8fbb01ba0a342638c0f2282264206ec3eb066214741448355152e073438c82bb051a3eec26382a522ba1c640e6802500e6024c6078089011e256c4e78c770cba26443c4914b054a45742788445227a21f40fe8e2d01ba050a1f5c3310a3a0a241aa8a970e3203940e68d43063a0a940eb869507d6348464e43eba2ba33146238dda86631c6414488ed0eb20bf635a86ad156d0a260e68025029a1c9406390db03f207cc29c8288828303c47d940e581ca47040728051019a112487c87f281cb039416c859d0da5039616c875909e2024477f87f507ce07341528fbb0e5e075c0ff86d31d9215f42b28f0105fa3674205841508ba2c6407284c709021b7c343814106622f942968c18866300d413187dd112e3b0434b8e5a8283356c5f88bad194503960668b19016a009415281d7094612f471684b9152e121c1ae8111147203940a08d571a9a35645f88d0f1a92345c2df83db0bd643dc12987d28283050460a8c0d17ca2fec60c8c170b7e00fc1354141806a050480940e592ae28f45278a53130608ec07241418ffa1e6c3c283eb1cfa33cc72b8dbf02820cc477688c887d700d42df90f71cb63964728826b1b650bf677f8ec91d8a0bf2185c2db05a10bf601280cf018e23f43ac8091211a0aa446d87f708ee1ee418a41cd8e4a07342cb86d2839b1c640e6875905fa1c940ff830b019a3bfc7dd8b19145e423425f86a285fb0c2c38c81cd0eb21c940ff83eb01223bfc0128fbb05fa28bc26388611c5a2a5c3c1837d1d363d7a3c1c27d1d490bf601282fd0c150c2e38c81cd0eb21c940ff83eb01223bfc0128fbb08ee0d7417eca9710c1073639281cd102600942ca85d70bce200438c8783019e031c813830b18f20e6c35682fc90c310342638e2d0971204e0e6896a8617073401285950bae19f417e41cd8b2a00942eb871905a2073433e830a839f00b4139831a839b09f406387190f06409c0678f3f05a220042ca80250bae179c14c88f1055607340e786d303ba3a6c6eb48018b2a009438c87832322031c06785e709a223f435e867b0cfa1fdc016826f018e009406788fd1ad61fde0a48bca8f071c6416882990e320b4406380cf0bce16540128fbb0e2a0b7c1548e2d11fa131a392c71905b102463b4809087d700941f547199f820142351ca35145206bc51986a314611c563a587450eee4302369c0cf1f4117662ec92828d833c0416a423399ce08ca30bc58b0c2d0086010839a8bfb0a8c2b685fd04611a260128f171d2918d63ba92111b62464227dc58f0676443c13044758e0a2c8a20fc4fb206d038e08b80330b4a1e6c428863511060fe423a841f01c6115a2ffd0ed06ae0c141d689148ba73bcc86790828ac3014416c4527832e4182269c1bb09a513be12a8ffa88cf10747d442178d8a1c5423390c710c2218c4358889042e3cba26ac5f709a913b6004862c82bb002416c4029803200a40ae440586260c540118a6087d7174c10642938bda0a4a127c58f049d0f8671e8e2f087638e20f8c44103e108b61168eee8797088c1b88ac6856f0b6c15b436b806a29f21b3c2ab18aa217218bc02701710bd6311800884b31e1c1b341578cde47a2045c04d259101fe7a8807f072e036c04541378f0e0bd203fc07f0215043e08c8e9080ff01fc045920d021e3d440ab410f80fe022c06680dba41a056a03fc07f04fa036c2c989bb1e9d036e03f827d20ae01fc211827d0116012c90680cd05a24b6c06d85df11a23e84074c8d9138e096206cc737167101fe045802501d201fc087824301b1043e045804b01d201fc013862d00f64b2203fc02700fd03a604580e9004a483406c824307e103660258741021e204c06c40e981160d34012804b241a0334168828701b6234407485b90b3e03ac14c8ab705ba131c8df8689176a36d438d85ff026e096629183e081d3483421182d11f420b7407487592326148c46c8fe30ccd03a6295840b08460b4418e80f9185613a409b865a8117022c385810b0116009c074825925ce480a12cc0270da503a6045827d20ae022c13e880106d6022c7e582d104fa4b6c906839b0826175c2ef827d0e82108c06580cd004a103429580e909da096418b813711ca24aa1b5c08b1f9609f41c6880105a2175c2ef835d1ed20c7406680f908263cac1e58423054a3cd47a785610ee213bc09b8527213a307218bc2d1004a3c441bd8b4505550bd63c48a2284b30dac1f042199ce210dc73042158f161fd48da820c8117042c7a8808b042a086420290b3050e0094013804d01ce013413892c90fea26945734215842a231a119c9591a550866143808b042a009c463878b0982) (ReplayFast.packedGroup 6 0x15450040e38982009c5458a890f1203ac517920d13163d144de8a490126042c21180b511aa0b2c54781b9206629b2015c02b10822a32015c971150a024c0138a8b1206240436f920d131603e47e58a89005608f40b586c50f0a20442558ff310f221d402d88ab108a038a015c38300562392071c16b0d8a08f425584cb0f0a42ac559850f1fe619b42e0803301c645924b8d20d131625c47e5838d1512096452e4971a41a262c7e5898d15120da452e442188422fa24b3c36305562914302496584e2257a353c9a3046e24f22f7d0ad006a455222cc13d19ed095e1468701251619dc33c86bb0b2a23cc8ba8257014a179422c8283149a012c86d8bd3023a047c64382db0446050c7e982490f2d116642e85ef08b2087411386a71499095e12b80a5241a3f4c2628257241a029435d8a4d0b2a2f34069425792ca259c12b80cf014a02548b3496782a203024b2d20d014a035c06a8045051a1c0494586bb0ae2116442e4963827e1a6467b4961802a45a24afd2511341256e2cd80b90519212661182f9169621244d145c5a35a1712170c23505c11bee00a86fa92af009c4ab495988f64a72386c5e50e19255e028924892ab1ab435a82aa853b03ac012829c924f014416847798482249a37dc0230ef118263048d6a8de31e34812462980a22d4a134c1f925b60b6c11482688bab083c803437b8b261bec37885d515823614314429b86f609cc14d443b863a37dc3af8f03067e255471e8e2f19ba10ec4988e3892ab07c44988ceb086e33d2498c12121f907c60f88e67086a39da478ca51065223c469d83271b5e11046e045a38b463d2c57944ff8c0610ba1dacc7509fd0b8e9338abc801302e40138008853b0a5417382e304de1dc481089fb076901c614a807085370a7414d8cd68e4b24c453d89a2875f0a541d782270e4925466cd8d9f05b12396546912f131515864728cc312e10b3e167856083c7078c4d1493b8cf643ca49bc7450e960d8a0f3c4ad22bd078e0f18cd91862079c68048b781fa323a453c49d0b1a3b7a0f2c4ad03c9226e02a89a290b33f3c7a44735808212742f8429180aa0a420f2d02d00464a0208ac49d0229078e0f181e503c2325a0f1cc6903c6388a389cdff1c3d04562c681150cde46122f8c5f11159002600486a5841e3f0a007c7eb0ffa19bc00746158d4a3e2c45a43fd916e328c0198bf087b7225c46541299a4a3e8400a80170251098e2c5885910a21f84450861504c50a4e3eb87dd0f36225c1fe85570e69027e3898e65086e38ec44d8d570b16399488a804d1cfa1054764840b182a395c02d809f19e607fc0d1811786963baa04fc937182a395c02d80350b1609341ed8b751bde229c3eb87eb0f3624ec6ca809f05261e641ce8111022a045c6df84a306363bb41b68d7c9277229c3ee881b068a24dc60a8e5700b6162c70b87371276075c1e8493b814a3baa49bc2c51c2d229e02a88a6917f034c6cd80d68c2b1854857489b9cca10ec73a48658a3a2a5a40fd29b208d1d460fe889b05511c4e4328c8c8c6f1dd431b46d584ae291227fc58322c5134e27f84d287530a941d446cd8daa296a2ddc767117d11a690684688b431e3c3a8447f88fe168229fc2390b7501e61ed8078841f009c10744218a7e1c4c9068420840f1b3410346bf82a2207a1c0c5950d7d00a6014838092570c748ce4929888a452a492c24318fd0d2625d834887130e2468148bf8ee222fa48cc02522dd245e4dc897a922b166483847518e3e1d42167c02705b2083c167472b8a361caa1d9c02504820eca461c04f1d591bce21886f308551d562f2869f0b2617dc31588c30012105c028810b0846488c89082ab13e61d52478c7591f3e1ae2367c5df0d9d239611a82371249083e049820f00fe239404985f911df480c14648e5859a3f22107c0930b32083c61048e181d6268246fc78f09762d3a46ecfc900a123660758ab6919b166c8bd41178222045c7a98e6e916f00d401f8be48b7f12542df48899112355c2c18d3c911316142c88e3a80cb010c2c2805500c9220e0228d5090fb0c846e14865887e3992430d2dd1301019e4e0806700d60aa241ecd0b218a012c0ff81a3258914de0e589a288fb3b2c29b847c902707fc3ac42bb8c8a0aea13cc7690ede1dd413c4801a0b602e23fbcfbb1431189e2b6856300a2009c31347f390ba332c10044b799d2125472d4377896e088a0e7c07f0519049609290b7039e0ddc26647d38b1a1a923b1ccf90ec51f36906826d1d351ee6049807e8f6b17dc5de47839be2433462b4725a0723d72386c0510cc117ce3a7889f23ea455c2f991470beb16642fa88fa8da726747d045f58bea25420d1d20d0346066488944cf893a133a351ce031f591a5e07c82a512d2014c466464391c20624321465d83c2268a328c58f006a0cec13046439dce00022dfc033068a2ce21fcd19922c60fe487b8865228514e62c28ddc8a5b1614243c05b06d51176368902e8663009c0284317862e00220b6c4d703b90376072816d066203749154279844623ec827820a81bb09e40b680dd0e32039470890d10a3a1d147808f1b209e190c47d433182da1c6419880e524590cc606380e50e3205b46ef8f6b1c22147468c427986623eec38c81cd012240bc263875902da0374072827908b911de3da8cb70f9a333222ec41908ba)) (q (ReplayFast.packedGroup 6 0x41dc33541fb832e05143fa8759102606a45ea839b029a055474889cd1e05065e0a2875903ea07ec012911d050e2b9411a81970ef508d60a2911d050e099490c8fbb102601547d3857d0e5e075c4f18bd5063a0ec432a913902f7465c12e4173829e1de20a2d219024f470405c4117a47605cc02284e28207040c02a893d023213e2081c38300aa045c081902904ed040e09c8235023201544a289f7024e0e5c0818a1e824f015409c818103ae056c4f3830f19a5045e02a8105241a24f2082c05512f5040e7a782650711039e6468653191d026e2ca8b508017002c2068103172d002e0818b9702f6002c5938bb716ca102c5c480e701362ebc245915b06662dda04dc40b1712026c49d81e71616044424c814481cf2edc0bd840b17122c9c2c2800b16ca049c04d80e7175e12b449d81e7090a2c2c08886210312190c75f80f90209039e0738b0b04c60c841cf8857022d002e005840b1711002e0bd809b164e2edc382800b1616039c5d7867b095a12145ac832d22b612645d981e5228e2e8c21b8bba80172c9c093809b035224ec81d800b175e122c5d941a3804e13b20bdcacf0206103c5cb40e7892649bc45a40c98246012c90688d1004a07cc0fc80c901ce05ec0a141a1a1c24834685410583ae45aa081c1a30342049c04d8b89175e040c2b28599177610dc5d1844122322eca081c1a1175e068c5c4810501260094093809b05262ecc1668bbb086e040c1478ba2859b009402885f28527024c0938441086a2eec5d1805111050a3e04d867b024e439426b91452232207c29084af0e9617ea082c09b03422ebc33d81a317120fbc0938acf08320fdc380882f221a20dc1478bbb086e2e8c22080a71766135c0829144851f026c38091470e921d0c34f87550f7a2e8c2128b4c8343068c0d08b888347026c88a8126834306842458493051e068c08b428f9616098e093809b16b22ecc1a889308343098c410879b0341098e2988533034611c423780050aa60fa20d1c853105a068688d82cd082e2eda0a0c05109a904a61a8867d0b45049e5768127013611145dd859902521d3c21c8ba3221217dc0138051113d04a609383e70fe1049e0938b89013643bc567859d1616104c2058b27176e2e5c2c2911b00b620cc5ba87e116ca42b43828b230651049e04d8f9f1711045e33a811b051d0416257874b206103b606981970342133204dc42b01362efc5dd8aed0b0e0a4c0768105175e049c5c4849d1616012c0ff8116824f2efc2158aed05263a1c2cb8b27176e04a458581ff024d04a629a841508162b3c5cb855b24ed049e2158aed01da0a4c0268bbf01362eec2c38105175e045e0d190e0820b124424a8b891616013420a840b03fe2c9c5678b970346016c08b40ed81362eec5df80ed175e49cc42888a10cda2c9c4658b7681db0a4c2158aed01da2e2402685350a6214cc29781291f4215ac0828aab155e2ab423d8140820b03b45c4829308562bb429a8533020a12ec55441059d9212ec2ac8f530902136c0938249157503b61498bbf01362eec2158aed164e098c5d780ed020a10dc5d191190ae245ac96140ed886e2e8c26b8f1b03ca03b2131c04324e6098c1a08b76820b075c0ff8b0b16ee1cdc4378b591b7210dc5d14103886e2e8c053880d02060414095857a8527026c5dd8bb3052611045c442939766026c5dd8bbf08562bb429a8533009a110c5858fa1164e165c1a28bb7082a102c5678b9724ee016c14944439766122404d8bbb177e104c5db848d08862eba246c53324e6214c20a882d159e102c87b8b968913026c5dd8bbf091a125c24d8baf17122c2c221cb2708861054567444388262edc01a8fa70ace102c7ac8b97097e446c2e68833063a29fa215c09b177611145c48413082a2edc5678b2708160cc42448b9686630b1c5b4409b977e026c2c687f717122bb401e8f3d175e10e45d185f70b9e2edc1988b0b0886125c5d984d7231207942158c5f1df626922e7d20319c2173c3c686190cb219fa198c03d1e7a2ebc21c8ba3099e1274410879b08862edc20b840d0661110e01e85d5172e07942218bb28fef2efc209841508162edc5678b97223620cc3f091c1161649dc59343ab8cfe35041d58f648b1b026c46e45578b1a22b477c88230aae223a3f8caed1766110c5c445d5915a3b5c88d4331972e0b361fb8ace81370b3402882cd054a026c5df8b4d164e2ddc1a08093159e00d412d87d7105610944a98ba2859b0b348a4809b1e810b3682d8ba317120b349068bbf0662125c248849d17662ebc8708b0a8663026c5a684251056208441c8855177e0b349069273175e10d45d990e1099e2c2a166c2cd013618b44a9805501ae14c429787f6859b026c5a680550baa0cc416687f11745175604d802700a2015429a852f1e82283a166c02722422c5c06b409b859a417404d82cd859a015429a85330a5e283c5758a1681370b3404d85d48fe3109441d87f111650fde29a853307ed235602a825e9183194c032448189023d4c28d916a9023104c91643158626471418a45598ab212022e0c09f1cf512ae4d78a2e8777009404680870ef10a764928dfa83d71e0446040e3a41a2b74023804b020d00ae015920d01c612ac4de8a4900aa28049068289004e2a2c517898b053a3f2c5368a89077607aa255c0551f822802071c0e3047b) (q (ReplayFast.packedGroup 6 0x4a402f80e500c23eec90c847f00221ac43a2874b04461b0c27880530d1648647dd80868253198c072c06100221d1447d805300be018400887450e9608b40598055044603943bb86bd0dae16740948221208a27340488d8e825300443a587770d7a1674827851d00a604a411381c719964112094c20718be3c0a059c06100221d2c3a2822300be014c90c899f016608b407280450c3e3b8408bc0a120890396146828716ce0dd2059d2190022014c3a2805f00c214743a5899f016607dc0fe80f713a2171c154837702fd02ce00886b50d624864029911500c21d2c3a287770a3a3eec02f847f004a3c6c05980e5205618144b3895e81cb088c7708045051a0a1c1c6836305b61b7437082a881671ac43a5874504461b0c278868b0bca021e2de805523922fa4503406180a6046202fc05300be01848c88087016611a417340b3829e052446d408d83522b2a043c05f09a246440088053048208144769301038e0eec7b38399209e1fcc173406180be08240d4814f00be0044094815100a6409c1d980551962021c14687011656204202fc0110e961d1402f806102a20234059822d1fed02ce0fa814f012a1dd400887450e960904012828305ba065c0598524811b01840fa814f0292017c120852711b6050a030c05f0022014c120906108923e441dd8e810e0a0e5482787f32089017e90c8053218a0904030811700221d2c3a2805f0d3e16544cf8025011a19f43ad8b710635023600887450e96014c1aa81190459018602f805300221d2c1ca839902323bba02fc0112432014c4cf9115218a2e343a2874b04823fdc1ca83910732413c44090910fe6017c046819b1661017e7a08e8880a74864028806101ba090416c80cf00be4644029820325f635aa02fc02505b2033c03080dd1b3623f416881cd01ca350c15280110e5e075c28e89cd055207fc0fb8b0700be00b425f9239025e10ec3af817b1bed01860e681a5050e051407282f505b207fc06782d100221d143a5851d004a0a645c180610ac615bc3248347164648e411a4061828a039417a8fbb00220b4414c8745170642346cd802505b2033c0fb81fd00c200b40ff874b0a3a06ac11582df1e6e088c15586b5079604bc257910483570094030890b0356131a0d2c14501ca0bd416c81fd019e0b446cd80110e8a1d2c90c802500ce0a6416d82dd1706242c11182fd04da18da0a2c0e505ea07340a281a500a6070c07282f5034a004416886af1fd613820e1c27b13c1014e16c80cf05a207340728d4303860a94012818104820c3447e88ed040a1de40e4805300c6077469d836b1e15069607282f5028a080a035c28703360694476806a8407464407280111f76423417282e91a5223b413491db16da07c447889db1c71070e0638fa511710516008835311da0bf2035c3bb050d00461018145048201ac00881cd179a484430481c302920812101c06b04ee080c3ac4277828a09040358025038e40ac14f8ad9040a2dac548420384ee080c0359210851f06544774203828a090403580112432009459282e704de089c11580ef0ef63414101808d166109de0a2824100d617e478990a4828b01ac908806b028a09dc2e88ed884ef01ac00880dd028a1e3456c85db004a3eec2148b24828b004403592190eb21cfc00685e7205d01ae0a2801100d60d7c0a880dd023101ae0cb8145002200941af806b03fe05443c5874d20de015416c8cf90f0501ae1af835718e605548fc85b705d20b9c035826d0bfd06763c68fe0828b0514008833713b9065e28e89cd1e8223e20a2c01101ba3ec400883e501b90246110824105720ba2008c011033a0b6404881450412112483081971f7609dc1ca835d10ca41144e68f03074a131a13bc011028a067416c851e833b065c90c800d0bca188c2f1401184ee06747dd9219028a065c008828f001a02441ae886503fa0e5401291cd039a033c06382d10b5e131c81e8286851f065c90c8292802306740cb921900220a3c149c00d0eb10a3e1ca81971f76147426383ff13a100460a2819d06ba0e540cb80251f76004414781cd05ea1d6406780c705a2024443284c7207a38b414382db05510a3e08c921915fa01540cb819d002205141ae838d063a1cbc0eb899f01aa3d8c017800d0eb23cac28e886511f2329413087d70fba1fac40d83cf073a0c6c2b8885d1b1622cc7178e61092633aa008d21901ca00420cec28f032e00943ac8293014a0c4c154819d07360dbc48383732122033c7f8431386260a4c18a89dd039a0b6c5f04315828a2c62189c28f0eb214740488197028a3eec1cd851f039a08ac4f188e3081e412a149c28f0fea065c0a2921905a240ac149901107350a4e4cf8391062626aa147c1972432003413bc5d904c748644004197832e1c643c581191fbe48640cb871902320e4c1cb878b028a277413181fb83f63082131d02b158e182a0fdc59b0171065e385878b23360e4c1cb8197062a065c0728397028a26aa0cbc393072e1e2c0a281970b3e083410a871b03f508d655b8b2f0c1107ee48c87f50eb23bfc01282d9019e07dc55b860904e208ac0978c7109e9065e37c878b233600947fa811913aa08c438d871d12c905160a2881305b205140cb827b102610543fa8234832f05140cb83970726085446989dc832f051440987f5032e07ec13e823585ca) (ReplayFast.packedGroup 6 0x35d408c82e3010717943a785e7001a020c0fa412582b629246634083881a105c2f380250e9e070c006920d00f6056c08c8fc90e82020c015812512d1070e2c981cd0f7d066e4b7815b198d064e0ad896f0dae331a0bac22711b63cdc182413580aa3b52092c01721963d7a087cf19048a4a6c78d820081b3010c27240a3808200fc5f740a18e0e1bdc0cd407d807e458403e409182420d3457a4067809a1054085404d882a253c010c04d1d6601fc02680a101aa014406980910826019c0108eb30816028c06c8287004a23b4980810f098e09bc3bc410f85a20a9400886df0df21c241c983510c16174c0e1872c81b30a1c0fc81a906162b72051c6ed248e131a050c0a5124e1a02048c0670042024405180a1121e029c05280a3009a3acc82d880b15fa04643b887d5018e4b147ec89c70a81024602680d500a2104c0338eb31d0e12f42be856701aa034c14381d7004a0b4416e82db04de00b448581111f9a07e4048892b07fa0d74096819306aa04d406c4067804200940268eb30826102c743905b1d920a1c2be856500ce043c069863103fa07dc092410f804602946cd810e80cf019c01180a3014e02847a982bf0552243c102406781a6004429080d505a20a940fb81fd03ae342c330828707062c842d782db21320d741548751121e3c3c0b184c707fa0d5436f8c4b0d0e12ac4309085096e170491a90171fe50086012804d1d66104c14384c10042416c764854d00ce12ec2618481062a07fc0fb836301aa00b41688175073616bc1ae417586da05d21b1c4cd040b358c00e4021862a130c012804d1d66104c20582450976153c743905b0ace0a1c01081f31d1604941158d6314e50496598830b0285008698088ed040a14f463b812506ba008219bc8d30fc60cda1aacb191ab6328c6ac8d3121a6354a06cccf5163233dc6518cd301b233ba1a8c4f3139501264338048865b0cec43e42ed85da051a190c59305190c6e2058c7a84d309a453a4315809a035c06980511b350c4e242835c86131ca44c9430586120d7217ac3d507a6296216fc5850b890ae648b8f3511790a9e6168cdd088a33d2150c3ad054505de0bb862c852f1bec726429382b633da13bc31d20da182a13ac4c1140d091e153820f1c19080e101824684d345644c34247848e11cc2f2813b12ee091e0089249048e15c42b389570c5d091e01283830bca006a11acc731931086e5e084c6842f05ac5cd42078e8a1d2c1114203804e1c320fac20f1f590586275816119921c8a0f1c33921b9038e906815b0486038a0e3c76b0eea2b0490141c394d20b420d5c2472109069625586b88337088c3919030832f015416c820903c505fe05392db226903b602580ed154505ee2208d5482ef004406b4155806a35da0a8c1f107c10516052908882530a544ee40e5869e483423a85950d5e024c403406b86e20de4141405381762482017ca03140e19c45054011828a0044017874f00a64864035822b07ae23b2035c14500d60394008802f0b321d3c02980251ec20b9c0948a4503f2012c3568adc828b0044017874f1a5205148268011005e1d0c3a480530232088a0a2c011005e1d3c74a82090b32014c90c80250bf2429412081450cfa20d41a881210f7a24545c98af50b6602e41bf4145805e17e400885990e861d24029802521220a8c0a28223148a1ab457041458bf216643ba867712ca1ef2094c59911da1efc17340e5898a0044017874f09a2014c072812908660c0a094cf67260223b41dd40e584c600ba035c011005e16643a187490e9e014c0128f130bf20a5c848867d0f7a0d9c1388275050a0d3c035839a8017002c10b40b38016438a047c00b0435021e00587a680c3002c3e8405f80161d92024c00b111500be03086f11f76017c029808f005e00448278087009201840129027041223b444e904515fa2174848867d11023bcc87f8017132e278a047c04900c2014c00880250f161abc3549023011e1c744b28908811f004403088fa810f021c008802f00be023c13e827b0e0a278a047c08700be00bc5708053002201840128fbb01660a1c0478af321223a9435786f50bfa0b92059c04900c2017c00880250b2a175c1c086bd1646413c1cd867719be00a40258e94810f25ac029801100be018401780550e7200947dd826d010e0a3405986af04f208c2059c0730dae30f40bb40878022014c90c802507021b5c0c38810805f00bc1c68049204e0184834402f8022014c043804901ca04a41a988ed0fd20124008812906a623b402980e5005e41147a481f0805f04a413e804900220d4c476805500a603940598087004a1cbc0a28151208a02947a4885d04de17a4016802f1a76027c329861682a323b402992191c9233948e69045091e3d247228b6d1e5905160299219133d04a600886b100aa014c02f80e50166021c02486ad243233e40948155176104a61aa899f0635039604380110d5a0094848902b060a0d3c052861f051a0a8436740b3810e004435a8e86810f012481380110d6a1ac402f805304123a5402a835306a205541be8cf91f42111a024c0b30092065c7814049810e014c00880e50d623eec0598055243204a435a80610e961d1411186c30eee1474278868b1d663e9c0248449051a0a1c1c18b23071a0d8c84886dd032e3ecc8e488430dd222bc40e8516810f))))) (q (q (q (ReplayFast.packedGroup 6 0x6a4042801920da004409989e1020a0e4c1c1805513da277c5008a0d02d2201413a413380aa1c2c0c686fd1279006608681a900560e0c02a8019002a004c098838d1dca0e5c4d181330b7a17948e481050396070c6a78ebb05c104ce08683970026006400a8ee5035200ac1c1811900aa011c098828704ca04dc33281330f1a1e5439e4137821a0e5c1c6802b239204dc0e5413380aa1a9c1cb838d023219943c6813316b904de02a8019002a004c0988a1b1dca04143538388821b011c025810b021a011c146828304ca09b40e585e50b7a015426185e7020a47240e188c8821b04fc0868047051a179409f828304da072c08191cd04ca16f402a85e7239204dc4648699020a054c4ee413f808e012c085410d808e0a0c132828d0bca16f402a810304da072c2f391c9026e1b1c46486e7020a053c353403b821a010c01d8c6e821b405469e410795e246dc59440eb8bd62212050c96f052500be015802f23920e640828393039605a41cb89dd02060e0c050819b100a4732017c0eb13ba00bc050819a81d7040c1ca838d020a09640e5402f8dbe1cbc3cb802b07060c7401780eb02320e6c44e826d02fa1b6c07782e50446180415040eb8056040c02a893d047e0e4440b89ec805f1b7c08180550d2624f411f802e81430e0c015811900aa00444d180eb05ca41dc0ce89dd239a040c05085bd0bce3c148e440a1802202840fd844f0cd5040e02a8a0681d709c4012802b04f609f4075895b121209b40ce826500aa004435389a313ba473428891c9020e070c081410793ba04fc1c180552392281c28485451eee21e410989ed101e42e2081c9a3061e27b4284854506ca21e2075c1030d1600ac075839900aa00443538383097e00ba081c0eb073209f40d481190cbe00ac8e489dd00aa00444d18963239903ae08c89dd04da09c4008839b01d6085413b40eb8dea13ba050c145050d022e2ce86bc80573f2c0458055014200444d180f9020600aa045d20d01d6015405080110326046427c8f4f01d6024c0fa8fad04e20284906805519f2041c045828d0bbe1ab47b790d08117046427c80eb0126483402a80a119f200440fa828d01162042083c0eb241a046427c8055014233e44cd81f510220044964804b06be064a075c1191f5a3d3c1388025014207d404980eb0bce041c086820c820f1ac4357827909dd03ae03f8feb1b09028607580a1038e04647a7826509f2009c02a8e8d0126041c03f868b02b21b1c85d81c317e9056602a8a0a820f024c0858f51023213e4050805501d63a347d681f501162a1c86840a1814203ae906810481c71c1c18486f71385028608c8f4f04de03ac27c802503be038c05082430d7e024c14e40a18126077c90683f1023200940758fad1e9e09bc0ef920d0696041c12480e3072e09c40fa80a1002e0a341cb85cb23010286906834b072e04640ac804f051a177429580a11171041e114853b0af6041a0efc02b023207d40498f511f9601541fa89a3027214ac68085e719fe194c3db41cb80aa27b20e3c055023213e44f641c38f0a28220cdc055141906363399004826b08240e5889a821330ac16040bd8b4a4062048c33b0dca477a042c1a906a6056c008917881071d3c1bd917280a7010c436404183520242010c127004e024c7e4802109d9001605d80bd1345000e7e58093241a000c01280050c3a189402086cb098e100c3e6828a80833f2c002920d081a414c10787471f96228c312861d241a000c01284bd0806257474d40059f96483401380030e9a1d1c00285930d3e071c4c984c708fa11ca002cfcb0126009c00880250e9a148c6d4800520b6166c3da91a1021245b43fd86d2800b024c08580930832083c3a38fcb1146483400180110e9a1d3c1f8800524c212cc7de819305120ea47b14005a41a083c7e5874f0d46131a001c74d0e8e020c0018041041e024c00280530492024c2d88fc5010a49f2002c0830006187431280250d96010490680dd0e9e131c201815b0126083c002805389ce1062002d20d0126102c002404180a2000a01ecf5f02690016029802a80070044001818d189e020c62e81c30e9e00142cd91c121f2102c6108cc717a230dc58d923118a6310415787c10bdd00163a78003031a31840418c5d0b02070c3978c510082316401e866d0922331c0cd800d0dbe130434e88d70a46228400284c91a29066e2c0920d0126056c5e8831d0c2901060c6800318a2070c041874d0e9e0104352800c8083313c6308e0324c20eac2428cc7189211dc02088a6831b070c4d280830e9a1d3c06b905b21664834049818d1ea6498425d8684831b1d3c06b920d2166115482d8be70056035a01ecc61189e314462c83430cda1cd2001c74f03861d34041800324c2004400689a5005600f404984bb241a02d408480530f6a46843fd40538d0a2f9a01ec20f0e8e12ec451920d0e9e056c7de86db21d9000e0088003007a131402a819a807b000c3a780831c061d34397831d246247041d580531baa373432b8dc50cda00f42f840538e9e020c00192310262117427886a50982131410289a31352077c2a188790f8606340294205817e02f4499892d23ae247a0fbc02b0e49000e05a81c30e9e00340e180111b52020c3a780f9241a083c26380930a9a04240018f4d0832470458d9231077e2ff20e1c74f0e8e) (ReplayFast.packedGroup 6 0x15d406483c1020e110464a8c16820f30140c48cdc81934834263804b0192041a057d20d015e3c2c074818900221ea42918025236e012c870894a815f02d490680270cce3c3c78d80af1f5645d428e8991139e23947a689b70f1204e413481b9059507ce5ff90d11bc637c4787805b209e0c747cd8d2282f305e4012840d04fa42647e485d70006104c2ca81f30ae223820f9c2ab1e1e255433d8679234a05420e6c66702a101467668f011bed00860ad87c5198d002600481a500a2073400880210b3600948ab91f524c608d44898ae704f6089c11082ad0401008601081a500a2025415681cd0022090403784c31ad900860f981a500a219040e68011004e0e6c229826d044203bc59280210c523e420f9cea300a107be7eb8a30839b06940e680090b3618bc931805103de462c81f8021119a14ac203917500aa15020f7c009039a01442cd83f2839b01443c681191fbd01460e6800300a200ba0f5c5cd00de230a0efcc91152a30ea0e6c1cd0b3600220e6c003034a18b43c78c2103561d3c2a78221208906ae260800c8353082429b40a1831a0282041c5e5000601440bb85e50352175c001802500a2020c2098003004a014431689550bee10f20d4c00300a204642f285e70006014456187491ddd0696001805083470b4c4974039989a00e46e0419980de3a020c9c6390f12420204fc153013d061e33582d282ff00643f140e9a34e0344290407d810a00240128055209e11d4074822519be44040c08f0b0ebe1ea45a3832900f903a635e867b0d760044042800901d200242618a490f5105e67e585e704fa0a0403f920d0bbe2ae20bad0690eba419a0b9cc8720cd058638084c682bf033c0ba82a8823b165494589090239054e329814f80aa2822014c58b1d09000e001809300520a32072c055032500a6049807f041e053c01480270e9e18d40fa4029804e18b401391510052009431386b28053009c80f40038826000c0d18153004a009c001815f0e064074072920d0736083c7b9874f0022024c3a080290c3a17dc30880670579057e3dc8002829f139c18b4003829e057c0b080031f9205cc0bc801120b6083c906815b0c222c6c34188ff145d05e6013815f1f923bdc0b0800320b60af20b9c02702be0584001814f0e921d0c31a822c82c33f940afc1f502be164c0138bf882bf07d40498fc9084603140658003062218740e68025029e164c9068027242216ac574890d0cf605e40b08e9b138e37b20a7c14f02a701ec0fa414f804e18b490680271f92032c06684f7230105260908af500de057a0a1c18b01fa3fbc0f740c7818e11da078c0d70879031e0ef833b03d501c611b80bb02a5011e2698761042d00a613e85df19bd007602381ff03f201bc025801d098e01c4037839b00de153c3b4826d005101c60378071258a1a02061ca99152629943878a7480e30074023806f098e07fc0fc854f009600940a6876b005900760128705003a030c5b1807e803b01bc02382630e0a1c2c00e804b072e07e456e84c10616012c03790f1009a167c409802503fe05fc03880f10d7206940d591bc8173013420c401d80de011c025818701aa0f5c1c7801c808f07fc0f981f90172011c57f40b980961f8c0088085017200940ff81f303f201bc25d84bd1002052463981430c6212c4052804d018d05260be839a818f202c1fa91bd056502e606681f903e600947168143009a01bc05c84bd05a2052406386db18e60e6a0a4c1f903e6009471681430096048c46d40c783f207cc0128e2d0286031c025903d09720b6c90a40f18cd246ea037c1a900de066410a406f897e05cc0cc8149029e009403780f11ef905ce0d3821b051503c60788172843f15c42d685fa843706642068215804a15e43bd421385921972016c02d04de35aa106c6e51ab5071e18681c6808f087c02341e380aa078a102c03511a90556021815483f7167437741678c3a0aea08ec4c111bd002e27e800a81a34a340b340638b2a1c52023c22b0d11006e00d805101a1006e02381a7082e0144570801a808f069c0ad401b834e011c0fd828500c6103c012802d023a43c40088025028e47d4933801b0c8212e410d41fba1f202e20f5c325067a326a0efccf71b860c8c23b40bf800a251c05f8934838f033c86d81f915b906766448d530d0e0b1c738419581f200320a9c60f03d5052e049880c824f0ce41998cd281a3007c2f281190032009406888db160203bc091812717823f7c3b48791132d049e093921e81a3007c2f2811901a2487c332878d00410346012801f02320b9c174826f01a217945e0814b0c3e3b94125822882970464174827b003e179409d8aef0296159c2cc90ec82970464173801f033a498a068c3951436487c0568194803f18b400c8011003e057c00880d104da035c00f89a52116277402a89a30046047c7ab88a523ce41147a08da302b647348e0851307c61d3c18183991309034608c80191ad604841dc401f8022006408c801f1d220344497826d1e8241140a580551b46470405c91810d621d3c3b1401f823200642fc862b134a480c2cd86b5027602e4190801f0bfd052e08c8019004a052c1ca8b011d2235ac2fc826f143602b41474145918a442421e413f8456319209bc5a705bd006600c813380960b6400c804b11b90436042807e8033011c025810d0056)) (q (ReplayFast.packedGroup 6 0x183c29c40a98152028c2058415082647046008e171c0e15fc1ec85a51f3e386c698804d049a00d485691df1c1a1f5c34681650a7102a6051840b08261cbc027831d03d605240548e171c0e384c6d2857f07b2169433a82530182167435d83ed0dbe03ac70540c1809e0cda054c04f0e5e1ccc1de8337009e0c740a4840b004a04c42ce917901821aec13c815b15c207b42608f3f0abe29644308a6f14e20e1428740a3a3821cbc0278e1901460c740a48dc1063e0cac6f891791cfd028e20591c1082a305c209804d116e18fa04cc66105b2054a043c7d90aaa2be2007c5ed001d020e60b8f29180101760998922807f00fc20680079c76026402a81a51c7a017469e808304f635c42d38b7f111a224c75887e1000e307a041c0991a7a38ec0d291411c7a15fc602803516690176895803f9c56015469e8087030200fc71d852d012a301201fcd3d1c560154041803f1bb209f41408d71180a0164108403f9a7a020c0438579030202a47158055070600fc2438c04807f34f4041802501320154022827f1ae21bec2d4805d11fa3644051803f033e3372043cd3d1c5602640d28e3d0b16021c6ec80fb04f60a046b88e3b2282477207dce2b180a1064102827d0fae31146b840879a7a02640d28e3d0b1602a471580551bfa22ec3eb87dd0fb63ac444b881b0ff20b0c17882ef1ae2450413f8c0500b62dd41b580fb01fe00e466e81851c7e04cc66e8d3d067638f405a809900aa2e1c6fe82d10e6e0b6c1e883cd038e06e446880871c6e1f2494481e88153426404c81a5030d020e2c5858f010502660548099020638f4004828d01c7024c00d40a99a7a02640818e3d001237640548cdd067200fc07181070dbe071471d91df1c55041e02a8e3d00120f7c6ec40e38132040c71e80091fed02660548d3d04fa376413f8c05020e179412a8119005609b420690990242026401c8b490cd60adc071835f1d35041e10286510b16020e71f80831c79026608c82e701de363409080a904fe30142068e2b00b60f640158d3d006a09f46ec87d70fba225c01c8e3f020a041c00c8e910222048c04c8e3718de49d46fe92891c7104860c080a904fe30142068e2b00b609f46ec8d3d0072435471f4113853e286c01c835e8153046402a8d71022634f417282e9044208ac07980a90146002401c82811e56301402c80351b2216a42068e2a8147009469e8d711bb20a0c2088e2b05861f9c75888030fae078c66e80190146216c6d782fb1c6d044e0818e3d00120a12081c6071c7619840a940e99f5241fc7d1400f855e003a064c4130191034673e8e6f092a33ca064c4150187002414640af896e394a051c12112462b44520409d804a0df48d4829b1da1026e6008be5182e084c5eb4097862a0b62047cb9f046101f62c58a1480f7002416c40618146328201cc40d2132023c03087010b2a00e4074801100c201ec01c808f059a104c78183c90f52105c03e80d70b2a1c0407487450e961a7c01281670556255433d8a491eda0afa03ec06100f600e404782cd08263c0c06b85950e0203a43a2874b0d3e105c012840d04fa01f40b389548073023c03087010b2a00e488684d700c70044291403980f6023c33382cd0072004403182d101ad018e03d808f059a00e40088667004a0b5404b811900c5025e047807b059a0b543a585e509e20184380868b0b7a17ec36181030842472201cc41300f6199c04782cd082e1034380859511e645d478f8f0f085e3bf401c80971e46026c7388e59023622dc3ce409b9e46478404d8c6f1c56363471b805b056a046c3f7409b9e4647842228c43191231ec2f6811b00b61e843f68290811f01ec20987010b2a023c2f28147028a015c8ba8078811f01ec2098083118a103484c81511e1e00446b380d680f33c3c0a84061881a104c3808595010601844628079011e026c88686b722ea19e478084eb043a089c92f854e8137020c03085d7004a16543c789090ead023e0418f1b1e1e0be48ba407980c2104c041815080c3175c04184c3097601ec0128417081a104c38085950d1616f4278854b015e0e0c13e808502c2032416892db1e16426403e8df7063a0e341c382ab01362554319829505ea03445aa815f02c60bd403c8f0b00aa1d7c1fe87a9168e0f1c07f80fb011e22bc3758aa7013a0184438891a813b015412d87df0f76030c0ed408f909a023c08987a5013a06fc0de845714f1034634585610a520ae41d383c301a203ec37587a9036622a40c1808682c33c0c61581a2815f152c20690990106104c02a80af1e0619ac76682d5109223e2057c40d2132020c25d807b004a104c38080c9015e434414b8f0f023b09b410f40c981ae046400890fa815f175c04184c3082e1c042ca80af0eee05d408e40af8c8a05cc74d895504ae0b4203dcfcb082e042c206909902f2175c001920d01f2105c20684130e0216540f980af02c201ec78780e900220d2401285770cf60aaa03dd20d0ae215d48279175121201ec3a582230db6236423940af8b2a1c04209840d082e000c2eb8179241a03e40f980af02a221cc7878f1b0aea03240fa8e3913164834289850522ea00444b941f58006105c0fc81f519e2110467a41f99d32305a0fac00301f200043d887ab10521f640fa858908d605ea0face7709323e346ac40af815e05444398f0f1e36) (q (ReplayFast.packedGroup 6 0x13e25985b480570a9c24e92ae8003000401540318062013461c40318816104c20a80c917da385c69680311a6d00ce0eb8033183501064bd8a0b217a27b201bcf15092212746774033863a1aea00dcee300061f742ae83da801f003c01b803307ce179c003400f806630ec2c883e70076003c02a803718f6097c3eb87df1d621ebc1618c3f22862f5c13d827f0036024201bc1c5081a0102016c0271f8d003e0078c3b006e00b436f8039051a006e02a8039191a00cc049840f18f623040328c8f0c9a006c0d282ed0351003e01b802d0322105c01b802d18ae32440c885e5006630ec2c883e700760e2c13087dd112e1b7c085800f191e06948ad868f05da027a007c607001d00b6004804f1922003e6478c670e6e00cc1f3803b18763b8c21b8c810b220d043ee889701ea32243ef87bb0fae1ff401282d9118a04646dc8c4d022a003c6168c430032048c058802c809f00e4020403780aa014c01b8c3b006600e4646858307ce00ec12f87d90f3e3d0c0274053806e105c01b805300660f9c01d8c3b0012323413d8e0d187e039c09b4053991a00dc62b8c3b0066324419d8b79009f103c63d403797ae013c62b8189185a0a3461d8c570066164401c8c91067619443ee889700a61c1c37b8037189a2e14648803307ce32242b48baa806f00e46488033006e19bc27d872f0bca27246338737191d014e62b8c3b0072324419d8a3906ae00e46488c57187619443ee8897067628e404185e500a6091c00640538072324462b8c3b0ca21f7444b833b1472020c2f280330b22014c644922518f60654418408398ce315c61d833b0066323c706873700a61a8421b8c89092e32046b484d71915013e61d803317ae00dc02080390e16324402787ff0012323c61d8a39069a319c7068c4d0e6e055a027c0410072324461d803303a630b2020c099191900d60088a3a806700cc01a8f9f18dd00d66378c2d006600e48778c8d17ae30ec0628c7b00b60302019cc3b18de104c6378c8d006600d418e84a7009e052201acc8d006631bc05e8040806732440658c890cda0f742c78c6f189a077c08d8033185a020c8e08c671c1a10542058c8f04ba093c5eb8c7b0fae1b8c01a805b239e17bc29c879b171e2e843d2823b0c9e43dc0de83a101be1452065cc910b1e31bc23280cb191a03340198c2d08164704706841518f6323c12e8bd70b4a1f5c3ef87d9006a473c020879b0f5e1e7c1fc826b1899033618e81eb094d01066468c6f006630b48e080411c1a06442e440cb882631ba019cc6f006621fc3ec879f0b0a16f40628c7b0122458c00480e6818b102c63740c18b7a030462b80998012026464740c18b0a2dd205ec5a50635027e1f38c8b092e1f4c462872f007b009c3164033806610545eb4027813e009c00d80bd013e10540d28027001204647f08095059a40fc3c6852b040600f2048cc5718f6323461d8091192102f604f81a5004e2cdc04f81a5004e006c09a409f8192179420c840d081e030a021c03f0926384a003c4c50182015400386df013e069405e8e591cf6010c6ac40bd834a106404980550882031432985511516224c3f088f50ebe3c9c0bd835905a202f40b68f5a818b355c73a85c1255a45741ac80bd05a2124c0b68e6e813f1064060809300aa001c36f8a09018a43d447a87d90f3e032c2228153013e220c64640cb9cb23d0c73d40c5823210640608093004a015400386df003602f40628d491aae3d0c44888271b5224142fa8d5a818b046420c80c10126009402a8007159218b46d480110bea035c80d909924a902f66798ca319d2010e02180bc81831e447ce409d8dea1bfc2ce82070eee4afc66482aa8053163c014407d85fa0bdc1854067852a4b5c71840218e26334a001c2c50e6e01f2000c09300022fc40108fc90002031406582a500ce000c759803e80070004049802100063c240fc816d05a1019e04980031832013401f81f9159206845f24021812600047e480cd054a3044010806700ff013401f4067983248342488ac91fda2f9418e8adf0c790086049800118223f240008093009a00e401f903b092603ec5f24001800201fc01c8fc90042019c01f8037018a03340658003241a02746ac8d5b0c1e05ec0ad81a1063a3fa42008d0f0be1027600180671e56024c03f80c1244600fc7e480f9054a457441886970246103472984911cb50006049807f0182019c01f800301f20a9404e8f2b081a03fc0008189194620c4674400181f2000456d87b11946356c41484ce813b00e403fc0670126073c146808500fd008603380211f9203ec01c80cb241a033446885e7012602740628027054a036c1418461132209cc491835681f7266c04ec09302190086033802100ff3f24049807f01821c1420c84230e820314065920d050e192c04e834f025e3f2c342409d818201fc38288c68043024c010806b80720a32010c0930e82019c7e480cd0196000c906802700d6179c42080211516298c2b986d10b3e0272035c1c501f6000c0338f2b1f92024c07f80c50196483401387e500d6441a07fc03f01f2378c7af90ea81f703e400087ad0ff20bca035c28306b609cc035830081d71b5c1c2876d13d9030601c807e8153070c50540a3a302056a043c0870c2d020e01f8f9f007e028c0548737082639f42058e5b082a47040418d5b058a) (ReplayFast.packedGroup 6 0x193c8924035806a26b45178047146a14240168a3700de18e4066823701c21e2457b83ef01d202ec080800f00e602e42de88951ee210dc01f4047945e011c0168a370982012451d86bb0d361cea024c06f08a2011c01682f9022500d651780491462033401a8981005a28dc037805f146a1e24898819310ea106c422899907de01c45b68a3b00aa277c0598a390e22289c858847908f62c8418c817c8167012408f407180de1144016811280bf012425d8a30809302cc7dd8a3b00e228cc251872b14521c5c1e9802d146e1e0401a898102d601bc31c805f08ca03d402484a881eb03d4059405f805a28dc7dd8a3b0f02146c0e4806f0c720334274841b1f52212c02f80f58d8a130451c40b380e228cc01a8981019a00b451b806f0c7228d43c481932262106c43c887516da218c4228a3b133203d423284a516e602cc51440f5946a260426586c914722b5c513407180de114401684c9022501be516806f098201c44d680c513ba03d405a82d881eb004451d802d0b8e289c08a8a35146e151c285887910ee218c41f817307de0ffc0f7407181ea00b451b80cd147601544ef8071023501be07d8a2d00de171c74d406f80de28e4066802d146e1e142618a35243a21e443b8863107e00d44d68181005a28dc06685c7144e1b247eb83ef08c6106c05d850d089a112c309860d13be360c83282cb037228a207dca2d01f612ec51885c720ee4264513826507de439a07dca2d147228d407d9077145e099401a89ad146a2f6443c880f04da03f451340fb945a28e407d8980806b130c01a411f897a28c208dd0651451044e0668a371466011c5168467108e21ac089811b1476015448889df145204a416a411b819a28cc51b8a2d08ce211443a8773146a211c435841d008e3eec4d6850307d63cd44ee4113819a28cc51b8a2d08ce211443a8773146a211c435883f083a011c05a811314763eec4d680d70a063cd41f541138c1e14042264105814e346207ed0c900df12fc5184035946a045426284bf147228c451787870d8a152443c88ab00de0e0c1d1803480df01bc04a819880df02540378241036205c40b78149015903ee2e3839b06d2289a07ac01101e61e2c06284c113e903ce01c80f30e0a0a32079d0ef0072103c00340a98c9a02a2013c02702c503be056810481db007407640eb804e0502062c4c1003d030613b8d1080171dfc00540ad815a00247e380ad005e0e541c89128815b3fdc08c80c1208a2274174826f007202b406280eb06be1012075c35b018e2772062c0c1208a0464174826f015a00e40898b1b13b902b600c806f10f602b408f80fb02620752060c0f301de025458389b3007200644918d1113b901de11c8237018901d60b2801e808f010400f802702c901062cc81a5004e04bc749401f834a015407a801f018200f400889a30236281c082802700aa2824020871f0022268c28487890e5e002409c88eb11ce011c18e80eb031601dc07e8075119e06dc0dc81b50f3220641e6814281d705ac0b48a03131a27b2023c11900aa00244ee80eb0249010602a8a05004e0154504921d10ee1f2c43a886910f2218c00889a30a1200240dd8105008e3e6450180fd097a263402040c1834a0154060401f834a0254004801f0bae09c4145401f804e269401380090642326400f8b06807b069401e40f5834a009c07a400d804e00320abc02702ad05d601b803e82e7118c20d860f0899055673786531ce105166ab820d1a45015e462854b255e05cc1118f0300ae05143338f492132216417f8307229d05161608a01028a00fa02bc8c50a9605cc111805705ae23142a6854b1e06077433384df16aa46dc7ea845b096629ca02bc173118a3c0c0aa86cd0db20b543338f6f00ae167a0b9c8c51e06137405580b105ae41120a2cf03118a1274153814502ab135c8c491870ae212c44588b3b18be47e443d834a828b124400784451ce1021e0438b68811f3c0478d856d0aca413c95f812f011d036606c81451a4e0cd46994145867e0ce46e740d9994e049c663409185b62ada03ec0910d6201f41ca84c680fb3eec06c80d7007201f206cc0d700120512048c0110121018606c815500c1024600480d701220b42086cdc11ce235646cb91c71c31024606b80910d5a1ad436a81730e8a1d2c14c810c82e7035c048911502e501f603e828682e700240e6807d20ed0246048800900223cd406b4091897e0244880409d864e32ea048c01101be46bc0be4025804a0272000c001012105b60129050812f000404b4167800222fa047c025011d044e012811282cb00040d54163800205da0b0c02512a903c600080f0803f000400f40bf800202fa0afc0011271055e00082ec81db00040764149804a0fea0a3c001135105060008140828b00044a84137804a1b3a099c0250de504c60128b10825f009413c4123800220f2090c00114f5046e000853e822b00040d7400d80020032086c025068d042e0008ee0820f00947164103800223da07fc02519d903ee01281d081f300048e440f580024732073c0011381037e000916a81b7009410540d580020352069c00101a5035e00080d6819b00044a640cb800224fa062c00112890306000893c817b00044a3409f8002250a04cc0011281024e000896c81230d64862408381920b62032c5850afe34da029c9d706bd)))) (q (q (ReplayFast.packedGroup 6 0x3eec00782d903ed006e7dd800101be309c06b82a5009a1304002801b05f2413c6a2808f00a21d7c013c033067e1ea200dcfbb0002013406f8c2701ae0a94002878f0b421ecc3a987f509761c7497c87cf01823c04019875e800b000400484c31f76069426080e4800300040d28fbb0002006c4e980c91d5e012c0784001800a006c01380631f76000406b805501aa268c7818f9f0072003c89d81e11131009e3d180050e361c8438e876f09863eec00080d709e2006c3c7802700a60e3401882c1097613645004031854616ec1a5835c804f04dc82a8f03010204ca000cfbb004e00c404b800080631e3c3a9871d0036077436040018f1e009c3a980051f763c0c06f803109860002018c35d06be0e347bd4027800a006c0318027006100ce01f87a9240a0862018c0390006106425d845f0075009e7dd8096800b006c3c7854f044200143ac8757204e1ad47998647206a054474382ce800b1e3c2a78221208a3eec06b801b063a077400187590072003c0028f030816196c48e863e80370be439380eb05d5001e87a915d2281000e00182cf012a000c2078415082e00c402a80271e06046400380ef1856426409d82e505ce3a3400d40318096017409a402780aa3c0c08c80071856426417282e70dae006e13d87308007103c20a8417004e00fc00d82a5000600cc13d88f505a21f5c3ec8eb10f3e4b6c2e0803116822dfc1618e588067009c023803303fa048c20a80270036000c01f82a522ba02240a4917105a201145bd8666808b00fc3d482db092604ac10c4033882a009c00d8151081e30ac168401b808a3c7408581168007019c0018039081e01340038089012a355c444803f004e35643af80f5003605ec0a580ff00ca037465181111c8e00ca033c04d007e103c00180391aae3524004827b21ea0ed4684401b87ce019a001c01b082e000c034803f20b643d2034c0690036105c0018145001243d2034c01b1946356c24e84171aae000c87a91d100122c6c2ab40678ebe040c0bd401b80ba01fc00d817b1ab1006e0d38000800701fc6ad84171aae1604651849d099e209441188970f3e019c00180091a45000e6518d5b099e208c3cf84171aae16046ac80030e6e0d0c11787348007000c07482a5159234c2001ccf719ea0f9c3d482a7088247446518cf11632334c001801b0bd2446401b4067867a2e4437285c280cb135c05391192242180c1688f1c80bb038c03780c2809f0134041401180d2004404980bb03362a0c02784f10a362a3c54d805d08ce299c423826d10d6019c59e8a76809f0044261899500ca1da43b58793151e0174533826d20de0b94174838d027e00d435d804f02fe1162034c01109862654049823b048a171c83b8a6704ca01a44e981c909822a9c76d838880d3146c4e9405d8022130c4ca816907aa02ec049823b03362a0c31c80e100d213c428d8a9b08ce1074423884f107e070453b8067052a0ebc577900304de017422480b525660b42034c01101762a0c31c819b00ca1df43b387931d3a38c45538a770d8e107c54d81a51f7213fc1684065848a153a027c03500222a9c34c8a8e804f0694013403b80461d143a5874f0b621024205806900da3c0c15480e6806334e46bf4023802200e401191150296106401c874f00c6008c88a8d4301e600c48278f0f014e040c26b84df015618ec22d82070022035c25984c70302243c152803b007e0ac48ae8e4f1daa354c19a8d82807700fc34a8e47024e00d2011c03900c603cc018904f0e96004405587450e9e1a2c011842f01ee0464103877701b6167401d86c309e2383400780d502be02fc03a878510f20ffc45590bf0dd20e0c68e837923a900ee2788c2b0212308c4d1800f024201dc0af80bf00ea21e443b84190f861f2c039818f1e7202544bc4023804602c48c78961235e0b54007832902bd00c63a580110e8a1d3c35a86ad0062035c01d869f1ede0b4201dc74b00c60044018814b01ce029c88a8745083216c431d8161040e109c027403181e61d3c3a587450156018c26b80110d6a1ab401d831d01ee02cc16080d5134601dc1e2800f03ee02fc0a380fb01fa058449b80f91346003c0fb80f3017e00e406a87850e9e13c434583e721de128404d81e1027234bc0188e1700ca0daa07ec7850e9613c434585fb0d861b9c22284a1007e078409c90ef0062381c2f78c0081f7102c07cc445007d03de3a782d88077423c01d82d70167199c84c85b11edd00ee7cf88590582003c01f803b0072350c222810c80c7018c055c519015602cc28c81dd0e9e0b52059c51903ba3eec3a782d101ad02ae055842d01ee02ca016c02d151503d6016815281d300b40a740d5805a2822066c02d02b9031601687c6817700b455240ab815602ce0ee904481470b1c12685a50afe0cc429c91370fad00be016802e80eb00b44d18a091d1e051a038cfed007d015e01f8685006d00660378071005a10342098f0300724abc03a801905b202b408c85e702b6028c02b802e80eb006402a801105b2046461585e7031a05347484071882601bc2068071024630ac0a84071803201bc209812302a2029c16880d480df00b401c807480bf00b413285bd00aa03bc0a780f9015209b446481ca809703140ab4049864e370a023c04502cd007600e804b02cd002e3bf86c5042e002c40a924d10be) (ReplayFast.packedGroup 5 0x7e01a800f003d00be0968f2d1642442a010c0550072007e8ae8232802300e400840178072005a00ec003006a049c5ff8cc7067e371470b80150a0e04f42498499008214b46e680d91b9207946e3401980320cfc2f04019813a334a00bc00706bd004e1cb80348023001c00a400f806a182c7798020801b331c003c00700060064000802f0519002e000802e800f001c00180190519001e000801f003a0b62000c001034a001c16c40018002015406a8007098212ec2618003007a03bc08c800f001a221c008860f116e032c04c80bd00162d2c04f400f800200f400384c10976104c20688c51e0642647ea854b24b20474172400d81aa00044d1800f027602a40ac819b047a00c407740078076001c02684c10976000c00080550186003435d8037008a011c00b915f0026010e021804b01aa0a5406240438086334a025d13b2282124c0aa40138006013401d8419098200040068d3f0976011c009840908be1aec022929b0209011e000803b0976003426086bb009a00dc0018045014a034c94d8105076e0a1a022c003009a10641a981c4801b00ec0068003009a1064061801d0389003625d8007009a003201dc007009a12ec01c8019001b2c640ba83130069001e02684c1000201540038039081a00640069099047a0b4401d829505324a6c08780510ebe26bc038403b85a20a5414c909d1e1e37da003c02d009a000c02a80c3000d00de00180391a7e2ee2018c1cb0d222022005c691001500ae00180290506179c02f402980060a32013c35b018e00d2011c35d006900866528d070041006e8f78418802b2c6c1af8034801f1aec050400580060a2a000c0011f76130c0ad801b098200143c78015007e00a401b8929209e003c06b82a51c8e008c2a781f1043a47947804023800a1464011802680530054002802900563c0c01188c4805700e40018fbb01be079c05c4029802a00047dd84c302b6006c00285a10052037c25d8482805300ac01f40158982001401880150976156200ac04d001e00047dd84c302b6000c5e784130816006c002872f002a167412880d1015e00a401d8afb17c900ee1ec805b00760cc405182c70fae11b405b88e880530f64007819d1ce23044739868f01450056026800f00023eec261815b00062f3c209840b003600143978fa1002a094406880af03b200a41ec805b007610fc19880a3058e1f5c3ef87d911d21e6c3d7879f016e11b41fc403b99ea39fc2df8e70802b3e8400a8005098200c4026800f00023eec261815b209e022c218867d20ea269c04b815e806300043c785190b42153c24f859d03f608740b64027804e014200dc0050036)) (q (ReplayFast.packedGroup 4 0x9a004c007001a0e5c00e803900160b3c03e9175001a002402a8003050e002c16882cf00320c748ad8017072a0e5c20c800105b61a1400d84c7008601e425a82a8803b0034007835c803300fc00bc007009a104c001828704ca0154006838d072e0e0c007835d00f61a2c06a80a901de056476381ca801b000c00b828d007200d4007832d15aa003200bc035001e006400b803911a5005e007861b1c2e021400b4019801200d400f803101da015401a800f00062b3400c801d00c2009447a80210fb2194c3cf80870aa21cbc36f86ba806300240668007004a03d4010401f809a007a012c32720c500860078dab067e330200fc009006a003c03d801f010a005c07a8dab065e389a00fc0030b7a01ec0048035001e2b3407a8119015a065c01289e2803b003c0018c01067e0c9c5ef4017801e0d04024400f801e0134007841300060a3400482d90015003e00e8009002e003c01c800317aa440c79a8705015a201a007c01f003a002400b827d000e3cac01a805500060184683825f1802334c3eb83451d6235bc02c826706c2003c010401f802e01540018bd5000e007a00ec011002e0154003801c802f005c005831d00aa005c004803104fa0d341c68f3522160a5c0194017802e00c60008003051a0d3c1cb834d072a015402b915d007d) (q (ReplayFast.packedGroup 3 0xb443058f3505ba0072002c007001a00140d282d1009e000400a801f002e0242006c013000300a400080210006009a000c0070042069400c80030002131c007807b05a244541438031001a033c08382dd05b61824154895903ba0542006c52b080e003200cc019034a0b6402681a5004600bc0ba801b005900860148025012a0a1c1c884bf011a06b401985b908323df4790906500420ca2019c04d00f500be0178034806301f401a400980121d7a013c31d13c10096376803480430c744a4401fa5ca00d200ec31d158d006e00490f480330e3401a40178d5600d2007c34f006900366aa8009800e0024001800f00d6) (ReplayFast.packedGroup 1 0x4005802b00030004008800104fa0b3c0008413034a359c83b8f0f00110006003802900021c140008393000a06940018709050e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31849 : (runProg 6 (evenMask 217) (s31849,get4 s31849 0) p31849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h40 h82 h84 h87 h88 h94 h96 h100 h102 h104 h106 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s31849 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3557,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z718 u94 94),(R (R (R Z5366 u32 32) u96 96) u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u100 Z1797 100),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2744 113),(R Z7693 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3764,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u84 Z1016 84),(R (R Z5730 u32 32) u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z2130 u106 106),(R (R Z7009 u40 40) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2953 113),Z7839,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z375 u40 40),(R (R (R Z4525 u32 32) u96 96) u106 106),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1264,Z6124,Z1264,Z1264⟩,⟨(R u38 Z2356 38),Z7168,(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u108 Z3111 108)⟩,⟨⟨Z565,(R (R Z4968 u32 32) u96 96),Z565,Z565⟩,⟨(R Z1393 u95 95),(R Z6532 u94 94),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2543 49),(R (R Z7382 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z744 79),Z5414,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1887,Z6879,Z1887,Z1887⟩,⟨Z2792,(R Z7727 u94 94),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z221 65),Z3842,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1064 87),(R (R Z5749 u32 32) u96 96),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R Z2162 u44 44),(R Z7043 u82 82),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z2988⟩,⟨⟨(R u65 Z440 65),Z4735,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1290,(R Z6200 u82 82),Z1290,Z1290⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z7228 u82 82),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,(R u127 Z3154 127)⟩,⟨⟨Z603,Z5075,Z603,Z603⟩,⟨Z1454,Z6600,Z1454,Z1454⟩,⟨Z2594,(R Z7578 u94 94),Z2594,Z2594⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z785 79),(R Z5567 u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z1941 38),Z6934,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 (R u87 Z2841 87) 127),Z7755,(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩⟩,⟨⟨Z268,Z3879,Z268,Z268⟩,⟨(R u24 Z1092 24),(R Z5964 u82 82),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z7105,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,(R Z3017 u106 106)⟩,⟨⟨Z480,Z4793,Z480,Z480⟩,⟨Z1306,(R (R Z6268 u40 40) u104 104),Z1306,Z1306⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7253 u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3203⟩,⟨⟨(R u15 Z634 15),(R (R Z5145 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1509,(R (R Z6652 u40 40) u104 104),Z1509,Z1509⟩,⟨Z2658,(R (R Z7616 u40 40) u104 104),Z2658,Z2658⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z888 u20 20),(R (R Z5604 u32 32) u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z2028 u104 104),Z6981,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7797 u40 40) u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4146 u32 32) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u87 Z1174 87),Z6052,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2338,Z7133,Z2338,Z2338⟩,Z3073⟩,⟨⟨(R Z511 u106 106),(R (R (R Z4852 u32 32) u96 96) u106 106),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1341,Z6456,Z1341,Z1341⟩,⟨(R u49 Z2524 49),(R Z7287 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3237 63)⟩,⟨⟨Z688,(R Z5333 u106 106),Z688,Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6737 u94 94),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2690 100),Z7651,(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3566,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z722 u94 94),(R (R Z5370 u32 32) u96 96),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1817,Z6844,Z1817,Z1817⟩,⟨Z2755,(R Z7701 u94 94),Z2755,Z2755⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3773,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R (R Z5734 u32 32) u96 96) u106 106),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2135,(R (R Z7016 u40 40) u104 104),Z2135,Z2135⟩,Z2961⟩,⟨⟨(R Z401 u104 104),(R (R Z4532 u32 32) u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1271,Z6140,Z1271,Z1271⟩,⟨Z2361,(R (R (R Z7181 u40 40) u82 82) u104 104),Z2361,Z2361⟩,(R u108 Z3116 108)⟩,⟨⟨Z579,(R (R Z5004 u32 32) u96 96),Z579,Z579⟩,⟨Z1404,(R (R Z6543 u40 40) u104 104),Z1404,Z1404⟩,⟨(R u49 Z2547 49),(R (R (R Z7437 u40 40) u94 94) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z750 79),(R (R Z5521 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1912,(R Z6890 u94 94),Z1912,Z1912⟩,⟨Z2801,Z7733,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z232 65),Z3858,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1078 24),(R Z5817 u106 106),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2212 u44 44),(R Z7050 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z2992⟩,⟨⟨(R u65 Z449 65),Z4747,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1294,(R (R (R Z6208 u40 40) u82 82) u104 104),Z1294,Z1294⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z7237 u82 82),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u108 Z607 108),Z5084,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1471,Z6616,Z1471,Z1471⟩,⟨(R u49 Z2610 49),(R Z7585 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3683,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u79 Z793 79),Z5572,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u38 Z1945 38) u40 40),Z6959,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u127 (R u87 Z2850 87) 127),Z7764,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨Z284,Z3883,Z284,Z284⟩,⟨Z1096,Z5992,Z1096,Z1096⟩,⟨Z2295,Z7112,Z2295,Z2295⟩,(R u63 Z3037 63)⟩,⟨⟨Z486,Z4813,Z486,Z486⟩,⟨Z1312,Z6292,Z1312,Z1312⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R (R Z7258 u40 40) u82 82) u104 104),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3214⟩,⟨⟨(R u79 Z648 79),(R Z5174 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1519,Z6696,Z1519,Z1519⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z7635 u94 94),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z5625 u106 106),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z2086,(R Z6990 u94 94),Z2086,Z2086⟩,⟨Z2912,(R (R Z7802 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4270 u32 32) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z6068,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2343,(R (R Z7138 u40 40) u104 104),Z2343,Z2343⟩,(R Z3094 u44 44)⟩,⟨⟨(R u15 Z518 15),(R (R Z4856 u32 32) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1366,Z6472,Z1366,Z1366⟩,⟨(R u113 Z2528 113),(R Z7291 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3249 127)⟩,⟨⟨Z693,Z5337,Z693,Z693⟩,⟨(R Z1736 u36 36),Z6744,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2700,Z7665,Z2700,Z2700⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3578,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z728 15),(R Z5399 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1854 100),(R (R Z6863 u40 40) u104 104),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2768,(R Z7711 u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u100 Z185 100),Z3799,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1046 u23 23),(R (R Z5740 u32 32) u96 96),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2144,(R (R Z7021 u40 40) u104 104),Z2144,Z2144⟩,Z2977⟩,⟨⟨Z406,(R (R Z4540 u32 32) u96 96),Z406,Z406⟩,⟨Z1280,Z6156,Z1280,Z1280⟩,⟨(R u38 Z2365 38),(R Z7215 u82 82),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u63 Z3125 63)⟩,⟨⟨(R Z590 u44 44),(R (R Z5009 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u84 Z1428 84),Z6564,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2551 49),(R (R Z7468 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u127 Z3295 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z5536 u32 32) u96 96),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1922 u102 102),Z6899,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2805 u102 102),Z7744,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3864,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1082,(R Z5849 u106 106),Z1082,Z1082⟩,⟨(R u108 Z2219 108),Z7062,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3004⟩,⟨⟨Z459,(R Z4761 u106 106),Z459,Z459⟩,⟨Z1298,(R Z6232 u82 82),Z1298,Z1298⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3182⟩,⟨⟨Z612,Z5111,Z612,Z612⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z6632 u40 40) u104 104),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2632 113),Z7597,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3359⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3697,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5580,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,Z6972,Z1977,Z1977⟩,⟨(R u24 Z2866 24),(R (R Z7769 u40 40) u104 104),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z294,Z3987,Z294,Z294⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R Z6004 u40 40) u104 104),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2315,(R Z7120 u94 94),Z2315,Z2315⟩,(R u127 Z3051 127)⟩,⟨⟨Z497,(R Z4819 u106 106),Z497,Z497⟩,⟨Z1324,(R Z6408 u94 94),Z1324,Z1324⟩,⟨(R u49 Z2509 49),(R Z7270 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3224⟩,⟨⟨(R u79 Z659 79),Z5183,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1526 u32 32),Z6719,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u84 Z2680 84),(R Z7640 u94 94),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3463⟩⟩,⟨⟨⟨Z139,Z3741,Z139,Z139⟩,⟨(R u87 (R u84 Z950 84) 87),(R (R Z5659 u32 32) u96 96),(R u87 (R u84 Z950 84) 87),(R u87 (R u84 Z950 84) 87)⟩,⟨Z2105,Z6995,Z2105,Z2105⟩,⟨(R u49 Z2929 49),(R (R Z7821 u40 40) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4380 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R u24 (R (R Z1204 u20 20) u23 23) 24) u32 32),Z6080,(R (R u24 (R (R Z1204 u20 20) u23 23) 24) u32 32),(R (R u24 (R (R Z1204 u20 20) u23 23) 24) u32 32)⟩,⟨Z2348,(R (R Z7154 u40 40) u104 104),Z2348,Z2348⟩,Z3099⟩,⟨⟨(R u79 Z543 79),(R (R Z4910 u32 32) u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1371,(R Z6496 u94 94),Z1371,Z1371⟩,⟨(R u113 Z2534 113),(R (R Z7355 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3254 127)⟩,⟨⟨Z697,(R Z5345 u106 106),Z697,Z697⟩,⟨Z1782,(R (R (R Z6757 u40 40) u82 82) u104 104),Z1782,Z1782⟩,⟨(R u49 Z2719 49),(R (R Z7671 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3598,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z735 15),Z5408,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z6868 u40 40) u104 104),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2781,(R (R (R Z7716 u40 40) u94 94) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z200 1),Z3828,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1053 87),(R (R Z5745 u32 32) u96 96),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2154,Z7033,Z2154,Z2154⟩,Z2981⟩,⟨⟨(R u1 Z423 1),(R (R Z4548 u32 32) u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1286,(R Z6184 u82 82),Z1286,Z1286⟩,⟨Z2377,(R Z7223 u82 82),Z2377,Z2377⟩,(R u63 Z3140 63)⟩,⟨⟨(R u108 Z595 108),(R Z5037 u106 106),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u84 Z1440 84),(R (R Z6576 u40 40) u104 104),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2572 113),(R (R Z7473 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3666,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z762 15),(R (R Z5540 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1931 38),(R (R Z6906 u82 82) u94 94),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2814 63),(R (R Z7750 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z261,Z3874,Z261,Z261⟩,⟨(R u24 Z1088 24),Z5890,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2241,(R Z7096 u94 94),Z2241,Z2241⟩,Z3013⟩,⟨⟨Z472,Z4785,Z472,Z472⟩,⟨Z1302,(R Z6252 u94 94),Z1302,Z1302⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7247 u82 82) u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3196⟩,⟨⟨(R u15 Z621 15),Z5124,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1505,(R (R Z6644 u40 40) u104 104),Z1505,Z1505⟩,⟨(R u113 Z2636 113),Z7609,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3706,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5587 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2002 u40 40),Z6976,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2886,(R (R Z7780 u40 40) u104 104),Z2886,Z2886⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4008 u32 32) u96 96),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),Z6028,(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2327,(R Z7126 u94 94),Z2327,Z2327⟩,(R u127 Z3062 127)⟩,⟨⟨(R Z507 u106 106),Z4825,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1337 u94 94),(R (R Z6423 u40 40) u104 104),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u49 Z2516 49),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u49 Z2516 49),(R u49 Z2516 49)⟩,(R Z3228 u94 94)⟩,⟨⟨Z676,Z5190,Z676,Z676⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6727,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u84 Z2686 84),(R (R Z7645 u40 40) u104 104),(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3489⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3760,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u87 Z961 87),Z5682,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2121,Z7000,Z2121,Z2121⟩,⟨(R u113 Z2943 113),(R (R Z7829 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z353,(R (R Z4470 u32 32) u96 96),Z353,Z353⟩,⟨Z1236,Z6100,Z1236,Z1236⟩,⟨Z2352,Z7159,Z2352,Z2352⟩,(R u108 Z3107 108)⟩,⟨⟨(R u79 Z555 79),Z4940,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1382,(R (R (R Z6508 u40 40) u94 94) u104 104),Z1382,Z1382⟩,⟨(R u113 Z2538 113),(R (R Z7370 u40 40) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 Z3260 127)⟩,⟨⟨Z708,Z5349,Z708,Z708⟩,⟨(R Z1788 u36 36),Z6791,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2733 113),Z7684,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3559,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z719,(R (R Z5367 u32 32) u96 96),Z719,Z719⟩,⟨(R u100 Z1798 100),(R Z6835 u94 94),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2745 113),(R Z7695 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3765,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u88 88),(R (R Z5731 u32 32) u96 96),(R (R u84 (R Z1017 u82 82) 84) u88 88),(R (R u84 (R Z1017 u82 82) 84) u88 88)⟩,⟨(R Z2131 u106 106),Z7012,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2955 113),Z7841,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z380,(R (R (R Z4527 u32 32) u96 96) u106 106),Z380,Z380⟩,⟨Z1265,(R Z6128 u94 94),Z1265,Z1265⟩,⟨(R u38 Z2357 38),Z7169,(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3112⟩,⟨⟨Z567,Z4976,Z567,Z567⟩,⟨Z1394,Z6536,Z1394,Z1394⟩,⟨(R u49 Z2544 49),Z7387,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3267 63)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z746 79),Z5415,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1891,Z6880,Z1891,Z1891⟩,⟨Z2794,(R Z7728 u94 94),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z225 65),Z3847,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1074,(R (R Z5750 u32 32) u96 96),Z1074,Z1074⟩,⟨Z2189,(R (R (R Z7046 u40 40) u82 82) u104 104),Z2189,Z2189⟩,Z2989⟩,⟨⟨(R u65 Z441 65),Z4737,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1291,(R Z6204 u82 82),Z1291,Z1291⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R (R Z7231 u40 40) u82 82) u104 104),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u108 Z604 108),(R (R Z5077 u32 32) u96 96),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1466,(R (R Z6603 u40 40) u104 104),Z1466,Z1466⟩,⟨(R u49 Z2596 49),(R Z7580 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z786 79),(R Z5568 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1942 38),(R (R Z6939 u40 40) u104 104),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2846 127),Z7756,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z275,Z3880,Z275,Z275⟩,⟨Z1093,Z5968,Z1093,Z1093⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z7107 u94 94),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3018⟩,⟨⟨Z481,Z4794,Z481,Z481⟩,⟨Z1307,Z6272,Z1307,Z1307⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z7254 u82 82),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3208⟩,⟨⟨(R u79 Z645 79),(R (R Z5146 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,Z6660,Z1510,Z1510⟩,⟨(R Z2668 u36 36),(R (R Z7617 u40 40) u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z889,(R (R Z5605 u32 32) u96 96),Z889,Z889⟩,⟨Z2029,(R Z6982 u94 94),Z2029,Z2029⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7799 u40 40) u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4147 u32 32) u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z6056,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2339,Z7134,Z2339,Z2339⟩,Z3082⟩,⟨⟨Z512,(R (R Z4853 u32 32) u96 96),Z512,Z512⟩,⟨Z1343,Z6460,Z1343,Z1343⟩,⟨(R u113 Z2525 113),(R Z7288 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3241 63)⟩,⟨⟨Z689,Z5334,Z689,Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6738,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2691 84),(R (R Z7653 u40 40) u104 104),(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3569,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z723 u94 94),(R (R Z5371 u32 32) u96 96),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6847,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u38 Z2756 38),(R (R (R Z7705 u40 40) u94 94) u104 104),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u84 Z179 84),Z3774,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u84 Z1021 84) u88 88),(R (R (R Z5735 u32 32) u96 96) u106 106),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2141,(R (R Z7018 u40 40) u104 104),Z2141,Z2141⟩,Z2965⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4534 u32 32) u96 96),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1273,(R (R Z6143 u40 40) u104 104),Z1273,Z1273⟩,⟨(R u38 Z2362 38),(R (R Z7191 u82 82) u94 94),(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u108 Z3117 108)⟩,⟨⟨(R Z587 u44 44),(R (R (R Z5005 u32 32) u96 96) u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1410,(R (R Z6544 u40 40) u104 104),Z1410,Z1410⟩,⟨(R u49 Z2548 49),(R Z7442 u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z751 79),Z5531,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1918 u102 102),Z6891,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2802 u102 102),(R (R Z7734 u40 40) u104 104),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1079 24),(R Z5819 u106 106),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2214 u44 44),(R Z7052 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z2995⟩,⟨⟨(R u65 Z450 65),Z4754,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1295,(R Z6212 u82 82),Z1295,Z1295⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z7238 u82 82) u94 94),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,(R u127 Z3166 127)⟩,⟨⟨Z608,Z5102,Z608,Z608⟩,⟨Z1490,Z6624,Z1490,Z1490⟩,⟨(R u113 Z2621 113),(R Z7586 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z810 u96 96),Z5574,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z6960 u94 94),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u127 (R u87 Z2852 87) 127),Z7765,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨Z285,Z3884,Z285,Z285⟩,⟨Z1101,Z5996,Z1101,Z1101⟩,⟨Z2300,Z7114,Z2300,Z2300⟩,(R u127 Z3045 127)⟩,⟨⟨Z488,Z4814,Z488,Z488⟩,⟨Z1314,Z6316,Z1314,Z1314⟩,⟨(R u108 Z2492 108),(R Z7261 u82 82),(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3215⟩,⟨⟨(R u79 Z656 79),(R Z5175 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1520,Z6700,Z1520,Z1520⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R (R Z7636 u40 40) u94 94) u104 104),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z941 u20 20),Z5640,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2089,(R Z6991 u94 94),Z2089,Z2089⟩,⟨(R u49 Z2917 49),Z7813,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R (R Z4271 u32 32) u96 96),(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨(R (R u87 Z1181 87) u95 95),Z6072,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2344,(R (R Z7145 u40 40) u104 104),Z2344,Z2344⟩,(R Z3095 u44 44)⟩,⟨⟨(R u15 Z519 15),(R (R Z4857 u32 32) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1367,Z6480,Z1367,Z1367⟩,⟨(R u113 Z2529 113),(R (R Z7325 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3250 127)⟩,⟨⟨Z694,Z5339,Z694,Z694⟩,⟨(R u100 Z1754 100),Z6747,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2706 49),(R (R Z7667 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z731 15),(R Z5401 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z6865 u40 40) u104 104),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u38 Z2769 38),(R (R (R Z7712 u40 40) u94 94) u104 104),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3800,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1048,(R (R Z5741 u32 32) u96 96),Z1048,Z1048⟩,⟨Z2145,Z7023,Z2145,Z2145⟩,Z2978⟩,⟨⟨(R u1 Z411 1),(R (R Z4542 u32 32) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1282,Z6164,Z1282,Z1282⟩,⟨(R u38 Z2366 38),(R (R Z7216 u82 82) u94 94),(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u63 Z3126 63)⟩,⟨⟨(R Z591 u44 44),(R (R Z5010 u32 32) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u84 Z1429 84),Z6568,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2568 113),(R (R Z7470 u40 40) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3296 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z758,(R (R Z5537 u32 32) u96 96),Z758,Z758⟩,⟨Z1923,Z6900,Z1923,Z1923⟩,⟨Z2806,Z7745,Z2806,Z2806⟩⟩,⟨⟨Z244,Z3866,Z244,Z244⟩,⟨Z1085,(R Z5851 u106 106),Z1085,Z1085⟩,⟨(R u108 Z2223 108),Z7067,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3006⟩,⟨⟨Z460,Z4764,Z460,Z460⟩,⟨Z1299,Z6236,Z1299,Z1299⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7244 u82 82) u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3192⟩,⟨⟨Z618,Z5112,Z618,Z618⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z6639 u40 40) u104 104),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2633 113),(R (R Z7598 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3375⟩⟩,⟨⟨⟨Z88,Z3699,Z88,Z88⟩,⟨(R u49 (R u1 Z831 1) 49),Z5581,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1989,Z6973,Z1989,Z1989⟩,⟨(R u24 Z2872 24),(R (R Z7776 u40 40) u104 104),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4005 u32 32) u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1125 u82 82) u88 88),Z6008,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2318,(R (R (R Z7121 u40 40) u94 94) u104 104),Z2318,Z2318⟩,(R u127 Z3056 127)⟩,⟨⟨Z499,Z4821,Z499,Z499⟩,⟨Z1330,Z6412,Z1330,Z1330⟩,⟨(R u49 Z2511 49),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R Z3225 u94 94)⟩,⟨⟨(R u79 Z660 79),Z5186,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6720 u94 94),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u100 Z2681 100),(R Z7641 u94 94),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3465⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨(R u84 Z951 84),(R (R Z5660 u32 32) u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2107,Z6997,Z2107,Z2107⟩,⟨(R u49 Z2930 49),(R (R Z7822 u40 40) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z4401,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R u24 (R (R Z1205 u20 20) u23 23) 24),Z6088,(R u24 (R (R Z1205 u20 20) u23 23) 24),(R u24 (R (R Z1205 u20 20) u23 23) 24)⟩,⟨Z2349,(R (R Z7155 u40 40) u104 104),Z2349,Z2349⟩,(R u108 Z3100 108)⟩,⟨⟨(R u79 Z544 79),Z4917,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1375,(R Z6500 u94 94),Z1375,Z1375⟩,⟨(R u113 Z2535 113),Z7356,(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3255 127)⟩,⟨⟨Z702,Z5346,Z702,Z702⟩,⟨Z1783,(R Z6760 u82 82),Z1783,Z1783⟩,⟨(R u113 Z2727 113),(R (R Z7672 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3602,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z741 15),Z5411,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1871,Z6870,Z1871,Z1871⟩,⟨Z2783,(R (R (R Z7717 u40 40) u94 94) u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u1 Z201 1),Z3829,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1057,(R (R Z5746 u32 32) u96 96),Z1057,Z1057⟩,⟨Z2155,(R Z7040 u82 82),Z2155,Z2155⟩,Z2984⟩,⟨⟨(R u1 Z426 1),(R (R Z4550 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1287,(R Z6188 u82 82),Z1287,Z1287⟩,⟨Z2378,(R Z7224 u82 82),Z2378,Z2378⟩,(R u127 Z3151 127)⟩,⟨⟨Z599,(R Z5038 u106 106),Z599,Z599⟩,⟨(R Z1443 u96 96),Z6580,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2573 113),(R Z7567 u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u15 Z763 15),(R (R Z5541 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1932 38),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2834 127),(R (R Z7751 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u38 Z262 38),Z3875,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u24 Z1089 24),Z5918,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z7097,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,(R Z3014 u106 106)⟩,⟨⟨Z473,Z4786,Z473,Z473⟩,⟨Z1303,Z6256,Z1303,Z1303⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7249 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3198⟩,⟨⟨(R u15 Z622 15),(R (R Z5127 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1506,(R (R Z6647 u40 40) u104 104),Z1506,Z1506⟩,⟨Z2645,(R (R Z7612 u40 40) u104 104),Z2645,Z2645⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z885 u20 20),(R (R Z5600 u32 32) u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2016,Z6978,Z2016,Z2016⟩,⟨Z2896,(R (R Z7781 u40 40) u104 104),Z2896,Z2896⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4078 u32 32) u96 96),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u87 Z1167 87),Z6032,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2328,(R Z7127 u94 94),Z2328,Z2328⟩,(R u127 Z3063 127)⟩,⟨⟨(R Z508 u106 106),(R (R Z4827 u32 32) u96 96),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R Z1338 u82 82),(R (R Z6424 u40 40) u104 104),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u49 Z2517 49),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u49 Z2517 49),(R u49 Z2517 49)⟩,(R Z3229 u94 94)⟩,⟨⟨Z677,Z5327,Z677,Z677⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6728,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2687 100),Z7646,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3491⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3761,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1004 84),(R (R (R Z5725 u32 32) u96 96) u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2122,(R (R Z7002 u40 40) u104 104),Z2122,Z2122⟩,⟨(R u113 Z2946 113),(R (R Z7830 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4472 u32 32) u96 96),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1259,(R Z6104 u82 82),Z1259,Z1259⟩,⟨(R u38 Z2353 38),Z7160,(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3108⟩,⟨⟨(R u79 Z556 79),(R (R Z4941 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1389 u95 95),(R Z6512 u94 94),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2540 113),(R (R Z7379 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨Z710,Z5351,Z710,Z710⟩,⟨(R Z1789 u36 36),(R (R Z6811 u40 40) u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2738 113),(R Z7689 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3560,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z720 u94 94),(R (R Z5368 u32 32) u96 96),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u100 Z1799 100),(R (R Z6841 u40 40) u104 104),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2750,(R Z7696 u94 94),Z2750,Z2750⟩⟩,⟨⟨(R u100 Z174 100),Z3767,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u88 88),(R (R (R Z5732 u32 32) u96 96) u106 106),(R (R u84 (R Z1018 u82 82) 84) u88 88),(R (R u84 (R Z1018 u82 82) 84) u88 88)⟩,⟨(R Z2133 u106 106),Z7013,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2956 113),Z7852,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z390,(R (R (R Z4528 u32 32) u96 96) u106 106),Z390,Z390⟩,⟨Z1267,Z6132,Z1267,Z1267⟩,⟨(R u38 Z2359 38),Z7171,(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R u108 Z3113 108)⟩,⟨⟨Z573,(R (R Z4980 u32 32) u96 96),Z573,Z573⟩,⟨Z1397,Z6540,Z1397,Z1397⟩,⟨(R u49 Z2545 49),(R (R Z7416 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z747 79),Z5417,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1897,Z6881,Z1897,Z1897⟩,⟨Z2797,(R Z7729 u94 94),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z226 65),Z3848,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1076,(R (R Z5751 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2203,(R Z7047 u82 82),Z2203,Z2203⟩,Z2990⟩,⟨⟨(R u65 Z446 65),(R (R Z4740 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1292,(R (R (R Z6205 u40 40) u82 82) u104 104),Z1292,Z1292⟩,⟨(R Z2397 u106 106),(R Z7232 u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u127 Z3163 127)⟩,⟨⟨Z605,(R Z5081 u106 106),Z605,Z605⟩,⟨Z1467,(R (R Z6604 u40 40) u104 104),Z1467,Z1467⟩,⟨(R u49 Z2597 49),(R (R (R Z7581 u40 40) u94 94) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z788 79),(R Z5569 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1943 38),Z6943,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 (R u87 Z2847 87) 127),Z7757,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨Z276,Z3881,Z276,Z276⟩,⟨Z1094,Z5980,Z1094,Z1094⟩,⟨(R u108 (R u100 Z2288 100) 108),Z7108,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,(R u63 Z3024 63)⟩,⟨⟨Z483,Z4795,Z483,Z483⟩,⟨Z1308,Z6280,Z1308,Z1308⟩,⟨(R Z2477 u44 44),(R Z7255 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3209⟩,⟨⟨(R u79 Z646 79),(R (R Z5147 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1517,Z6668,Z1517,Z1517⟩,⟨(R Z2669 u20 20),(R Z7633 u94 94),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3721,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z917,(R (R Z5606 u32 32) u96 96),Z917,Z917⟩,⟨Z2083,(R Z6984 u94 94),Z2083,Z2083⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7800 u40 40) u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4148 u32 32) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R Z6060 u94 94),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2341,Z7135,Z2341,Z2341⟩,Z3086⟩,⟨⟨(R u15 Z513 15),(R (R Z4854 u32 32) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1363,(R (R Z6467 u40 40) u104 104),Z1363,Z1363⟩,⟨(R u113 Z2526 113),(R Z7289 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3247 63)⟩,⟨⟨Z690,Z5335,Z690,Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6741 u40 40) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 (R u84 Z2692 84) 100),(R (R Z7660 u40 40) u104 104),(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3572,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u15 Z726 15),(R (R Z5372 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z6856 u40 40) u104 104),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u38 Z2765 38),(R Z7708 u94 94),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u84 Z181 84),Z3793,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u88 88),(R (R (R Z5736 u32 32) u96 96) u106 106),(R (R u84 (R Z1022 u82 82) 84) u88 88),(R (R u84 (R Z1022 u82 82) 84) u88 88)⟩,⟨Z2142,(R (R Z7019 u40 40) u104 104),Z2142,Z2142⟩,Z2966⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4536 u32 32) u96 96),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1274,(R (R Z6144 u40 40) u104 104),Z1274,Z1274⟩,⟨(R u38 Z2363 38),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3119⟩,⟨⟨(R Z588 u44 44),(R (R Z5006 u32 32) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u84 Z1422 84),Z6548,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u49 Z2549 49),(R (R Z7446 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z753 79),(R (R Z5534 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1919 u102 102),(R (R Z6894 u40 40) u104 104),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2803 u102 102),Z7740,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3861,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1080 24),(R Z5839 u106 106),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u108 Z2217 108),Z7058,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z2998⟩,⟨⟨(R u65 Z452 65),Z4755,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1296,(R Z6220 u82 82),Z1296,Z1296⟩,⟨Z2401,(R (R Z7239 u82 82) u94 94),Z2401,Z2401⟩,Z3175⟩,⟨⟨(R u108 Z610 108),(R (R Z5104 u32 32) u96 96),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1491,Z6628,Z1491,Z1491⟩,⟨(R u113 Z2622 113),(R Z7587 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3686,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5577,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u38 Z1948 38) u40 40),(R (R Z6964 u40 40) u104 104),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z2859,Z7766,Z2859,Z2859⟩⟩,⟨⟨Z287,Z3885,Z287,Z287⟩,⟨Z1112,Z6000,Z1112,Z1112⟩,⟨Z2303,Z7117,Z2303,Z2303⟩,(R u127 Z3049 127)⟩,⟨⟨Z491,(R (R Z4815 u32 32) u96 96),Z491,Z491⟩,⟨Z1317,(R (R Z6323 u40 40) u104 104),Z1317,Z1317⟩,⟨(R u108 Z2493 108),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3217⟩,⟨⟨(R u79 Z657 79),(R Z5177 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1522 u32 32),Z6713,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z7637 u94 94),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3738,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u87 (R u84 Z948 84) 87),(R (R (R Z5656 u32 32) u96 96) u106 106),(R u87 (R u84 Z948 84) 87),(R u87 (R u84 Z948 84) 87)⟩,⟨Z2099,Z6993,Z2099,Z2099⟩,⟨(R u49 Z2920 49),(R (R Z7819 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4272 u32 32) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1198 24),(R (R Z6075 u40 40) u104 104),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2345,Z7146,Z2345,Z2345⟩,(R Z3096 u44 44)⟩,⟨⟨(R u15 Z531 15),(R (R Z4858 u32 32) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1369,Z6488,Z1369,Z1369⟩,⟨(R u113 Z2530 113),(R Z7344 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3251 127)⟩,⟨⟨Z695,(R (R Z5341 u32 32) u96 96),Z695,Z695⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z6753 u82 82) u94 94),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2707 49),(R (R Z7669 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z732 15),(R Z5402 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z6866 u40 40) u104 104),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u38 Z2773 38),(R (R (R Z7714 u40 40) u94 94) u104 104),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3813,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u87 Z1051 87),(R (R Z5743 u32 32) u96 96),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2146,Z7026,Z2146,Z2146⟩,Z2979⟩,⟨⟨(R u1 Z414 1),(R (R Z4544 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1283,Z6168,Z1283,Z1283⟩,⟨Z2367,(R Z7219 u82 82),Z2367,Z2367⟩,(R u63 Z3127 63)⟩,⟨⟨Z593,(R (R Z5011 u32 32) u96 96),Z593,Z593⟩,⟨(R u84 Z1434 84),Z6572,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u113 Z2569 113),(R (R Z7471 u40 40) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3298 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z759 15),(R (R Z5538 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1929 38),(R Z6902 u82 82),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2808 63),Z7746,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨Z1086,Z5865,Z1086,Z1086⟩,⟨(R u108 Z2224 108),(R (R Z7075 u40 40) u104 104),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3009⟩,⟨⟨Z469,Z4766,Z469,Z469⟩,⟨Z1300,Z6244,Z1300,Z1300⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7245 u82 82) u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3194⟩,⟨⟨(R u15 Z619 15),Z5114,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z6640 u40 40) u104 104),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2634 113),Z7601,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3703,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5583,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1998 u40 40),Z6974,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u24 Z2877 24),(R (R Z7778 u40 40) u104 104),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4006 u32 32) u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1126 u88 88) u94 94),Z6016,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2319,(R Z7124 u94 94),Z2319,Z2319⟩,(R u127 Z3057 127)⟩,⟨⟨Z502,Z4822,Z502,Z502⟩,⟨(R (R Z1335 u82 82) u94 94),Z6416,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u49 Z2514 49),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R Z3226 u94 94)⟩,⟨⟨Z669,Z5187,Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6721,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u84 Z2682 84),(R Z7642 u94 94),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3467⟩⟩,⟨⟨⟨Z146,Z3758,Z146,Z146⟩,⟨(R u84 Z952 84),(R (R Z5661 u32 32) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2108,Z6998,Z2108,Z2108⟩,⟨(R u49 Z2932 49),(R (R Z7827 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4426 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R u24 (R (R Z1207 u20 20) u23 23) 24) u32 32),Z6092,(R (R u24 (R (R Z1207 u20 20) u23 23) 24) u32 32),(R (R u24 (R (R Z1207 u20 20) u23 23) 24) u32 32)⟩,⟨(R u38 Z2350 38),(R (R Z7156 u40 40) u104 104),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3101⟩,⟨⟨(R u79 Z550 79),Z4918,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1376,(R Z6504 u94 94),Z1376,Z1376⟩,⟨(R u113 Z2536 113),Z7361,(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 Z3257 127)⟩,⟨⟨Z704,Z5347,Z704,Z704⟩,⟨(R Z1786 u36 36),Z6785,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2731 113),Z7677,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z742 79),Z5412,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1873 38),Z6873,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2788,(R Z7719 u94 94),Z2788,Z2788⟩⟩,⟨⟨(R u1 Z212 1),Z3830,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1058,(R (R Z5747 u32 32) u96 96),Z1058,Z1058⟩,⟨Z2156,(R Z7041 u82 82),Z2156,Z2156⟩,Z2986⟩,⟨⟨(R u65 Z434 65),(R (R Z4552 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1288,(R (R Z6192 u82 82) u94 94),Z1288,Z1288⟩,⟨Z2384,(R Z7226 u82 82),Z2384,Z2384⟩,(R u127 Z3152 127)⟩,⟨⟨(R u108 Z601 108),(R Z5039 u106 106),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1447,Z6588,Z1447,Z1447⟩,⟨(R u113 Z2575 113),(R (R Z7571 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u15 Z765 15),Z5563,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1933 38),(R Z6915 u82 82),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2837 127),(R (R Z7752 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u38 Z263 38),Z3876,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u24 Z1090 24),Z5956,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z7100 u40 40) u104 104),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,(R Z3015 u106 106)⟩,⟨⟨Z475,(R (R Z4788 u32 32) u96 96),Z475,Z475⟩,⟨Z1304,Z6260,Z1304,Z1304⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3200⟩,⟨⟨(R u15 Z632 15),(R (R (R Z5141 u32 32) u96 96) u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1507,(R (R Z6648 u40 40) u104 104),Z1507,Z1507⟩,⟨Z2647,(R (R Z7614 u40 40) u104 104),Z2647,Z2647⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3713,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z886 u20 20),(R (R (R Z5601 u32 32) u96 96) u106 106),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z2024 u104 104),Z6979,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2906 u104 104),Z7791,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z300,(R (R Z4080 u32 32) u96 96),Z300,Z300⟩,⟨(R u87 Z1168 87),(R Z6036 u82 82),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2329,(R (R Z7130 u40 40) u104 104),Z2329,Z2329⟩,Z3068⟩,⟨⟨(R Z509 u106 106),(R (R Z4838 u32 32) u96 96),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R (R Z1339 u82 82) u94 94),Z6448,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u49 Z2518 49),(R Z7279 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3233 63)⟩,⟨⟨Z682,Z5328,Z682,Z682⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6731 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u84 Z2688 84),Z7648,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3493⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3762,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1005 84),(R (R Z5728 u32 32) u96 96),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2125,Z7003,Z2125,Z2125⟩,⟨(R u113 Z2947 113),(R (R Z7831 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4522 u32 32) u96 96),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1260,Z6108,Z1260,Z1260⟩,⟨Z2354,Z7162,Z2354,Z2354⟩,(R u108 Z3109 108)⟩,⟨⟨(R u79 Z557 79),(R Z4945 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1390 u95 95),(R Z6520 u94 94),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2541,(R (R Z7380 u40 40) u104 104),Z2541,Z2541⟩,Z3264⟩,⟨⟨Z712,(R (R Z5352 u32 32) u96 96),Z712,Z712⟩,⟨Z1791,(R Z6818 u94 94),Z1791,Z1791⟩,⟨(R u113 Z2739 113),(R (R (R Z7690 u40 40) u94 94) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3561,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z721 u94 94),(R (R Z5369 u32 32) u96 96),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u100 Z1800 100),Z6842,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2753,(R (R (R Z7698 u40 40) u94 94) u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u84 Z175 84),Z3769,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R (R Z5733 u32 32) u96 96) u106 106),(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,⟨(R Z2134 u106 106),Z7014,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u113 Z2958 113)⟩,⟨⟨(R Z400 u88 88),(R (R Z4530 u32 32) u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1268,Z6136,Z1268,Z1268⟩,⟨Z2360,Z7172,Z2360,Z2360⟩,(R u108 Z3114 108)⟩,⟨⟨Z576,(R (R Z4991 u32 32) u96 96),Z576,Z576⟩,⟨Z1398,(R (R Z6541 u40 40) u104 104),Z1398,Z1398⟩,⟨(R u49 Z2546 49),(R (R Z7427 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3270 63)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z748 79),(R (R Z5510 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1911,(R Z6884 u82 82),Z1911,Z1911⟩,⟨(R Z2800 u102 102),(R Z7732 u94 94),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1077 24),(R (R Z5752 u32 32) u96 96),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2211 u44 44),(R Z7049 u82 82),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z2991⟩,⟨⟨(R u65 Z447 65),(R Z4744 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1293,(R (R (R Z6207 u40 40) u82 82) u104 104),Z1293,Z1293⟩,⟨(R Z2398 u102 102),(R Z7234 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u108 Z606 108),Z5083,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1470,Z6608,Z1470,Z1470⟩,⟨(R u49 Z2598 49),(R Z7584 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3682,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z789 79),(R Z5571 u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z1944 38),Z6944,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2849 127),Z7758,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z281,Z3882,Z281,Z281⟩,⟨Z1095,(R Z5988 u94 94),Z1095,Z1095⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R Z7111 u40 40) u104 104),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,(R u63 Z3025 63)⟩,⟨⟨Z484,Z4797,Z484,Z484⟩,⟨Z1311,Z6288,Z1311,Z1311⟩,⟨(R Z2478 u40 40),(R Z7256 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3211⟩,⟨⟨(R u79 Z647 79),(R Z5173 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1518,Z6672,Z1518,Z1518⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z7634 u94 94),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z938 u20 20) u23 23),(R (R Z5607 u32 32) u96 96),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z2084,(R (R (R Z6985 u40 40) u94 94) u104 104),Z2084,Z2084⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7801 u40 40) u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4269 u32 32) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z6064,(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2342,Z7136,Z2342,Z2342⟩,(R Z3092 u44 44)⟩,⟨⟨(R u15 Z517 15),(R (R Z4855 u32 32) u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1364,(R (R Z6468 u40 40) u104 104),Z1364,Z1364⟩,⟨(R u113 Z2527 113),(R Z7290 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3248 127)⟩,⟨⟨Z691,Z5336,Z691,Z691⟩,⟨Z1712,Z6742,Z1712,Z1712⟩,⟨(R u100 (R u84 Z2693 84) 100),Z7663,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z727 15),Z5393,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6861,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u38 Z2767 38),(R Z7710 u94 94),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3794,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1023,(R (R (R Z5737 u32 32) u96 96) u106 106),Z1023,Z1023⟩,⟨Z2143,(R (R Z7020 u40 40) u104 104),Z2143,Z2143⟩,Z2968⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4538 u32 32) u96 96),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1277,Z6148,Z1277,Z1277⟩,⟨Z2364,(R Z7200 u82 82),Z2364,Z2364⟩,Z3124⟩,⟨⟨(R Z589 u44 44),(R (R Z5008 u32 32) u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1424,Z6556,Z1424,Z1424⟩,⟨(R u49 Z2550 49),Z7450,(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨Z35,Z3645,Z35,Z35⟩,⟨(R u79 Z755 79),(R (R (R Z5535 u32 32) u96 96) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1920 u102 102),Z6895,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2804 u102 102),(R (R Z7741 u40 40) u104 104),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3863,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1081,(R Z5843 u106 106),Z1081,Z1081⟩,⟨(R u108 Z2218 108),(R (R Z7061 u40 40) u104 104),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3002⟩,⟨⟨Z455,(R (R Z4757 u32 32) u96 96),Z455,Z455⟩,⟨Z1297,(R Z6228 u82 82),Z1297,Z1297⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7240 u82 82) u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3177⟩,⟨⟨(R u108 Z611 108),(R Z5108 u106 106),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z6631 u40 40) u104 104),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2624 113),(R (R Z7590 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3688,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5578,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z6971 u94 94),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨Z2860,Z7767,Z2860,Z2860⟩⟩,⟨⟨Z290,Z3886,Z290,Z290⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R Z6003 u40 40) u104 104),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2314,(R Z7118 u94 94),Z2314,Z2314⟩,(R u127 Z3050 127)⟩,⟨⟨Z496,Z4818,Z496,Z496⟩,⟨Z1318,Z6404,Z1318,Z1318⟩,⟨(R Z2504 u104 104),(R Z7268 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3220⟩,⟨⟨(R u79 Z658 79),Z5180,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1525,(R Z6714 u82 82),Z1525,Z1525⟩,⟨(R u100 Z2679 100),(R Z7639 u94 94),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3739,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 (R u84 Z949 84) 87),(R (R Z5657 u32 32) u96 96),(R u87 (R u84 Z949 84) 87),(R u87 (R u84 Z949 84) 87)⟩,⟨Z2104,(R (R Z6994 u40 40) u104 104),Z2104,Z2104⟩,⟨(R u49 Z2921 49),(R (R Z7820 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R (R Z4378 u32 32) u96 96),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R (R u24 (R (R Z1203 u20 20) u23 23) 24) u32 32),(R (R Z6076 u40 40) u104 104),(R (R u24 (R (R Z1203 u20 20) u23 23) 24) u32 32),(R (R u24 (R (R Z1203 u20 20) u23 23) 24) u32 32)⟩,⟨Z2347,(R (R Z7152 u40 40) u104 104),Z2347,Z2347⟩,(R Z3097 u44 44)⟩,⟨⟨(R u79 Z539 79),Z4905,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1370,Z6492,Z1370,Z1370⟩,⟨(R u113 Z2531 113),(R Z7352 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3253 127)⟩,⟨⟨Z696,Z5344,Z696,Z696⟩,⟨Z1765,(R Z6754 u82 82),Z1765,Z1765⟩,⟨(R u49 Z2717 49),(R (R Z7670 u40 40) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z733 15),Z5404,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z6867 u40 40) u104 104),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2775,(R (R (R Z7715 u40 40) u94 94) u104 104),Z2775,Z2775⟩⟩,⟨⟨Z194,Z3823,Z194,Z194⟩,⟨(R u87 Z1052 87),(R (R Z5744 u32 32) u96 96),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2153,Z7032,Z2153,Z2153⟩,Z2980⟩,⟨⟨(R u1 Z415 1),(R (R Z4546 u32 32) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1285,(R Z6172 u82 82),Z1285,Z1285⟩,⟨(R u38 Z2368 38),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u63 Z3128 63)⟩,⟨⟨Z594,(R Z5029 u106 106),Z594,Z594⟩,⟨(R u84 Z1435 84),(R (R Z6575 u40 40) u104 104),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u113 Z2570 113),(R (R Z7472 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R Z3316 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z760 15),(R (R Z5539 u32 32) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1930 38),(R Z6905 u82 82),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z2811 63),(R (R Z7748 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u38 Z251 38),Z3873,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u24 Z1087 24),(R Z5886 u82 82),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2235,Z7095,Z2235,Z2235⟩,(R Z3012 u106 106)⟩,⟨⟨Z471,Z4767,Z471,Z471⟩,⟨Z1301,Z6248,Z1301,Z1301⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7246 u82 82) u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3195⟩,⟨⟨(R u15 Z620 15),(R (R Z5116 u32 32) u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1499 u95 95),(R (R Z6643 u40 40) u104 104),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2635 113),(R (R Z7605 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3704,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5585,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2001 u40 40),(R (R Z6975 u40 40) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2880 u40 40),(R (R Z7779 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4007 u32 32) u96 96),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R Z1127 u82 82) u94 94),Z6024,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2326,(R Z7125 u94 94),Z2326,Z2326⟩,(R u127 Z3061 127)⟩,⟨⟨Z506,Z4823,Z506,Z506⟩,⟨(R (R Z1336 u82 82) u94 94),Z6420,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u49 Z2515 49),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R Z3227 u94 94)⟩,⟨⟨Z671,Z5189,Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6724 u40 40) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 (R u84 Z2683 84) 100),Z7644,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,Z3488⟩⟩,⟨⟨⟨Z152,Z3759,Z152,Z152⟩,⟨(R u87 Z960 87),(R (R Z5662 u32 32) u96 96),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z2109,Z6999,Z2109,Z2109⟩,⟨(R u113 Z2940 113),(R (R Z7828 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R (R Z4428 u32 32) u96 96),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1235,Z6096,Z1235,Z1235⟩,⟨Z2351,(R (R Z7157 u40 40) u104 104),Z2351,Z2351⟩,(R u108 Z3105 108)⟩,⟨⟨(R u79 Z551 79),Z4938,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1381,(R (R (R Z6507 u40 40) u94 94) u104 104),Z1381,Z1381⟩,⟨(R u113 Z2537 113),(R (R Z7363 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3258 127)⟩,⟨⟨Z706,Z5348,Z706,Z706⟩,⟨(R Z1787 u36 36),Z6789,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2732 113),Z7683,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z743 79),Z5413,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1885,Z6878,Z1885,Z1885⟩,⟨Z2790,(R Z7722 u94 94),Z2790,Z2790⟩⟩,⟨⟨(R u1 Z213 1),Z3831,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1063 87),(R (R Z5748 u32 32) u96 96),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R Z2157 u44 44),(R (R Z7042 u82 82) u94 94),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z2987⟩,⟨⟨(R u65 Z437 65),Z4733,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1289,(R Z6196 u82 82),Z1289,Z1289⟩,⟨Z2390,(R (R Z7227 u82 82) u94 94),Z2390,Z2390⟩,(R u127 Z3153 127)⟩,⟨⟨Z602,Z5074,Z602,Z602⟩,⟨Z1452,Z6596,Z1452,Z1452⟩,⟨(R Z2593 u82 82),Z7577,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u15 Z767 15),Z5565,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1934 38),(R (R Z6925 u40 40) u104 104),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2840 127),(R (R Z7753 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u38 Z267 38),Z3878,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u24 Z1091 24),Z5960,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z7104,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,(R Z3016 u106 106)⟩,⟨⟨Z478,(R Z4792 u106 106),Z478,Z478⟩,⟨Z1305,Z6264,Z1305,Z1305⟩,⟨Z2454,(R Z7251 u82 82),Z2454,Z2454⟩,Z3201⟩,⟨⟨(R u15 Z633 15),(R (R Z5144 u32 32) u96 96),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1508,(R (R Z6651 u40 40) u104 104),Z1508,Z1508⟩,⟨Z2652,(R (R Z7615 u40 40) u104 104),Z2652,Z2652⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z887 u20 20),(R (R Z5602 u32 32) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2027 u104 104),Z6980,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2907 u88 88),Z7793,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4145 u32 32) u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u87 Z1171 87),Z6040,(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2330,Z7131,Z2330,Z2330⟩,Z3071⟩,⟨⟨(R Z510 u106 106),(R (R Z4851 u32 32) u96 96),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z6452 u94 94),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u49 Z2522 49),(R Z7282 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,(R u63 Z3234 63)⟩,⟨⟨Z685,(R (R Z5329 u32 32) u96 96),Z685,Z685⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6735,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 (R u84 Z2689 84) 100),Z7650,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,Z3495⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3763,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1006 84),(R (R Z5729 u32 32) u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2128,Z7008,Z2128,Z2128⟩,⟨(R u113 Z2952 113),(R (R Z7832 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u24 Z370 24),(R (R Z4524 u32 32) u96 96),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1262,Z6120,Z1262,Z1262⟩,⟨Z2355,Z7167,Z2355,Z2355⟩,Z3110⟩,⟨⟨Z562,Z4949,Z562,Z562⟩,⟨(R Z1392 u95 95),(R Z6528 u94 94),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u49 Z2542 49),(R (R Z7381 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3265 63)⟩,⟨⟨Z715,(R (R Z5365 u32 32) u96 96),Z715,Z715⟩,⟨(R u100 Z1796 100),(R (R Z6822 u40 40) u104 104),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2743 113),(R Z7691 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3555⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31849 ok31849)
