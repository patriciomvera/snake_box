import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s29824 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819744752848519196) (lf 57349) (lf 57349)) (node (lf 15100813457) (lf 1008916278163537948) (lf 15100813457) (lf 15100813457)) (node (lf 6241689613) (lf 14966423564) (lf 6241689613) (lf 6241689613)) (node (lf 16443547829) (lf 846767995316830246) (lf 16443547829) (lf 16443547829))) (node (node (lf 900803497552822404) (lf 100066497396790) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1966254) (lf 1135026961187029032) (lf 1966254) (lf 1966254)) (node (lf 189122443157528) (lf 1099000916973879352) (lf 189122443157528) (lf 189122443157528)) (node (lf 974959) (lf 101160975990840) (lf 974959) (lf 974959))) (node (node (lf 3422724115) (lf 927820693310341136) (lf 3422724115) (lf 3422724115)) (node (lf 35737953542169) (lf 981883680853590068) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892581) (lf 6789032397843495747592) (lf 1892581) (lf 1892581)) (lf 3195173)) (node (node (lf 14698373275) (lf 900819991233216536) (lf 14698373275) (lf 14698373275)) (node (lf 11806208975238779568160) (lf 1080987069293920352) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1126030764498567338) (lf 93467883945996) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3375457))) (node (node (node (lf 1335443) (lf 13423108136) (lf 1335443) (lf 1335443)) (node (lf 100617059360903) (lf 4295327784) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192783) (lf 14965997588) (lf 62128917192783) (lf 62128917192783)) (node (lf 17248985273) (lf 6936804527508742930474) (lf 17248985273) (lf 17248985273))) (node (node (lf 7453250302387237781643) (lf 13423108160) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213598867) (lf 1135006070465789996) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029609626) (lf 1098986074036666436) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445859000902036996286) (lf 111063291478076) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10182836931263069331460) (lf 981894679593959440) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 103916399648923) (lf 8265123228703135580212) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876069) (lf 6936741458422261956616) (lf 1876069) (lf 1876069)) (lf 3309875)) (node (node (lf 121506840682637) (lf 7896134288639582126104) (lf 121506840682637) (lf 121506840682637)) (node (lf 15369543813) (lf 8855446081551400173658) (lf 15369543813) (lf 15369543813)) (node (lf 8855513644349823500462) (lf 765703198936973332) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3482023))) (node (node (node (lf 2617319431) (lf 13423108140) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 1080962874132037672) (lf 1400875) (lf 1400875)) (node (lf 133605361377491) (lf 1044926379995160614) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980598971) (lf 8560280135584721895466) (lf 16980598971) (lf 16980598971))) (node (node (lf 1171471) (lf 123158725681248) (lf 1171471) (lf 1171471)) (node (lf 7852236853) (lf 131948912050220) (lf 7852236853) (lf 7852236853)) (node (lf 16980353243) (lf 13556768842) (lf 16980353243) (lf 16980353243)) (node (lf 3195139) (lf 13153992772) (lf 3195139) (lf 3195139))) (node (node (lf 48930482233365) (lf 8264843990133075312664) (lf 48930482233365) (lf 48930482233365)) (node (lf 33539064504365) (lf 1008916280176803898) (lf 33539064504365) (lf 33539064504365)) (node (lf 16040927463) (lf 9002839845076273135624) (lf 16040927463) (lf 16040927463)) (lf 3178821)) (node (node (lf 86441664369572614215221262) (lf 1134992876326158364) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486430125394151096454) (lf 882810539452432392) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7718199347) (lf 103359462211604) (lf 7718199347) (lf 7718199347)) (lf 89619861667856))) (node (node (node (lf 22541666230281) (lf 963865988708352046) (lf 22541666230281) (lf 22541666230281)) (node (lf 1351112876580225036) (lf 131948912050216) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 47834326425623) (lf 122607492595762) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067049149) (lf 1098976173398556722) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1187857) (lf 1135024766928781398) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 1080983764853276716) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827023) (lf 14966997074) (lf 1827023) (lf 1827023)) (node (lf 3178773) (lf 127550328864848) (lf 3178773) (lf 3178773))) (node (node (lf 101165808427158) (lf 927825091356885016) (lf 101165808427158) (lf 101165808427158)) (node (lf 103916399665309) (lf 1080981565829988416) (lf 103916399665309) (lf 103916399665309)) (node (lf 1621357445551783976) (lf 990866690986934280) (lf 1621357445551783976) (lf 1621357445551783976)) (lf 3162451)) (node (node (lf 1318945) (lf 8855247889082935050268) (lf 1318945) (lf 1318945)) (node (lf 120410416439435) (lf 1099000913752653832) (lf 120410416439435) (lf 120410416439435)) (node (lf 1675407238955302964) (lf 6789167522324991524902) (lf 1675407238955302964) (lf 1675407238955302964)) (lf 810737553325326360)))) (node (node (node (node (lf 1106053) (lf 109964250284060) (lf 1106053) (lf 1106053)) (node (lf 3557138473) (lf 8265069172313467502620) (lf 3557138473) (lf 3557138473)) (node (lf 100949364644900102929432590) (lf 105015306240020) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2023655) (lf 107763280150566) (lf 2023655) (lf 2023655))) (node (node (lf 2885787659) (lf 981884785264377910) (lf 2885787659) (lf 2885787659)) (node (lf 1966224) (lf 95661806960684) (lf 1966224) (lf 1966224)) (node (lf 104576584825608357357895706) (lf 14966816828) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105591) (lf 1044936275599753272) (lf 2105591) (lf 2105591))) (node (node (lf 12013723795) (lf 1134986279256391696) (lf 12013723795) (lf 12013723795)) (node (lf 101717107974297) (lf 927851486481334324) (lf 101717107974297) (lf 101717107974297)) (node (lf 1876131) (lf 882780298318872584) (lf 1876131) (lf 1876131)) (lf 3162407)) (node (node (lf 33537050976269) (lf 8264979098121896673304) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705568800) (lf 8855401038958056620110) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584211023) (lf 846753701665669132) (lf 7584211023) (lf 7584211023)) (lf 3490145))) (node (node (node (lf 1409359877) (lf 117660831105064) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 119852807585832) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6510223377) (lf 1826836) (lf 6510223377) (lf 6510223377)) (node (lf 1153056760913526968) (lf 101166478721066) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1946296333) (lf 117658683621440) (lf 1946296333) (lf 1946296333)) (node (lf 8929061900174174208146) (lf 1008906378532012076) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 68725987057755) (lf 945864779774967878) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067521) (lf 12617121852) (lf 8658067521) (lf 8658067521))) (node (node (lf 5838921751) (lf 7896134284241535614992) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109995) (lf 109963377115190) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564549) (lf 6789203534629336137736) (lf 7852564549) (lf 7852564549)) (lf 3277113)) (node (node (lf 990879889489084556) (lf 8265105198911463276568) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027736550504854511682) (lf 122609640030271) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1657386792662138960) (lf 828755793682972692) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3277173))) (node (node (node (lf 9597689991) (lf 119857706909740) (lf 9597689991) (lf 9597689991)) (node (lf 102816082649227) (lf 1008906378532012072) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443482323) (lf 1099000915765919782) (lf 16443482323) (lf 16443482323)) (node (lf 16846250171) (lf 828760193340211250) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301723143) (lf 963883580894396494) (lf 5301723143) (lf 5301723143)) (node (lf 134702859460787) (lf 119860189937708) (lf 134702859460787) (lf 134702859460787)) (node (lf 15101304989) (lf 14965997648) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 134153572876356) (lf 3350935) (lf 3350935))) (node (node (lf 48930482233353) (lf 819738698689347608) (lf 48930482233353) (lf 48930482233353)) (node (lf 68723570860077) (lf 8855446063959214129210) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040911047) (lf 8560136001704948105224) (lf 16040911047) (lf 16040911047)) (lf 3342661)) (node (node (lf 1564833) (lf 837755296490553372) (lf 1564833) (lf 1564833)) (node (lf 110514274869385) (lf 909801897895477256) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443662515) (lf 1098981670956531732) (lf 16443662515) (lf 16443662515)) (lf 107212047908880))) (node (node (node (lf 9740061028098481635332) (lf 819754099167117364) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11142328850567594852366) (lf 119860189937704) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804116164807) (lf 1098983324385181746) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609606975708) (lf 120958225186866) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10035389081661512728588) (lf 1135030262339436640) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9076653869361651925158) (lf 1008916279371497518) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106390194929471084095471648) (lf 1564760) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326229) (lf 15570108496) (lf 3326229) (lf 3326229))) (node (node (lf 1269787) (lf 1080947480969183256) (lf 1269787) (lf 1269787)) (node (lf 103916332548252) (lf 1135039055815114816) (lf 103916332548252) (lf 103916332548252)) (node (lf 16175145189) (lf 120955406614536) (lf 16175145189) (lf 16175145189)) (lf 3424599)) (node (node (lf 6509830173) (lf 7600896313666168111132) (lf 6509830173) (lf 6509830173)) (node (lf 1053955576127045770) (lf 860285394758287372) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16980549875) (lf 8117333095634495160358) (lf 16980549875) (lf 16980549875)) (lf 89620398735384)))) (node (node (node (node (lf 1597573) (lf 1008895937198424092) (lf 1597573) (lf 1597573)) (node (lf 1315106069726691332) (lf 8265123215508996046876) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 1071978770998051014) (lf 107764957872148) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880247) (lf 1044926379995037734) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403029131) (lf 107214866481210) (lf 10403029131) (lf 10403029131)) (node (lf 11289920813158069854226) (lf 837768490630152236) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 138003542139083) (lf 122608700489796) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056439) (lf 134152767569976) (lf 2056439) (lf 2056439))) (node (node (lf 14161436819) (lf 927820693310373904) (lf 14161436819) (lf 14161436819)) (node (lf 101717040857240) (lf 1080973873812209716) (lf 101717040857240) (lf 101717040857240)) (node (lf 1892515) (lf 6789149491433807593480) (lf 1892515) (lf 1892515)) (lf 3162411)) (node (node (lf 85837127663781805736280084) (lf 1008889885857677336) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 8855446074954330406990) (lf 1614019) (lf 1614019)) (node (lf 16175194343) (lf 108861046964236) (lf 16175194343) (lf 16175194343)) (lf 3309923))) (node (node (node (lf 172037) (lf 131952334995496) (lf 172037) (lf 172037)) (node (lf 2751782921) (lf 1008901980485435432) (lf 2751782921) (lf 2751782921)) (node (lf 12470512453668972421186) (lf 1004400584578973734) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 140753864818872) (lf 8560136020396645777450) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 86321394720907) (lf 131952334995520) (lf 86321394720907) (lf 86321394720907)) (node (lf 4094074931) (lf 927843783054671916) (lf 4094074931) (lf 4094074931)) (node (lf 68725718605853) (lf 1044943972181205062) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105597) (lf 1098981670956761148) (lf 2105597) (lf 2105597))) (node (node (lf 14429659287) (lf 8043744265628499492880) (lf 14429659287) (lf 14429659287)) (node (lf 9224227824150620029082) (lf 8265069186607118663734) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638241477) (lf 7305739390291907379208) (lf 15638241477) (lf 15638241477)) (lf 3350935)) (node (node (lf 270363) (lf 9298167903037351002136) (lf 270363) (lf 270363)) (node (lf 118211393167559) (lf 105012487421960) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175194345) (lf 97861903990804) (lf 16175194345) (lf 16175194345)) (lf 3187075))) (node (node (node (lf 11208351879) (lf 138549404860460) (lf 11208351879) (lf 11208351879)) (node (lf 837765199679471754) (lf 1008908577555300392) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14765670596) (lf 11409285162) (lf 14765670596) (lf 14765670596)) (node (lf 68727329235005) (lf 9002839868166017318962) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 11745239183) (lf 1008919579315667022) (lf 11745239183) (lf 11745239183)) (node (lf 134153036562613) (lf 963883575726948396) (lf 134153036562613) (lf 134153036562613)) (node (lf 1826911) (lf 1826896) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 127556637229126) (lf 3293449) (lf 3293449))) (node (node (lf 84628054252200188107210772) (lf 1080947480969150488) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723839311925) (lf 119860189937728) (lf 68723839311925) (lf 68723839311925)) (node (lf 15503777959) (lf 891787498916200456) (lf 15503777959) (lf 15503777959)) (lf 3293511)) (node (node (lf 1564827) (lf 963856087935975452) (lf 1564827) (lf 1564827)) (node (lf 110514207752328) (lf 1004418174752014344) (lf 110514207752328) (lf 110514207752328)) (node (lf 16846315699) (lf 120952453726228) (lf 16846315699) (lf 16846315699)) (lf 1008895936393117712))) (node (node (node (lf 110511187370119) (lf 109964250480692) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040452267) (lf 1008919572671741992) (lf 16040452267) (lf 16040452267)) (node (lf 999917328870719638) (lf 1004411580903374904) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1139548161054572732) (lf 103366441533496) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 9731956877) (lf 900803498021683216) (lf 9731956877) (lf 9731956877)) (node (lf 1515577) (lf 7896026217641687826484) (lf 1515577) (lf 1515577)) (node (lf 1153045214564941984) (lf 14764728412) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391773) (lf 16375513176) (lf 3391773) (lf 3391773))) (node (node (lf 10537361555) (lf 810731500105793560) (lf 10537361555) (lf 10537361555)) (node (lf 138551150149788) (lf 1080977173689270350) (lf 138551150149788) (lf 138551150149788)) (node (lf 1080992019110461640) (lf 6272640659568023879692) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3277145)) (node (node (lf 4362346513) (lf 109961632284700) (lf 4362346513) (lf 4362346513)) (node (lf 6241787979) (lf 1004411577950584844) (lf 6241787979) (lf 6241787979)) (node (lf 2072821) (lf 7231925408891845099558) (lf 2072821) (lf 2072821)) (lf 963859940656201752)))) (node (node (node (node (lf 1597575) (lf 98966985670696) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 95660598984744) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092016033906830) (lf 12818448404) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896681) (lf 11140792358) (lf 16577896681) (lf 16577896681))) (node (node (lf 13624270987) (lf 981886984287633466) (lf 13624270987) (lf 13624270987)) (node (lf 102816485367955) (lf 963869282075574316) (lf 102816485367955) (lf 102816485367955)) (node (lf 138003407790235) (lf 1044942872669577284) (lf 138003407790235) (lf 138003407790235)) (node (lf 2023647) (lf 107764756545596) (lf 2023647) (lf 2023647))) (node (node (lf 10182728842672787832836) (lf 109960826978320) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 67623924949035) (lf 8855364995867386429492) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990851) (lf 8117315064743311228936) (lf 1990851) (lf 1990851)) (lf 3359023)) (node (node (lf 103914386186381) (lf 981894680130830360) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 8855419057754612645974) (lf 1613893) (lf 1613893)) (node (lf 16040943791) (lf 9395896332) (lf 16040943791) (lf 16040943791)) (lf 3342697))) (node (node (node (lf 13221568645) (lf 100066497314860) (lf 13221568645) (lf 13221568645)) (node (lf 3825541129) (lf 927840484519739432) (lf 3825541129) (lf 3825541129)) (node (lf 16309215443) (lf 1004411579695415334) (lf 16309215443) (lf 16309215443)) (node (lf 8255135803) (lf 111062083518506) (lf 8255135803) (lf 8255135803))) (node (node (lf 79174300680324) (lf 113263120769102) (lf 79174300680324) (lf 79174300680324)) (node (lf 4094107701) (lf 13422297132) (lf 4094107701) (lf 4094107701)) (node (lf 8389369885) (lf 1004418179181199434) (lf 8389369885) (lf 8389369885)) (node (lf 2105569) (lf 127555966140476) (lf 2105569) (lf 2105569))) (node (node (lf 14429642887) (lf 702645107438092312) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026805) (lf 1008908577555349562) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047274567) (lf 828737104132898824) (lf 7047274567) (lf 7047274567)) (lf 3473729)) (node (node (lf 221207) (lf 109961632088092) (lf 221207) (lf 221207)) (node (lf 118210990497927) (lf 860288693024784392) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852679251) (lf 101160438923284) (lf 7852679251) (lf 7852679251)) (lf 3506557))) (node (node (node (lf 13356032135) (lf 107214061174830) (lf 13356032135) (lf 13356032135)) (node (lf 8633913991695749628042) (lf 113254932676648) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16376365252) (lf 1004410480989077554) (lf 16376365252) (lf 16376365252)) (node (lf 14020102025499227422780) (lf 103366038880306) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 11745222791) (lf 1008923975214694486) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 1008923970718318636) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778319) (lf 122609640079442) (lf 778319) (lf 778319)) (node (lf 3408145) (lf 13556711498) (lf 3408145) (lf 3408145))) (node (node (lf 101715094462601) (lf 819738698689380376) (lf 101715094462601) (lf 101715094462601)) (node (lf 33538661785629) (lf 981897974504865856) (lf 33538661785629) (lf 33538661785629)) (node (lf 1621357445551800420) (lf 74772696924168) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3359055)) (node (node (lf 1826967) (lf 1134992876326191132) (lf 1826967) (lf 1826967)) (node (lf 1663051) (lf 1044909887320743944) (lf 1663051) (lf 1663051)) (node (lf 68727329415221) (lf 120952453791764) (lf 68727329415221) (lf 68727329415221)) (lf 89620398538776))) (node (node (node (lf 110511187435657) (lf 963877534721294388) (lf 110511187435657) (lf 110511187435657)) (node (lf 131403384971407) (lf 1080981565829988392) (lf 131403384971407) (lf 131403384971407)) (node (lf 53332287348761) (lf 1004418177973239864) (lf 53332287348761) (lf 53332287348761)) (node (lf 1056863) (lf 891813887195267128) (lf 1056863) (lf 1056863))) (node (node (lf 10805715085) (lf 7895909104260166680592) (lf 10805715085) (lf 10805715085)) (node (lf 35737953558569) (lf 9297996781644673400884) (lf 35737953558569) (lf 35737953558569)) (node (lf 942181) (lf 16376127604) (lf 942181) (lf 942181)) (lf 3408159)) (node (node (lf 12550627475) (lf 8264952076524132401176) (lf 12550627475) (lf 12550627475)) (node (lf 516143) (lf 1080981571735781462) (lf 516143) (lf 516143)) (node (lf 16040943787) (lf 6936741460621285212172) (lf 16040943787) (lf 16040943787)) (lf 3391835)) (node (node (lf 10805813393) (lf 1080949679992602652) (lf 10805813393) (lf 10805813393)) (node (lf 6241738765) (lf 105012756414476) (lf 6241738765) (lf 6241738765)) (node (lf 2007221) (lf 8117396146029278461990) (lf 2007221) (lf 2007221)) (lf 1008895936929988632))))) (node (node (node (node (node (lf 155653) (lf 837759151358033948) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 1080973872201596956) (lf 1368227) (lf 1368227)) (node (lf 1495245659191197708) (lf 1098983321835044876) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 2023543) (lf 8117414160427787976742) (lf 2023543) (lf 2023543))) (node (node (lf 900803498022609030) (lf 109964250497078) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16107552912) (lf 1080987063388209192) (lf 16107552912) (lf 16107552912)) (node (lf 51133398278219) (lf 1004411581171810364) (lf 51133398278219) (lf 51133398278219)) (node (lf 909407) (lf 1044936275599687736) (lf 909407) (lf 909407))) (node (node (lf 5570207763) (lf 963849490866176016) (lf 5570207763) (lf 5570207763)) (node (lf 31339638497305) (lf 1008905279020466228) (lf 31339638497305) (lf 31339638497305)) (node (lf 1925349) (lf 7231754255613330292744) (lf 1925349) (lf 1925349)) (lf 3260709)) (node (node (lf 8043618171440365453450) (lf 8264961083723387158552) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705601592) (lf 1135030264822464608) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1957999) (lf 828739302619283468) (lf 1957999) (lf 1957999)) (lf 3408225))) (node (node (node (lf 1597587) (lf 13423370280) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 13422133288) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750412305) (lf 127550328922132) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443580601) (lf 828755795293700138) (lf 16443580601) (lf 16443580601))) (node (node (lf 1155085) (lf 13423370304) (lf 1155085) (lf 1155085)) (node (lf 6863008549520194945170) (lf 100059853537324) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9224371956382669815962) (lf 1099000917779185732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105473) (lf 103359999246396) (lf 2105473) (lf 2105473))) (node (node (lf 1237015) (lf 1008916277358231568) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 8855419039062914973748) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852597349) (lf 765686708812726280) (lf 7852597349) (lf 7852597349)) (lf 3359031)) (node (node (lf 121508719763613) (lf 8265069170114444247064) (lf 121508719763613) (lf 121508719763613)) (node (lf 1026930679425286276) (lf 9298167939321234718810) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1974385) (lf 828753594659684372) (lf 1974385) (lf 1974385)) (lf 3506545))) (node (node (node (lf 4764803079) (lf 13423370284) (lf 4764803079) (lf 4764803079)) (node (lf 32438747504683) (lf 1135006070465789992) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605361344659) (lf 12819152934) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315739) (lf 120957688315946) (lf 16846315739) (lf 16846315739))) (node (node (lf 3154255887) (lf 131954818441328) (lf 3154255887) (lf 3154255887)) (node (lf 7852171285) (lf 138546787123244) (lf 7852171285) (lf 7852171285)) (node (lf 14832853149) (lf 14966931530) (lf 14832853149) (lf 14832853149)) (node (lf 3219847) (lf 13154058308) (lf 3219847) (lf 3219847))) (node (node (lf 31337759285257) (lf 9297861658262689251352) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064504349) (lf 1080973874214862906) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577798375) (lf 846751502105542664) (lf 16577798375) (lf 16577798375)) (lf 3195205)) (node (node (lf 1319067) (lf 783712100156801052) (lf 1319067) (lf 1319067)) (node (lf 8486466154191170060422) (lf 882780300131205128) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577896691) (lf 103359999082516) (lf 16577896691) (lf 16577896691)) (lf 89619861700624))) (node (node (node (lf 79790579942186610048679940) (lf 981880387217866798) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1433647) (lf 138546787123240) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 1004423675128807474) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304224719037) (lf 945853784188928050) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 44531361882121) (lf 1008926174237950042) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669479) (lf 1080987063388209196) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843297) (lf 1099000918718709842) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 720976) (lf 3195157) (lf 3195157))) (node (node (lf 101165338640520) (lf 963853888912719896) (lf 101165338640520) (lf 101165338640520)) (node (lf 139100906021045) (lf 1008926169741606976) (lf 139100906021045) (lf 139100906021045)) (node (lf 16175145191) (lf 1044909887320686600) (lf 16175145191) (lf 16175145191)) (lf 3195219)) (node (node (lf 2214830105) (lf 9297969746852769595420) (lf 2214830105) (lf 2214830105)) (node (lf 129207314768011) (lf 105012755857420) (lf 129207314768011) (lf 129207314768011)) (node (lf 16980549875) (lf 6936741474914936373286) (lf 16980549875) (lf 16980549875)) (lf 810731500307120152)))) (node (node (node (node (lf 1138821) (lf 927831143905607708) (lf 1138821) (lf 1138821)) (node (lf 3020234757) (lf 8855364982673246896156) (lf 3020234757) (lf 3020234757)) (node (lf 131405532717255) (lf 122607492284436) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023639) (lf 108862791794726) (lf 2023639) (lf 2023639))) (node (node (lf 5033271307) (lf 1008906383028650038) (lf 5033271307) (lf 5033271307)) (node (lf 1466419) (lf 109962840096812) (lf 1466419) (lf 1466419)) (node (lf 121510733439179) (lf 1098983325056270396) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105583) (lf 12348751928) (lf 2105583) (lf 2105583))) (node (node (lf 14161207443) (lf 810727101253910544) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 963880283500363828) (lf 12416639157) (lf 12416639157)) (node (lf 1925351) (lf 74772159561736) (lf 1925351) (lf 1925351)) (lf 3211559)) (node (node (lf 51129237020685) (lf 109961363849240) (lf 51129237020685) (lf 51129237020685)) (node (lf 565315) (lf 8265123242996786741326) (lf 565315) (lf 565315)) (node (lf 7584210991) (lf 8117414146134136815628) (lf 7584210991) (lf 7584210991)) (lf 3514795))) (node (node (node (lf 73733) (lf 119857706909736) (lf 73733) (lf 73733)) (node (lf 1035927981061849222) (lf 123151745122344) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7583965201) (lf 134153237331988) (lf 7583965201) (lf 7583965201)) (node (lf 140753999134904) (lf 846770193803214890) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 3020038157) (lf 119859854393408) (lf 3020038157) (lf 3020038157)) (node (lf 8929061901273685835922) (lf 1080963973643681836) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555816989) (lf 1004418178912763974) (lf 53332555816989) (lf 53332555816989)) (node (lf 8657969249) (lf 1098981670956695612) (lf 8657969249) (lf 8657969249))) (node (node (lf 10268893331) (lf 8043708236831480463376) (lf 10268893331) (lf 10268893331)) (node (lf 138001260109979) (lf 1008906378532094006) (lf 138001260109979) (lf 138001260109979)) (node (lf 958565) (lf 7231925392399170682888) (lf 958565) (lf 958565)) (lf 3359035)) (node (node (lf 990895282853224602) (lf 8265123213309972791320) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12027664488512300269574) (lf 14965997631) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1657395039200723024) (lf 1044928579017981972) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3309941))) (node (node (node (lf 10134560903) (lf 123156241842220) (lf 10134560903) (lf 10134560903)) (node (lf 129205167055019) (lf 1080963973643681832) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443400389) (lf 860290894329774122) (lf 16443400389) (lf 16443400389)) (node (lf 16846119099) (lf 828760193877082162) (lf 16846119099) (lf 16846119099))) (node (node (lf 5301985295) (lf 963883583041880142) (lf 5301985295) (lf 5301985295)) (node (lf 134702859493557) (lf 123158724870188) (lf 134702859493557) (lf 134702859493557)) (node (lf 139103322218653) (lf 122610311200848) (lf 139103322218653) (lf 139103322218653)) (node (lf 3178761) (lf 111063962566726) (lf 3178761) (lf 3178761))) (node (node (lf 48932092911641) (lf 83567179005976) (lf 48932092911641) (lf 48932092911641)) (node (lf 68723570860061) (lf 9298167921729048674362) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911015) (lf 103363220307976) (lf 16040911015) (lf 16040911015)) (lf 3162439)) (node (node (lf 1826977) (lf 85766202294300) (lf 1826977) (lf 1826977)) (node (lf 128106595147913) (lf 1004413776705437704) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577880275) (lf 13153894420) (lf 16577880275) (lf 16577880275)) (lf 109964250185744))) (node (node (node (lf 9740061028098951421956) (lf 837768497676632116) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11142328850567594819598) (lf 123158724870184) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 118211661586583) (lf 1099000916571226162) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606975676) (lf 846777890384609336) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10035389081661512728584) (lf 1135039058432458864) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653869361651925142) (lf 1080973873409556526) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106390194929471083827036192) (lf 778328) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3375385) (lf 16375513168) (lf 3375385) (lf 3375385))) (node (node (lf 3959660571) (lf 1134990677302935576) (lf 3959660571) (lf 3959660571)) (node (lf 138551150198964) (lf 963883583377424462) (lf 138551150198964) (lf 138551150198964)) (node (lf 132506789388489) (lf 127552476479496) (lf 132506789388489) (lf 132506789388489)) (lf 3490135)) (node (node (lf 2214797329) (lf 8264979100320919928860) (lf 2214797329) (lf 2214797329)) (node (lf 1053962173196812426) (lf 1004400582834143244) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104664576181) (lf 8560054953404329705510) (lf 139104664576181) (lf 139104664576181)) (lf 109962102767640)))) (node (node (node (node (lf 1138823) (lf 1134996726765027356) (lf 1138823) (lf 1138823)) (node (lf 1315106070263562244) (lf 9298140883638609985564) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 999912930287337614) (lf 122608700391444) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577781975) (lf 11140726822) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476770955) (lf 927843788759089210) (lf 11476770955) (lf 11476770955)) (node (lf 11289920815357093109778) (lf 98960341893164) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 121510733373595) (lf 945863686705791044) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056431) (lf 7453367414664683094076) (lf 2056431) (lf 2056431))) (node (node (lf 945853788618670227) (lf 1008885487811002384) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1531963) (lf 1135017069340753972) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 6936723444023752441864) (lf 1990891) (lf 1990891)) (lf 3375405)) (node (node (lf 85837127663781805736280076) (lf 1080947480969347096) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 9298167932724164952142) (lf 1630403) (lf 1630403)) (node (lf 16175194319) (lf 909804095912099852) (lf 16175194319) (lf 16175194319)) (lf 3178857))) (node (node (node (lf 4630683653) (lf 138549404860456) (lf 4630683653) (lf 4630683653)) (node (lf 7046766631) (lf 819754091852234792) (lf 7046766631) (lf 7046766631)) (node (lf 12470404365078690807826) (lf 1004403883113906214) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2056315) (lf 103365502009386) (lf 2056315) (lf 2056315))) (node (node (lf 86321394720901) (lf 131954482479168) (lf 86321394720901) (lf 86321394720901)) (node (lf 3557187605) (lf 1008908577555300396) (lf 3557187605) (lf 3557187605)) (node (lf 8389402717) (lf 13288333382) (lf 8389402717) (lf 8389402717)) (node (lf 17249050865) (lf 8560280145480326545468) (lf 17249050865) (lf 17249050865))) (node (node (lf 12282159251) (lf 8265105194513416765456) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 8265123229802647207990) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443547845) (lf 7453313342881852227592) (lf 16443547845) (lf 16443547845)) (lf 3375425)) (node (node (lf 270359) (lf 85764860084252) (lf 270359) (lf 270359)) (node (lf 127007486189767) (lf 122604673466376) (lf 127007486189767) (lf 127007486189767)) (node (lf 17248952553) (lf 97862440861716) (lf 17248952553) (lf 17248952553)) (lf 3219847))) (node (node (node (lf 13355835527) (lf 810743601377476654) (lf 13355835527) (lf 13355835527)) (node (lf 1053944579064422562) (lf 1080966172666970152) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16376365266) (lf 1004403883919212594) (lf 16376365266) (lf 16376365266)) (node (lf 14020102025499227619420) (lf 846774591849726002) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 13892722831) (lf 1080977171206242382) (lf 13892722831) (lf 13892722831)) (node (lf 1499191) (lf 1008919572671741996) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 134153237332048) (lf 794719) (lf 794719)) (node (lf 3326217) (lf 990902974870585418) (lf 3326217) (lf 3326217))) (node (node (lf 84628054252196339615170568) (lf 1134990677302902808) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738221912093) (lf 123158724870208) (lf 35738221912093) (lf 35738221912093)) (node (lf 9076870068535266164902) (lf 108860778528776) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342663)) (node (node (lf 1826971) (lf 981870486713892892) (lf 1826971) (lf 1826971)) (node (lf 1044945627757707400) (lf 74773166751752) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16309182643) (lf 127550328799252) (lf 16309182643) (lf 16309182643)) (lf 1080953530431176720))) (node (node (node (lf 84122371432581) (lf 927840490224205876) (lf 84122371432581) (lf 84122371432581)) (node (lf 11745419407) (lf 1080977167783411752) (lf 11745419407) (lf 11745419407)) (node (lf 1108007568553951382) (lf 105015709139000) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153060609204125884) (lf 9002857885863061717048) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 9731956873) (lf 702640709391581200) (lf 9731956873) (lf 9731956873)) (node (lf 35737953558581) (lf 8264961099116549947444) (lf 35737953558581) (lf 35737953558581)) (node (lf 1153045214564941984) (lf 14967079004) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3473693) (lf 127558113624156) (lf 3473693) (lf 3473693))) (node (node (lf 10537361547) (lf 900818891721572376) (lf 10537361547) (lf 10537361547)) (node (lf 532543) (lf 1135020369217814606) (lf 532543) (lf 532543)) (node (lf 1925227) (lf 6789149493632830849036) (lf 1925227) (lf 1925227)) (lf 3293529)) (node (node (lf 6509830161) (lf 927827290380304412) (lf 6509830161) (lf 6509830161)) (node (lf 5436432397) (lf 122604942393356) (lf 5436432397) (lf 5436432397)) (node (lf 16980549813) (lf 6936804525309719674918) (lf 16980549813) (lf 16980549813)) (lf 963877532842246168)))) (node (node (node (node (lf 1204363) (lf 100066497314856) (lf 1204363) (lf 1204363)) (node (lf 56628540153895) (lf 98959536521256) (lf 56628540153895) (lf 56628540153895)) (node (lf 6510223439) (lf 14965932052) (lf 6510223439) (lf 6510223439)) (node (lf 16577896633) (lf 8560280133385698639910) (lf 16577896633) (lf 16577896633))) (node (node (lf 11476885643) (lf 1008908582051905594) (lf 11476885643) (lf 11476885643)) (node (lf 133603213615283) (lf 981883680853491756) (lf 133603213615283) (lf 133603213615283)) (node (lf 9224371956933029675210) (lf 13154902084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023615) (lf 891816085681651772) (lf 2023615) (lf 2023615))) (node (node (lf 10182836931263069331474) (lf 1008885487811166224) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 94905178124558541550665754) (lf 8265105214304626065460) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990819) (lf 8560036922513145774088) (lf 1990819) (lf 1990819)) (lf 3408175)) (node (node (lf 121506572230797) (lf 1008916277895102488) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459221259480481796) (lf 9298140915524447191126) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911055) (lf 9395961868) (lf 16040911055) (lf 16040911055)) (lf 3285391))) (node (node (node (lf 13221601413) (lf 102265520603180) (lf 13221601413) (lf 13221601413)) (node (lf 7046897705) (lf 963869282075574312) (lf 7046897705) (lf 7046897705)) (node (lf 14430134419) (lf 1004413778718703654) (lf 14430134419) (lf 14430134419)) (node (lf 16980599027) (lf 11409162282) (lf 16980599027) (lf 16980599027))) (node (node (lf 85771571798154) (lf 113263121031246) (lf 85771571798154) (lf 85771571798154)) (node (lf 3825639445) (lf 113254932676652) (lf 3825639445) (lf 3825639445)) (node (lf 15101305051) (lf 122609103208522) (lf 15101305051) (lf 15101305051)) (node (lf 17248952545) (lf 134153036005436) (lf 17248952545) (lf 17248952545))) (node (node (lf 14429905047) (lf 702645107706527768) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026797) (lf 1080966172667019322) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047274535) (lf 8117396129536604045320) (lf 7047274535) (lf 7047274535)) (lf 3506497)) (node (node (lf 221199) (lf 963856087935942684) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 1004403881100640264) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852679219) (lf 12348489748) (lf 7852679219) (lf 7852679219)) (lf 3539325))) (node (node (node (lf 7305658333200028598407) (lf 109962841055278) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4094009387) (lf 117653516058664) (lf 4094009387) (lf 4094009387)) (node (lf 1761367) (lf 1004411580500721714) (lf 1761367) (lf 1761367)) (node (lf 14020088513050675216444) (lf 9002857882564526833714) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 13892706439) (lf 1008923977362178134) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957927) (lf 1080981565829988396) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843423) (lf 1004423677276291154) (lf 1843423) (lf 1843423)) (node (lf 3457297) (lf 120959835799626) (lf 3457297) (lf 3457297))) (node (node (lf 101715631349897) (lf 837753097467297816) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723570810925) (lf 1008919572671742016) (lf 68723570810925) (lf 68723570810925)) (node (lf 13282160193960349040680) (lf 1044909887320621064) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3408207)) (node (node (lf 1564815) (lf 6862999529118679597084) (lf 1564815) (lf 1564815)) (node (lf 6107553867) (lf 12818907144) (lf 6107553867) (lf 6107553867)) (node (lf 68727329300533) (lf 720916) (lf 68727329300533) (lf 68727329300533)) (lf 89620398571544))) (node (node (node (lf 684626317392527492) (lf 1008905283517022260) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8781505959233624260750) (lf 1135024762163740712) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 189122443157590) (lf 105015709204536) (lf 189122443157590) (lf 189122443157590)) (node (lf 1007735) (lf 108863999754296) (lf 1007735) (lf 1007735))) (node (node (lf 10805715081) (lf 79167790317584) (lf 10805715081) (lf 10805715081)) (node (lf 35737953558553) (lf 109963242897460) (lf 35737953558553) (lf 35737953558553)) (node (lf 942183) (lf 16375513183) (lf 942183) (lf 942183)) (lf 3473695)) (node (node (lf 14698111123) (lf 8855247886883911794712) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 1008926176720978010) (lf 1564859) (lf 1564859)) (node (lf 16846250187) (lf 765688908372852748) (lf 16846250187) (lf 16846250187)) (lf 3473755)) (node (node (lf 15100813469) (lf 1134992876326354972) (lf 15100813469) (lf 15100813469)) (node (lf 6241787973) (lf 76972190007308) (lf 6241787973) (lf 6241787973)) (node (lf 16980549861) (lf 8560118003799113007142) (lf 16980549861) (lf 16980549861)) (lf 1134996726496591896))))) (node (node (node (node (node (lf 155655) (lf 89620667170844) (lf 155655) (lf 155655)) (node (lf 1400995) (lf 1135017067730141212) (lf 1400995) (lf 1400995)) (node (lf 44535523139655) (lf 122606686879764) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986667575) (lf 8560136018197622521894) (lf 7986667575) (lf 7986667575))) (node (node (lf 900803498022609028) (lf 963870386754863158) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16107552912) (lf 1135030259721961512) (lf 16107552912) (lf 16107552912)) (node (lf 104575551798932480008470554) (lf 122608163684412) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 115457138689183988937637950) (lf 12348686392) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3422773267) (lf 1008885487810969616) (lf 3422773267) (lf 3422773267)) (node (lf 35737953443865) (lf 1080962874132135988) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990885) (lf 76974940848136) (lf 1990885) (lf 1990885)) (lf 3309861)) (node (node (lf 1286173) (lf 837753097870065688) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 1135039060915486832) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584211051) (lf 8560117989505461846028) (lf 7584211051) (lf 7584211051)) (lf 3440993))) (node (node (node (lf 7158066364012550996100) (lf 113260637044776) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 113254932512808) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62127843434513) (lf 1564692) (lf 62127843434513) (lf 62127843434513)) (node (lf 17248886969) (lf 828755795830571050) (lf 17248886969) (lf 17248886969))) (node (node (lf 15944059559947) (lf 113260637044800) (lf 15944059559947) (lf 15944059559947)) (node (lf 8929061901273753084066) (lf 109963377033260) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1810525) (lf 1004413780866187334) (lf 1810525) (lf 1810525)) (node (lf 8658067569) (lf 990895278289190972) (lf 8658067569) (lf 8658067569))) (node (node (lf 3691192343) (lf 1080973871396290576) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393259) (lf 8855446060660679245876) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047258181) (lf 8560054936911655288840) (lf 7047258181) (lf 7047258181)) (lf 3424567)) (node (node (lf 121508719730829) (lf 8855364980474223640600) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630279) (lf 9298240000213807661152) (lf 1630279) (lf 1630279)) (node (lf 13577380161132323209296) (lf 882796790993436692) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3539313))) (node (node (node (lf 4764852231) (lf 113260637044780) (lf 4764852231) (lf 4764852231)) (node (lf 58827026571307) (lf 100059853537320) (lf 58827026571307) (lf 58827026571307)) (node (lf 8929206034056095482002) (lf 11140849702) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315707) (lf 127554758180906) (lf 16846315707) (lf 16846315707))) (node (node (lf 5301739535) (lf 131954818703472) (lf 5301739535) (lf 5301739535)) (node (lf 103916265447603) (lf 113263120072748) (lf 103916265447603) (lf 103916265447603)) (node (lf 139103053766813) (lf 1099000918181838922) (lf 139103053766813) (lf 139103053766813)) (node (lf 3285391) (lf 120959433146436) (lf 3285391) (lf 3285391))) (node (node (lf 48929945329673) (lf 83565836828696) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723570860085) (lf 1135017069743407162) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638257863) (lf 846751502642413576) (lf 15638257863) (lf 15638257863)) (lf 3260741)) (node (node (lf 1319063) (lf 810733698323677212) (lf 1319063) (lf 1319063)) (node (lf 8486466157489704943750) (lf 1004410478170505224) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846332147) (lf 990895278289027092) (lf 16846332147) (lf 16846332147)) (lf 783715955024183312))) (node (node (node (lf 9739988966106397196292) (lf 1008901984982138926) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 25841409253391) (lf 113263120072744) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038939215052822) (lf 12819251250) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141304224522429) (lf 990889780731117618) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10035172900632860393480) (lf 1008926176385433690) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 100617327796375) (lf 1135030259721961516) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555800657) (lf 122610311200856) (lf 53332555800657) (lf 53332555800657)) (node (lf 3277077) (lf 14764703824) (lf 3277077) (lf 3277077))) (node (node (lf 828750302635278472) (lf 981868287690637336) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 139100906021021) (lf 1080987063388209216) (lf 139100906021021) (lf 139100906021021)) (node (lf 132506789404873) (lf 9127526408) (lf 132506789404873) (lf 132506789404873)) (lf 3277139)) (node (node (lf 2214830097) (lf 837755296893321244) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173398212802) (lf 76972189450252) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2007283) (lf 765703201487142950) (lf 2007283) (lf 2007283)) (lf 819744752580083736)))) (node (node (node (node (lf 1204357) (lf 963877533110681628) (lf 1204357) (lf 1204357)) (node (lf 6778363945) (lf 8043744272225569259548) (lf 6778363945) (lf 6778363945)) (node (lf 113813078204559) (lf 122607894986772) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023607) (lf 111061815083046) (lf 2023607) (lf 2023607))) (node (node (lf 5033517067) (lf 1135007172595253302) (lf 5033517067) (lf 5033517067)) (node (lf 32439284441139) (lf 1008901980485435436) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003542139091) (lf 1004411581708681284) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105567) (lf 120958627840056) (lf 2105567) (lf 2105567))) (node (node (lf 12013756563) (lf 79169132527632) (lf 12013756563) (lf 12013756563)) (node (lf 12416639129) (lf 981894682009878580) (lf 12416639129) (lf 12416639129)) (node (lf 1990887) (lf 9126969352) (lf 1990887) (lf 1990887)) (lf 3326247)) (node (node (lf 51131384569877) (lf 927825091357048856) (lf 51131384569877) (lf 51131384569877)) (node (lf 581699) (lf 8855419053356566134862) (lf 581699) (lf 581699)) (node (lf 7449731119) (lf 103363488743436) (lf 7449731119) (lf 7449731119)) (lf 3539297))) (node (node (node (lf 4630585349) (lf 123156241842216) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 131948911886376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192721) (lf 134155384815636) (lf 62128917192721) (lf 62128917192721)) (node (lf 135256306679992) (lf 846770194340085802) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 3020136461) (lf 123156241842240) (lf 3020136461) (lf 3020136461)) (node (lf 1482805) (lf 102258876825644) (lf 1482805) (lf 1482805)) (node (lf 8389369947) (lf 108858027212870) (lf 8389369947) (lf 8389369947)) (node (lf 8657969217) (lf 1044938474623008828) (lf 8657969217) (lf 8657969217))) (node (node (lf 10268893319) (lf 8265069165716397735952) (lf 10268893319) (lf 10268893319)) (node (lf 7010609527555859234970) (lf 963880283634581558) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 827461) (lf 801715505831755784) (lf 827461) (lf 827461)) (lf 3391803)) (node (node (lf 990895282651873420) (lf 9298140881439586730008) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12027736546106338197510) (lf 1564767) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13577380161132323209296) (lf 11408850964) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3342709))) (node (node (node (lf 11208302727) (lf 123158389325868) (lf 11208302727) (lf 11208302727)) (node (lf 129204361715851) (lf 102258876825640) (lf 129204361715851) (lf 129204361715851)) (node (lf 16443482309) (lf 122606955724842) (lf 16443482309) (lf 16443482309)) (node (lf 9298289549712696230074) (lf 8117396152626348228658) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731956875) (lf 981897979403911246) (lf 9731956875) (lf 9731956875)) (node (lf 134152768102578) (lf 131954818023468) (lf 134152768102578) (lf 134152768102578)) (node (lf 16980353181) (lf 1564752) (lf 16980353181) (lf 16980353181)) (node (lf 3211529) (lf 13288210502) (lf 3211529) (lf 3211529))) (node (node (lf 48932092846089) (lf 109961363652632) (lf 48932092846089) (lf 48932092846089)) (node (lf 35738221977645) (lf 113263120072768) (lf 35738221977645) (lf 35738221977645)) (node (lf 16577781959) (lf 882780299124572168) (lf 16577781959) (lf 16577781959)) (lf 3211591)) (node (node (lf 1269911) (lf 109961632120860) (lf 1269911) (lf 1269911)) (node (lf 128106595131529) (lf 945860934235734024) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577880243) (lf 13288128532) (lf 16577880243) (lf 16577880243)) (lf 927831143100301328))) (node (node (node (lf 84122371432583) (lf 98966985769012) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745452199) (lf 131954818023464) (lf 11745452199) (lf 11745452199)) (node (lf 135804116066455) (lf 882810542673657912) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345000124) (lf 846777890921480248) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10035389081661512712200) (lf 684626310882066448) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 9076653869361651826838) (lf 8265123225404600696878) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140752589668572) (lf 1826904) (lf 140752589668572) (lf 140752589668572)) (node (lf 3424537) (lf 1044956066809086040) (lf 3424537) (lf 3424537))) (node (node (lf 6107144219) (lf 900815593186639896) (lf 6107144219) (lf 6107144219)) (node (lf 1135011022429913244) (lf 981897981886939214) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15638241481) (lf 134149546344456) (lf 15638241481) (lf 15638241481)) (lf 3178841)) (node (node (lf 4362346521) (lf 8855274910680699322396) (lf 4362346521) (lf 4362346521)) (node (lf 8634058124478159274122) (lf 860288693293219852) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662517) (lf 93469628776486) (lf 16443662517) (lf 16443662517)) (lf 109964250251288)))) (node (node (node (node (lf 1204359) (lf 10939105320) (lf 1204359) (lf 1204359)) (node (lf 1315106070263595012) (lf 8855446047466539712540) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 1071978770998050958) (lf 122608834625556) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577781943) (lf 1098969576328790054) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624254603) (lf 963872585778118714) (lf 13624254603) (lf 13624254603)) (node (lf 102816619602099) (lf 109963242799148) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003407855819) (lf 1004418178778546244) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056415) (lf 882808886426894396) (lf 2056415) (lf 2056415))) (node (node (lf 29139004465171) (lf 1080943082922672144) (lf 29139004465171) (lf 29139004465171)) (node (lf 33539064487979) (lf 8043708256622689763380) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925315) (lf 747672310303211528) (lf 1925315) (lf 1925315)) (lf 3391789)) (node (node (lf 85837127663780156267462668) (lf 927851484602286104) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 9298239990318203011150) (lf 1663171) (lf 1663171)) (node (lf 16175194287) (lf 111060070252556) (lf 16175194287) (lf 16175194287)) (lf 3211625))) (node (node (node (lf 565253) (lf 95668450738220) (lf 565253) (lf 565253)) (node (lf 31338833174537) (lf 98960341893160) (lf 31338833174537) (lf 31338833174537)) (node (lf 12470512451469747699730) (lf 1004406082137194534) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389615707) (lf 107763548586026) (lf 8389615707) (lf 8389615707))) (node (node (lf 702640716170477700) (lf 138549404860480) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7852171315) (lf 1080966172666970156) (lf 7852171315) (lf 7852171315)) (node (lf 6510321693) (lf 14966898758) (lf 6510321693) (lf 6510321693)) (node (lf 17249050849) (lf 120958896275516) (lf 17249050849) (lf 17249050849))) (node (node (lf 14429642899) (lf 9298122862643030704144) (lf 14429642899) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 109963645550650) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 134155989721284) (lf 828737103596027912) (lf 134155989721284) (lf 134155989721284)) (lf 3408193)) (node (node (lf 270351) (lf 810733698323644444) (lf 270351) (lf 270351)) (node (lf 113812943986823) (lf 1004393985495842824) (lf 113812943986823) (lf 113812943986823)) (node (lf 140753663541480) (lf 1098976173398310932) (lf 140753663541480) (lf 140753663541480)) (lf 3391869))) (node (node (node (lf 11208417415) (lf 837765199141748782) (lf 11208417415) (lf 11208417415)) (node (lf 1053937981793255562) (lf 1135009369000722472) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16376283332) (lf 860290894866645042) (lf 16376283332) (lf 16376283332)) (node (lf 14020102025499227619388) (lf 846774592386596914) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 11745222795) (lf 1135020366734786638) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796967) (lf 1080977167783411756) (lf 31339772796967) (lf 31339772796967)) (node (lf 778331) (lf 134155384815696) (lf 778331) (lf 778331)) (node (lf 3293453) (lf 13556645962) (lf 3293453) (lf 3293453))) (node (node (lf 84628054252200188107210760) (lf 783709901133545496) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723839311917) (lf 131954818023488) (lf 68723839311917) (lf 68723839311917)) (node (lf 1908841) (lf 909801897425715208) (lf 1908841) (lf 1908841)) (lf 3391821)) (node (node (lf 1237135) (lf 1008892084880769052) (lf 1237135) (lf 1237135)) (node (lf 127556839325832) (lf 122604674023432) (lf 127556839325832) (lf 127556839325832)) (node (lf 9224480056519836713138) (lf 655380) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1134996725959720976))) (node (node (node (lf 110510650499205) (lf 963869287243235380) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040452263) (lf 1135020364117164072) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553853078) (lf 122607895183416) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1056891) (lf 882806687403638840) (lf 1056891) (lf 1056891))) (node (node (lf 88520417976457) (lf 702640709660016656) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339772813353) (lf 837768491032854580) (lf 31339772813353) (lf 31339772813353)) (node (lf 140752589668512) (lf 15570108511) (lf 140752589668512) (lf 140752589668512)) (lf 3490077)) (node (node (lf 12550643867) (lf 7600869289869380583448) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 981902379933450326) (lf 516155) (lf 516155)) (node (lf 7181262891) (lf 8560036924712169029644) (lf 7181262891) (lf 7181262891)) (lf 3342681)) (node (node (lf 6510092321) (lf 963856087936139292) (lf 6510092321) (lf 6510092321)) (node (lf 6241738821) (lf 945860934504169484) (lf 6241738821) (lf 6241738821)) (node (lf 2007269) (lf 828753596270444582) (lf 2007269) (lf 2007269)) (lf 981874339165716504)))) (node (node (node (node (lf 1335435) (lf 102265520603176) (lf 1335435) (lf 1335435)) (node (lf 10847144907794660253702) (lf 100059182366760) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7583965263) (lf 115455096930324) (lf 7583965263) (lf 7583965263)) (node (lf 16577798329) (lf 127554489745446) (lf 16577798329) (lf 16577798329))) (node (node (lf 13624369291) (lf 1080966176089964602) (lf 13624369291) (lf 13624369291)) (node (lf 102816619585683) (lf 1008905279020367916) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191345281055680184474) (lf 13154115652) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958111) (lf 108864268189756) (lf 1958111) (lf 1958111))) (node (node (lf 10182836929063844724740) (lf 927851484065415184) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124558541550600218) (lf 8855401024664405458996) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1597603) (lf 91268592222216) (lf 1597603) (lf 1597603)) (lf 3506479)) (node (node (lf 121508719730843) (lf 1080973871933161496) (lf 121508719730843) (lf 121508719730843)) (node (lf 15369576645) (lf 8855446079352376918102) (lf 15369576645) (lf 15369576645)) (node (lf 16040911023) (lf 120955675049996) (lf 16040911023) (lf 16040911023)) (lf 3408241))) (node (node (node (lf 107761535877253) (lf 10939269164) (lf 107761535877253) (lf 107761535877253)) (node (lf 7046766601) (lf 981883680853491752) (lf 7046766601) (lf 7046766601)) (node (lf 16309248211) (lf 1004418176765280294) (lf 16309248211) (lf 16309248211)) (node (lf 16980599019) (lf 1044928579018358826) (lf 16980599019) (lf 16980599019))) (node (node (lf 85771370446980) (lf 117661167542358) (lf 85771370446980) (lf 85771370446980)) (node (lf 7852204085) (lf 117653516058668) (lf 7852204085) (lf 7852204085)) (node (lf 139103322218715) (lf 1044946171204460618) (lf 139103322218715) (lf 139103322218715)) (node (lf 3162371) (lf 108864805060676) (lf 3162371) (lf 3162371))) (node (node (lf 7896026202252887867526) (lf 702645109048705048) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35738222026781) (lf 1135009369000771642) (lf 35738222026781) (lf 35738222026781)) (node (lf 7449927751) (lf 8560117987306438590472) (lf 7449927751) (lf 7449927751)) (lf 3522881)) (node (node (lf 778267) (lf 981870486713860124) (lf 778267) (lf 778267)) (node (lf 8486466157489772093634) (lf 860290892048072712) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7986896979) (lf 1098979471933243412) (lf 7986896979) (lf 7986896979)) (lf 3359103))) (node (node (node (lf 1122313) (lf 109964250431534) (lf 1122313) (lf 1122313)) (node (lf 3020251149) (lf 119852807749672) (lf 3020251149) (lf 3020251149)) (node (lf 48934106587207) (lf 105015306485810) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020102025498824769596) (lf 108863597101106) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 13892968591) (lf 1080981569252753494) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957911) (lf 1135024762163740716) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827035) (lf 1044950569250971730) (lf 1827035) (lf 1827035)) (node (lf 3490065) (lf 127556905664586) (lf 3490065) (lf 3490065))) (node (node (lf 828750302635278472) (lf 83567179038744) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723570810909) (lf 1080977167783411776) (lf 68723570810909) (lf 68723570810909)) (node (lf 1621353597059760168) (lf 9127460872) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3457359)) (node (node (lf 1826959) (lf 810733699129049116) (lf 1826959) (lf 1826959)) (node (lf 50033081278475) (lf 9127583752) (lf 50033081278475) (lf 50033081278475)) (node (lf 1675403390463279156) (lf 134148203937812) (lf 1675403390463279156) (lf 1675403390463279156)) (lf 107212584615960))) (node (node (node (lf 7379382255801213173892) (lf 1008905279020490804) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16174669969) (lf 1008926169741606952) (lf 16174669969) (lf 16174669969)) (node (lf 1549291054346977304) (lf 122607895248952) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 1007727) (lf 909828285704781880) (lf 1007727) (lf 1007727))) (node (node (lf 720655664502898824) (lf 79169132494864) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772715033) (lf 927840484519837748) (lf 31339772715033) (lf 31339772715033)) (node (lf 843843) (lf 16376389748) (lf 843843) (lf 843843)) (lf 3490079)) (node (node (lf 12550627467) (lf 9297969744653746339864) (lf 12550627467) (lf 12550627467)) (node (lf 1564855) (lf 1080983770759037018) (lf 1564855) (lf 1564855)) (node (lf 16846250155) (lf 8117333081340843999244) (lf 16846250155) (lf 16846250155)) (lf 3490139)) (node (node (lf 10805780625) (lf 927851484870721564) (lf 10805780625) (lf 10805780625)) (node (lf 5436383245) (lf 12818939916) (lf 5436383245) (lf 5436383245)) (node (lf 139104664461493) (lf 101166210285606) (lf 139104664461493) (lf 139104664461493)) (lf 89620666974236))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 107212853215260) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1466531) (lf 8043708243428550230044) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465358) (lf 122606955347988) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023667) (lf 103365233573926) (lf 2023667) (lf 2023667))) (node (node (lf 1812045835) (lf 963877534855512118) (lf 1812045835) (lf 1812045835)) (node (lf 16107552912) (lf 1135039055815114792) (lf 16107552912) (lf 16107552912)) (node (lf 104576584825608357357961242) (lf 990895278490615868) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105595) (lf 1098979471933440056) (lf 2105595) (lf 2105595))) (node (node (lf 5570453523) (lf 1080943082922639376) (lf 5570453523) (lf 5570453523)) (node (lf 11511056563710483300376) (lf 1135006070465888308) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1876163) (lf 828737101985120264) (lf 1876163) (lf 1876163)) (lf 3326245)) (node (node (lf 51131384569883) (lf 900822190256504856) (lf 51131384569883) (lf 51131384569883)) (node (lf 11806492703664705601568) (lf 8265105228598277226574) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584211047) (lf 101164465455116) (lf 7584211047) (lf 7584211047)) (lf 3473761))) (node (node (node (lf 872488965) (lf 117658683621416) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652258) (lf 117653515894824) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7584096337) (lf 778260) (lf 7584096337) (lf 7584096337)) (node (lf 140753999134952) (lf 8560118005998136262698) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 24740957921293) (lf 113262784528448) (lf 24740957921293) (lf 24740957921293)) (node (lf 8929043885775664726162) (lf 963870381587218476) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510321755) (lf 122608834707526) (lf 6510321755) (lf 6510321755)) (node (lf 8658067553) (lf 1044938474622943292) (lf 8658067553) (lf 8658067553))) (node (node (lf 5838675991) (lf 1135017066924834832) (lf 5838675991) (lf 5838675991)) (node (lf 102816351084699) (lf 9298167918430513791028) (lf 102816351084699) (lf 102816351084699)) (node (lf 860261) (lf 93467615510536) (lf 860261) (lf 860261)) (lf 3506487)) (node (node (lf 846764701413228684) (lf 8043744270026546003992) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 47834057990151) (lf 122604673818632) (lf 47834057990151) (lf 47834057990151)) (node (lf 1657395039200723048) (lf 91264834125844) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3178869))) (node (node (node (lf 4765048839) (lf 117658683621420) (lf 4765048839) (lf 4765048839)) (node (lf 10994736874783114616842) (lf 109963377033256) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 14832787653) (lf 14966636582) (lf 14832787653) (lf 14832787653)) (node (lf 16846250203) (lf 6936804531906789441586) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301723147) (lf 138551888207996) (lf 5301723147) (lf 5301723147)) (node (lf 134702591025331) (lf 117661166649388) (lf 134702591025331) (lf 134702591025331)) (node (lf 16980386013) (lf 122609640030288) (lf 16980386013) (lf 16980386013)) (node (lf 3326211) (lf 127556503011396) (lf 3326211) (lf 3326211))) (node (node (lf 48932092846101) (lf 810731499300388888) (lf 48932092846101) (lf 48932092846101)) (node (lf 33539064438813) (lf 8855419042361449857082) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638257831) (lf 8117414143935113560072) (lf 15638257831) (lf 15638257831)) (lf 3293509)) (node (node (lf 1319055) (lf 819740897712635932) (lf 1319055) (lf 1319055)) (node (lf 128106595147973) (lf 1004411577682149384) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443662547) (lf 12616957972) (lf 16443662547) (lf 16443662547)) (lf 837759150552727568))) (node (node (node (lf 9740061023700435124228) (lf 1135002774548742190) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 61026049810471) (lf 117661166649384) (lf 61026049810471) (lf 61026049810471)) (node (lf 103367511432038389123694614) (lf 14966734898) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664395965) (lf 1098976173398622258) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10035389073414974177288) (lf 1080987066810892384) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7010591510958326464662) (lf 1135039055815114796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106390194929471084095537184) (lf 127550328922200) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3293461) (lf 1098999263142838352) (lf 3293461) (lf 3293461))) (node (node (lf 101165808427144) (lf 1008889885857513496) (lf 101165808427144) (lf 101165808427144)) (node (lf 139100905971869) (lf 1135030259721961536) (lf 139100905971869) (lf 139100905971869)) (node (lf 15638257865) (lf 8560280116893024223240) (lf 15638257865) (lf 15638257865)) (lf 3342675)) (node (node (lf 4362346525) (lf 900822190524940316) (lf 4362346525) (lf 4362346525)) (node (lf 981897982089117834) (lf 1004393985764278284) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443662517) (lf 765703202024013862) (lf 16443662517) (lf 16443662517)) (lf 837759151089598488)))) (node (node (node (node (lf 1335429) (lf 981874339434151964) (lf 1335429) (lf 1335429)) (node (lf 6778429481) (lf 8265105201110486532124) (lf 6778429481) (lf 6778429481)) (node (lf 131405532717199) (lf 105015977410580) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880279) (lf 91265371340838) (lf 16577880279) (lf 16577880279))) (node (node (lf 9597722763) (lf 102265520652346) (lf 9597722763) (lf 9597722763)) (node (lf 30240126951443) (lf 819754091852234796) (lf 30240126951443) (lf 30240126951443)) (node (lf 121510733439131) (lf 1004413780731969604) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105535) (lf 127555697705016) (lf 2105535) (lf 2105535))) (node (node (lf 14161240211) (lf 109960826814480) (lf 14161240211) (lf 14161240211)) (node (lf 12416622745) (lf 1008916279774150708) (lf 12416622745) (lf 12416622745)) (node (lf 1892547) (lf 6272640657369000624136) (lf 1892547) (lf 1892547)) (lf 3424553)) (node (node (lf 85835946946058649289785356) (lf 981868287690801176) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 680003) (lf 9298140911126400680014) (lf 680003) (lf 680003)) (node (lf 16175194347) (lf 107761535320076) (lf 16175194347) (lf 16175194347)) (lf 3260771))) (node (node (node (lf 106501) (lf 123151745310760) (lf 106501) (lf 106501)) (node (lf 3825541159) (lf 138546786959400) (lf 3825541159) (lf 3825541159)) (node (lf 1728595) (lf 1004396186532397094) (lf 1728595) (lf 1728595)) (node (lf 140753999036600) (lf 8117414162626811232298) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 80999653353768227677749252) (lf 123158389325888) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3825639475) (lf 109963645501484) (lf 3825639475) (lf 3825639475)) (node (lf 6241869853) (lf 122608834773062) (lf 6241869853) (lf 6241869853)) (node (lf 8657838145) (lf 12617187388) (lf 8657838145) (lf 8657838145))) (node (node (lf 12282175639) (lf 8855364976076177129488) (lf 12282175639) (lf 12282175639)) (node (lf 9224227824150620029098) (lf 1008916279908368438) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443580645) (lf 6936804508817045258248) (lf 16443580645) (lf 16443580645)) (lf 3506491)) (node (node (lf 990895282853224588) (lf 8855446045267516456984) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12027736550504384708614) (lf 630578720997998600) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1657395039200673872) (lf 846774590507466772) (lf 1657395039200673872) (lf 1657395039200673872)) (lf 3449251))) (node (node (node (lf 13355786375) (lf 131952334995500) (lf 13355786375) (lf 13355786375)) (node (lf 129205167022219) (lf 109963645501480) (lf 129205167022219) (lf 129205167022219)) (node (lf 134155184259268) (lf 12819185706) (lf 134155184259268) (lf 134155184259268)) (node (lf 2072701) (lf 101167015591986) (lf 2072701) (lf 2072701))) (node (node (lf 9731956871) (lf 1008919577168183374) (lf 9731956871) (lf 9731956871)) (node (lf 134153036538034) (lf 138551887888428) (lf 134153036538034) (lf 134153036538034)) (node (lf 1135030266232520860) (lf 778320) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3260681) (lf 120959567364166) (lf 3260681) (lf 3260681))) (node (node (lf 84626873552489231146975240) (lf 1008889885857480728) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35738221977629) (lf 117661166649408) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577781927) (lf 107761266884616) (lf 16577781927) (lf 16577781927)) (lf 3260743)) (node (node (lf 1269903) (lf 927827290380140572) (lf 1269903) (lf 1269903)) (node (lf 127556839325892) (lf 945830694914506760) (lf 127556839325892) (lf 127556839325892)) (node (lf 16846315731) (lf 13556596756) (lf 16846315731) (lf 16846315731)) (lf 963877532305375248))) (node (node (node (lf 110510650499207) (lf 109963243708468) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745452175) (lf 138551887888424) (lf 11745452175) (lf 11745452175)) (node (lf 1108007568553951430) (lf 1004410481391730744) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153060609606779068) (lf 8560136028093227171896) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 79724190736521) (lf 684626311150501904) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653868811560468630) (lf 819754092523339828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709958095008) (lf 134155384815704) (lf 123709958095008) (lf 123709958095008)) (node (lf 3490073) (lf 14764703832) (lf 3490073) (lf 3490073))) (node (node (lf 6107389979) (lf 6715425574329711493144) (lf 6107389979) (lf 6107389979)) (node (lf 138551150198940) (lf 1008919579651211342) (lf 138551150198940) (lf 138551150198940)) (node (lf 16175145161) (lf 9395404812) (lf 16175145161) (lf 16175145161)) (lf 3211609)) (node (node (lf 6509830169) (lf 9297996768450533867548) (lf 6509830169) (lf 6509830169)) (node (lf 5436432453) (lf 882810539720867852) (lf 5436432453) (lf 5436432453)) (node (lf 16980549861) (lf 6936777503711955402790) (lf 16980549861) (lf 16980549861)) (lf 927848735823216664)))) (node (node (node (node (lf 1335431) (lf 95668450738216) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 9298167905236374257692) (lf 1368103) (lf 1368103)) (node (lf 1071978770998018190) (lf 122609103093780) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577650871) (lf 1044926379995103270) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476787339) (lf 963877535123947578) (lf 11476787339) (lf 11476787339)) (node (lf 133602945179827) (lf 927840484519739436) (lf 133602945179827) (lf 133602945179827)) (node (lf 120410684874907) (lf 122608700555332) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023663) (lf 8117450201319434911804) (lf 2023663) (lf 2023663))) (node (node (lf 29139004497941) (lf 900818891184701456) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064422427) (lf 8265069185507607035956) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925283) (lf 747672310840082440) (lf 1925283) (lf 1925283)) (lf 3457325)) (node (node (lf 85837127663781805736230924) (lf 963880281621315608) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 8265123247394833252438) (lf 1728707) (lf 1728707)) (node (lf 16040943823) (lf 990868890010124300) (lf 16040943823) (lf 16040943823)) (lf 3309929))) (node (node (node (lf 9463472261) (lf 98966985670700) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 109963242799144) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698602707) (lf 1004410480183771174) (lf 14698602707) (lf 14698602707)) (node (lf 8389615675) (lf 108863060230186) (lf 8389615675) (lf 8389615675))) (node (node (lf 702640716170477700) (lf 138551552344128) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64324987412501) (lf 1135009369000722476) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725987057693) (lf 1099000917913403462) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105585) (lf 9003002003250161090620) (lf 2105585) (lf 2105585))) (node (node (lf 12282159239) (lf 8855446040869469945872) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 927843783054721082) (lf 1548349) (lf 1548349)) (node (lf 1892455) (lf 7748461248061741924360) (lf 1892455) (lf 1892455)) (lf 3440961)) (node (node (lf 778273) (lf 85766202261532) (lf 778273) (lf 778273)) (node (lf 127008023060679) (lf 1004400582565707784) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990771) (lf 846777889042399252) (lf 1990771) (lf 1990771)) (lf 3416479))) (node (node (node (lf 13355901063) (lf 95668450885678) (lf 13355901063) (lf 13355901063)) (node (lf 1053944578863022218) (lf 13422297128) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 134155184259268) (lf 882810542271004722) (lf 134155184259268) (lf 134155184259268)) (node (lf 114852675792889672658288700) (lf 8117414167024857743410) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13892706443) (lf 981902379597906006) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 981902372551442476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778327) (lf 115455096979538) (lf 778327) (lf 778327)) (node (lf 3375377) (lf 115462277578826) (lf 3375377) (lf 3375377))) (node (node (lf 84628054252200188107194376) (lf 810731499300421656) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 68723839311901) (lf 138551887888448) (lf 68723839311901) (lf 68723839311901)) (node (lf 62129454243881) (lf 111059801817096) (lf 62129454243881) (lf 62129454243881)) (lf 3457357)) (node (node (lf 1564823) (lf 1080949679992438812) (lf 1564823) (lf 1564823)) (node (lf 127556839309448) (lf 1004423672310235144) (lf 127556839309448) (lf 127556839309448)) (node (lf 2007157) (lf 134148203872276) (lf 2007157) (lf 2007157)) (lf 734172511369134104))) (node (node (node (lf 110511187370117) (lf 963869282075697204) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040452239) (lf 1008923970718318632) (lf 16040452239) (lf 16040452239)) (node (lf 9076798001593970114710) (lf 945860937456959544) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056879) (lf 107764488110136) (lf 1056879) (lf 1056879))) (node (node (lf 9731940489) (lf 900805697044971536) (lf 9731940489) (lf 9731940489)) (node (lf 31339772813337) (lf 8264979113515059462196) (lf 31339772813337) (lf 31339772813337)) (node (lf 843877) (lf 15571083368) (lf 843877) (lf 843877)) (lf 3359007)) (node (node (lf 14698127515) (lf 7896017195049270280216) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 1008923977697722454) (lf 516151) (lf 516151)) (node (lf 16040943819) (lf 91268860657676) (lf 16040943819) (lf 16040943819)) (lf 3359067)) (node (node (lf 10805813401) (lf 1008892084880932892) (lf 10805813401) (lf 10805813401)) (node (lf 5033730061) (lf 1004418175020449804) (lf 5033730061) (lf 5033730061)) (node (lf 16443547829) (lf 828753596807315494) (lf 16443547829) (lf 16443547829)) (lf 981891931351760920)))) (node (node (node (node (lf 1597579) (lf 10939269160) (lf 1597579) (lf 1597579)) (node (lf 10847144912192706764806) (lf 102258474057768) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 5436465169) (lf 122609640030228) (lf 5436465169) (lf 5436465169)) (node (lf 17248985321) (lf 134151559610406) (lf 17248985321) (lf 17248985321))) (node (node (lf 13624500363) (lf 1135009371618508858) (lf 13624500363) (lf 13624500363)) (node (lf 133603213631667) (lf 1080962874132037676) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675162) (lf 14966882372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958079) (lf 8117477222917199183932) (lf 1958079) (lf 1958079))) (node (node (lf 10182836931262867980292) (lf 963880281084444688) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103916399648939) (lf 9298122882434240004148) (lf 103916399648939) (lf 103916399648939)) (node (lf 8929278100447367282850) (lf 6789167505832317108232) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162419)) (node (node (lf 103914654638221) (lf 1135017067461705752) (lf 103914654638221) (lf 103914654638221)) (node (lf 13490495621) (lf 9298167937122211463254) (lf 13490495621) (lf 13490495621)) (node (lf 16040714415) (lf 127552744914956) (lf 16040714415) (lf 16040714415)) (lf 3457393))) (node (node (node (lf 1105927) (lf 13086752812) (lf 1105927) (lf 1105927)) (node (lf 10920940896786378440712) (lf 1008905279020367912) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14698569875) (lf 122606687289382) (lf 14698569875) (lf 14698569875)) (node (lf 16980599003) (lf 11409227818) (lf 16980599003) (lf 16980599003))) (node (node (lf 85771571798148) (lf 123158725419104) (lf 85771571798148) (lf 85771571798148)) (node (lf 4094074901) (lf 123151745286188) (lf 4094074901) (lf 4094074901)) (node (lf 123709890977949) (lf 13557555274) (lf 123709890977949) (lf 123709890977949)) (node (lf 3187075) (lf 111063828348996) (lf 3187075) (lf 3187075))) (node (node (lf 1253401) (lf 8043483061248158040088) (lf 1253401) (lf 1253401)) (node (lf 68723839311931) (lf 981894682412531770) (lf 68723839311931) (lf 68723839311931)) (node (lf 6912794663) (lf 101164197019656) (lf 6912794663) (lf 6912794663)) (lf 3547567)) (node (node (lf 188431) (lf 1008892084880736284) (lf 188431) (lf 188431)) (node (lf 7896134315035445444742) (lf 1004406080123928584) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255332435) (lf 909830483788398612) (lf 8255332435) (lf 8255332435)) (lf 3383707))) (node (node (node (lf 13745036271621) (lf 927837191689322542) (lf 13745036271621) (lf 13745036271621)) (node (lf 4094009357) (lf 123151745286184) (lf 4094009357) (lf 4094009357)) (node (lf 48934106488855) (lf 1004418177570586674) (lf 48934106488855) (lf 48934106488855)) (node (lf 139105067245757) (lf 11946033202) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7600842263877932630150) (lf 1080981571400237142) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669491) (lf 1008926169741606956) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827031) (lf 14093639762) (lf 1827031) (lf 1827031)) (node (lf 3522833) (lf 14093533264) (lf 3522833) (lf 3522833))) (node (node (lf 87971199107208) (lf 109961363685400) (lf 87971199107208) (lf 87971199107208)) (node (lf 68723570745373) (lf 981902372551442496) (lf 68723570745373) (lf 68723570745373)) (node (lf 1621357445551800360) (lf 1098953083654373384) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 3490127)) (node (node (lf 8191210140627507527822) (lf 900818891990007836) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314800843) (lf 1098983321566609416) (lf 129207314800843) (lf 129207314800843)) (node (lf 13724936101522781798452) (lf 14764703764) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 783715955561054232))) (node (node (node (lf 900799099506311300) (lf 837769597188259894) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1425552) (lf 1080983764853276712) (lf 1425552) (lf 1425552)) (node (lf 189121973370904) (lf 1098983324787834936) (lf 189121973370904) (lf 189121973370904)) (node (lf 1007711) (lf 111063023042616) (lf 1007711) (lf 1007711))) (node (node (lf 1204243) (lf 109960826781712) (lf 1204243) (lf 1204243)) (node (lf 35737953542185) (lf 963869282075672628) (lf 35737953542185) (lf 35737953542185)) (node (lf 13060808272824844976194) (lf 630578715964833800) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3178789)) (node (node (lf 14698111115) (lf 819738699360550936) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 1135026966287581274) (lf 1564847) (lf 1564847)) (node (lf 15772246187) (lf 8560054939110678544396) (lf 15772246187) (lf 15772246187)) (lf 3318163)) (node (node (lf 15100813465) (lf 981894680399265820) (lf 15100813465) (lf 15100813465)) (node (lf 6241787917) (lf 9396019212) (lf 6241787917) (lf 6241787917)) (node (lf 16980549813) (lf 846767994779959334) (lf 16980549813) (lf 16980549813)) (lf 89620667007004))))))
set_option maxRecDepth 524288 in
private def p29824 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f7278dc4dd1e3513d626d84f49f87136c7e14fb98d263ee27dbc2031f6d3e7e26f8f9e9f8f08147e34fb186f63ec27c0c5511f013e3e0f98f8e9eb71abc7ad4f7d872a3df27bfc3951efd3e162e98f849ecf0e547b34fe583f63d3a7aac3751ea93dd61ca8f749e8f0e347a34f1d87223c727b2c4dd1ec91e561bd87949e0f1314783427b86fe09ea20cc4e108310946102825084ab081412a4253840a094a1d1c3910745126e26e849a87db0e541f643e7872a0f9a1f2c39507c9104e270841288231384208441789c2105a174c37d05d10bb61be82ec85df0df4177433586f60cd2197c37b065d0cb61bd832c8457080c11542278406089a116c2030459095e10282568547081c15142a7840e0a9a222c39708890896101822487870e4c1e1447789be11da23ac4df08e911ce26f847285cf0df417342eb86fa0baa155c20705550a9610382a48553081c1544259840a09621e2c39307890f061c983c0877b0e4c1de43bf87260efa1f4c39507d10fae1ca83ea88df137c237447189be11c2251c4dd0945127e26e849e893b137424e44a189ba1282728c3951ca113be26d84ee89db136c27644f389b613ca31dc3930c753f161868fe49f4b08147d2451d8a3a3f12792c4df1e4906be10381ae9e570df47954f1784063c5a7fbc7850ddb1ebc3764ff580660e2a7f9cf9707153fc60818fd28e1f1ebc3874fcd82623f340af476b8f161daa392c7af0e493fbe02881de9fdb17747f5c38b0e8e1eaa7f4c1011fa53f9e37387aa8c7701642a883c48737081c320863b0555036606c80d500490e2e1c5839a8033143c00c82289fcb0df4306812f05d53f8e26986af09cd13c626384f096533f6c2da4981965226044a682fb148d260618289809653262c59482fd14ad3f860f3833d02d606427efc17f019a077a7e4c1f51f913f76320832e89d7134c2754fdb8b22163c28f4fd986fa04bc1734fd784ea16c41404fd58d121a443344fd3871600cc08e8f9707353f461cb839108a93f3e26f8613076e11d27e6c4df1e063edc30984749f971acc7a88fb50a3d3f2626986af09ce3d7c7804fc7872a15fc28f4fc58a1e0064115433186f60cc27e1c1ff09e13f06008801900f53efe7da8fb69f7b005403d4fbb85560094124817d06653ee6345866e9f6f01341154fb58a9e152c3504fb383ee05727d8c64106613d463598f509303260417c898a9f5f1e5c368c77f0da13eb60fe81649f57080c2a382269f53030c135433386f60cca7d3c37b0c820cca7d2c57f013e095a7d1c5250ab938962ce85990a3d11fe22e847e89eb1aec27a4d1f9a3e36a40a28e249f431a44343862e9f3f04c42394f9d838607340af47478efe1d1a7cdc1c3039a0592373c77f0dcd3e662d985b10d413e5e3a486e98e621ba27cac50b0a1a1932781c5511e053e4e3528635095a19642d587b50f6e1e721c3c6a706e607d41aa83869f231aa41c24f8f89a61aac21684e89f1b02fc35886a09f170e4c27084df07893e2630e86250d41091e04682468e3f1ec438f4f8783fa3b2606980fc82cf14ac764416382c607140b34f858222111216bc37705ad3e0e36687429eb70dcc7ad4f8185b63c0a7bfc09507cd3df60bb817307cd3dee26f8139004a05c40ef4f798e661c663df87189eef07240ed80fc8de31edc37840bf8c7a18ec28f40bb8176002c05f4229840608a27bac09507d13c0e1018f029ee73b047b8ced507ee36627b7c57b07d20f9400e86430a3d3db60dd80e89ed705b42444f698b1616b220ac4e101ba10527b3c09507d53d96321843d093d3d8e76084011b313d8626981f51eb613a47afc73b0f131e2c3c44f5d86ee0be47adc1f507113d661bb82190b1609ac0df82d89eaf07f40af4f558c7205bc18d4f5386f619247a8c58f0d413d3e26d84c909e13d3626e837b0c961a827a5c5670c4d19b62f8866c835f174c08882a6835b06b40e181ae9e93149c1094f478a7e011c1d74f4581361444287850b04b205e40124f43846208447a0c0671e7f1c04366c7b30d993cf62028e809e7710bc2274f3981c20a0a318c6410d4118b631886890c593cde0d280bc9e6b1acc3344f33847a0842796c0371e593cc60fb81609e5f0c8c0ef40f5833e03d405a4f2d81ee02e2795c61702760baa794c103023d3c9e29582c304293c9630b813b08e53c8e08f8f218e061b963cd86e48df307043bc87b70df13c7e30c861f0d413c7601d83a29e3718fc24f4085812602d2041c0850012020a78cc4db09e93c561ca8f149e2f151c170805504553c562bf809f07d11e56324832e8e131574339c7950e1110562cf84148ce319c434386728ea3015c012470d89c21052364c6c90e191d2e3bf87508d7f1afc3a54f138e961e563d887928eaf1e843ab47118f621c423b2c13103bd1b1636287648d871b0c3ca474d8d861d32385c7b30e153c463d887089e1f03b4786c7870db71e8436d4139826a04e40124f0b826e04cc0124f09825a04ac0124f078c7e05dc24f4f058156100a781c05904553c061b983869dff04bc0b24e5182e605dc1f54e479ca23bfc7234ef99df20ae41578e529dff0af41578e5a9ca30ae47284e479c8e394616082b11ca1391e72382b51ce53bf65c0842912493bee213841d16dd3be672482b11cd53bde028805503bd33fe0158031005e33fa77ac1f50709) (ReplayFast.packedGroup 6 0x3f2c32e51279a7e05146dd51258842280a7fbc1ef1fed250e25489429f9b18d47e6512383de0552824c1ef2091043e28582568217043c08581dea2433b646cd83f71d85284e25984b5094e284a88fc43708dd2d1e31b8635168d44760ba8361034d446e0f683510d520c041c251198d5218d4256907ea22f0dec0ba81dea22b05d419950cf84aa165c86750eb8b3e037420b505d825243aa812c33b04864172811c1f5063b090c19d863902de408c18e872d0e691c4e812826084d3162c19d824304c21c4c38b87190e7209a40da902aa2273de41344fa786ca3e9a888c1f52045443e121833b04c21c4c38b87190e7209a433b8f00a21b106c214891ca21705d47d84f6d83ca1b7437a8f6ca21303140f28423220f421c786cf0d01d13e4635581f31f211bde37b80e8a20b00dc05a5103886e11ca880c041043d43fe2be8256a1fb07a42139086a1f718d432c50f98eba1e1a87bc171035143d609381c0a1e704ec23a50f19f96195a7e6c6a71f9943be21b8691093d43b61cb8395093943ae30282d6a1d31e041d750e782f6077a872c6870d16438e25090e1839e1c3286fc1cf0941437621b8f24a1b719f432c50d98d861d0a841c1fb2105435e7d4807aa1ab3f2c2734d479a8e08c470150d386a642ca868c6ed0e6e0e22867c57f0e1943362a683c2a197080427a50c98d7613b2863cd4b218b08c470350c38de2064a860cf0307a942fe100908ea17b080427750bb8d6619ba85ccd5b0466345285bc7790f053d3e0fd86bb1e9d42d63988488a1673c040c990b18dea1cea857c0c501d141de83b838a9f2316240628f90a15b05d40d550ab82e205cc01250a983be0b9413d46f78db61bda853c7790eb53e9e0ba8fa6a14b05c40d550a3874a1022850c58b0f0e1e442d5509f8d121a44337509d8d520d5483c509b87b642662c684068b9b173435050978b1a09a284ac55d0d861c02849c6490665424631f84bd0cdd423e35a84f0a11b05ac19e8192a08f0d5c823508b818603a2844c69704f5421e25b90858d4e0eba7b4c7870f221b6c3c087190186162c7b4879b046e03aa841c6bb09e51d9626f8764a1031aa483fcf0120fb196483dc78f0e6941e60f880ab20c1402e35a900aa04307d4810500da01a16aa7fbc4eb1fee055283bc7070e9141d678684eaa0e71c6436b50718c720f6c244506f870a40240aa506d9e160bb2835c64b094541a610b82d8a0cf10dc25144658c0a04a42325065885a4082831c12f05d54186780902701d10a86322817905420cd282fd0130b5541760b7863906391bce37980e8a0b717a43345059838e07540af5057825e0bb282ac54720a1414e1d9851ea0a301341144fcd9f9a0eba7b6cf6d0325413e0d8831ca01f1aec807504d8b2a16d2825c547045141260938154a08f1aa4780504582ee1282821c589080d41062a883c2a07f07ec277503d839e03f281dc23d1ab940e625284eea06f07ec26484eea06b01e47c3503383ee06a2818c3a507a140be1d884128b5f0ec420b869708e916a62d786770b5140b60f3902b8d5a3c02814c2011e31409e36e873aa017132c80550258e2e1ce2811c6af1e0140863578f01203f3d7c1d7501d818a101a80dc6db01d540663c885aca02f05ac0c95015812a02f2809c73d0f49404610084f2a01f0804278500da00213aa805c1fb09e54026377873aa00f3ea403f50058b1216b2801c3af20031e243d14fff8eb21b5a7fec58d04d53fee2a38fb69ff303ac36fc6df0b591bce36d86f29fdb1b143a24fdf8b460a227e6c6591f971e3c3c14fbf83fe3c627ddc12f02c13ea6024804b03bd3c3e2168f0f1f1d3e4607485ab0dbf1b7c3d24f6f8b26105a7b5c01300f53d8e2948fec89ff1dc427f4f6183ee057a7aec5930b693d461d884749e9704ec30b8f2508720bbc08882a89e871a9c25b84e69e4f1cac18d4ef58222174c15447bf8f1e19723dec2031f951ede1038fba8f6b080c7e647b384063efa3d8c02b1e851ebe1b98f608f533d8c77244f189b613c23d0c4dd1fbd1e7e31e8f508f370de47d4457586e63e42123c575048d1e2e26a8f6a8eff00c4793477d8d5e3d7207ac03701e91cfe1ca8f6e8cdb18247a544e98d6219b21c4c373071109a61bc8268875f134c27443a9871a0ea21bbc38d075d0b661bb82d884d70de4135443586e63bd21c2c37307090e0e1b9838287030dcc1c0438f871e10d21d5c38d07550eb61c683ac88630e3c2184433871e10ca242c4d50909122626a8488880f1364203473d8e7e1cf236fc73f0dbd07063c581c08deb1e2c37a475f8f161d7a398c78b0ef91b763c586dc8ddf1e2c37740078e62001a383c7310e0d1b4e39886d28ee71dfc3b946d58efe1b523c8c7a10f3d1d763d0875c8e2f1e8438b47698f5e1da23c7c7b70f691de63db87788eab1edc3aa472d8f6e1cb238ac7b70e291a163df86848d8f1efc36347778f7e1dda3acc7bf0eb11cae3df872a8e471efc39147718f361ea23b7c79b0ee11ca63cd87288ec31ecc3b746bd8f621af237ec7b10ec11a163de868489ff1e3c27f46fb8f2213fa0e0c6fd03811bde37d81c08d8f1bdc0e040078d8e001a360c6c1000d1af635e800686370dd418d431d86ea0c72243c4d5090d118e26b846288cf135c233446589ae1192204c4d90811139e26984e69fc707d47f14fdd86f6)) (q (ReplayFast.packedGroup 6 0x47f60498254a3f703dc03d51f98da61d4a8a0c041228147de26e84e11efd47d660f91bd18153c3e0f98f0ea3e714ec29c8c3e8f6301043d843ad880a0eb28f8c53b008208dc10e4f338a4e3cca8f7c1f50d5e0e247af8fe2a3db111c60f51eb89be138429d8539180a18ec60a4c3b89be138429d8539187618ec6525075884603140f9907501d532be26f84e10a7614e461bcc370c76323261fc4df09c230fc31d8caea3d3013404051e789be1384624863b196d2fb62968bec9f7b00347de43ad808e14fc1d651e58d1a478e34c8626a3c3013c7c551df834a19aa8eec4df09c2013c1e483bea3b7038413f51d98a2611128ebc5c90551269632784ce8193109c4d240c7818e032435e51d58f1e19524d8d07b0ca926b626f84dd237926ae33782cb0cd124fe49f89b1135612dc4d649b1895612c44d850978196425a8e9d1c9075d3e5e7cb8118a3a31d843a151138196163488951cf89b6137c27091cf1266106c49451cf8852136c26f84e1083e2e1a8e6d0190711472e355842d1f1e472680085aca38f1ab41c15019a0321ce28e2c1f50d5e18d4254835122aa470e83d8656a333466403551c1879e02028dfc2db062146f61cb8f84a3770b4c14851b98586084a5f3cbf10c762f9a8dbc04f077d46d6353865ca36701e414451258c960604199507f8d5218d483f504180b241027d8c3631f61250e89289fc927f24fc4a18940a3631adc31746318d6618c281ec1c3207946be1009130a35b011c10e51a38ae2164c7c451838a8e300a8bbc5b11f1145961368228a203097469350b38a8a0f0263bc25f18ed41de1548f238a26095a681c6b71943189c649c6970b6931fe31f849a98ef0afc0c48f23042931b62bf83ea98d305dc2514c0f84da0952604c31f0551300e16d822a97fb1904335470b8a764402360c70b0d812fe616d82a697eb17f43354bef877a0f1402783d697db00d410a4be3805e00ac681477180c6326c3b88bfd17c62fb415882b3181d2f8e29680351812315415f907717e91dc664d80630ee214b401a8be318ee2fb65f4852d006a2fd25f4c52d006a41da5f1cc4317d22f8c5f68101056608bc10987050dce2fe23b8cbfd00c630946368c0318ca33e408085bb06fe2fbc3b84c03980630241618c6898ef30941598c6498db0b2c1bd85f106d530ae2fc82ce8ee300c42958771042530460f390b28ee30dec38287030dce1dc408f917b0bbd300e15a82b318552fd61bf821317df2fbc13f4bdf867e2a4a5e6c357156d2f061e583c280c7018c2968c9a80c7018c8af4bb1801a006c05b40639782310c601822f00c62ec45f140639886300c11780e1178200d415d82130e0a1c0c368877100c62fd46088c43006a038411782bb04261c1436880630dce0aec01a80f723060dec1be8bcd17be040c2e4811f0556061462bc00d003602f2608d18301ee468c5e64bf5988600d411782bb04261c14373918317ea040c5fcc11d028e2fe2601cbc1006a460c62b8c7717ea2f8c5f68c6d1822300a63bcbb1006a460c1bd837d192631dc6368c7f0b920a9415691769927460c608845498db0b0c63682129763038462180f7176201047c14c5797de2ff2608c37b06fa172416382a497df310c11880f717b52f068c1828b18862fbc6498c11006246b48af8c5718da084c1188bc098db16e48b24c5781c20a2c8d680311886315c65082c718da08bc10987050da2018c5e0c0f71781018e020814300c546b615682c318ad458629c80430ab6019c21283ac98871a7c3478c4322c146ae0338faf0ab546a629c855aa34f040c08e51a58b8e147a8d1c5b90bb93e0e016838b1f06019a8afc37f04fd28ce8af8a32a343010c034519f806a45de83b821298af0dec1be8ca122ee315a8ced0770421464e1bd837f04b315fc04f82589887464c621519b80120e8a362c6c50e9d425629390951e91466679f8210a32f136406581c0a32b17e43134f2182020acc790510da21a2dbc20f8922a3270df41bf8faaa32315bc313518f802602da8c6c14d00d1462e29c83a8a313122c7b35187809e0f0a8bdc18522f546161a58aaca2c30dfc8b0518386f60df48c0c1110ba60aaa8bfc3cd22fb00e41d1517b8c9e0dba8bcc37b06fe45c27f3c11d1fce17728bbc5c9054945d619e8af8a2e727744ed833f13c545c604982509e4304747908f48a2df14e40218376a2db00c408e8f2104253e8e29c8fa2a2d715141e145c18b82041c1c75169828e04728b3c21522cb17743b88702a2c716ec2ee51618b6a0a028afd15f05f20bf44b8515f928e0bec51a515d8d1e1a6c313515b83ae07240af5159861e05828abc37d06fe0134112515586a215d21bac3750c6e1a12391c33f0252181414682f305ae15d43918732a0c307c483045cd8ba217328a9c6370cb145466dc82c31d0d453e05481e5032545362998f1ca2971aec80851498bd217ec7125147839a128a84cc0cb21314516098815ea1e312a431a86a703d2421c1ae90f0a28700ac11c852b057a45060348f3f04251d460ef810b0ea144fe0c0864b093d44f635885f10c5544ee35c862aa2730334067802482e705cc0b8913780e601b40125027a04e0e2289ac16b0c6e0c6a899c6a709520eba769c4a707b6106c76951318d723c62857c1f3084642ba897c60502520b62896c4b7032544ae296838aa253) (ReplayFast.packedGroup 6 0x5423f8c7f10fe6147a5d3c5970a3d2dd6349870c934f030c2168f0d1f1d267e0f486af21a51ebe35787ae932f1a942d54711813a124c1f546f98126095a37bc68b0d2619a235ec6b10c4d16fe0fe87a1226e16f626e90e68a4b12b431a90fb22321ee40d890b4890b17e4316445f8b12472a08cc16d02310f760f48190848f07cc2119132823307a40c9411583ce4232052c78d0e7a3d6a022cced008a0294063c44d19e5029661780a509b6137c0e581d309ba1294063845d0352045425a84af172d045626d84df09ba28342538a0e818f0294022844b17ee0ffc66340a5808a112c617855523ee1134052914d022a031c65c83f1198d031e225844d229a045461491f708ba04640638cd08233076426d84df039613740af8119179605144d384a71351046626d84df09ba120c5cb84b30be22e6a08accdb08ba0e941ea8ccb018f03dc8e740a5808a113467291f719760fc466440459852327c2928c2f188e0e942aa803307161d243748707008a091c1e780a5135a172408c80ff0206117c08a8f490476031c63c42c7858e0a9a08cc9ad0a4a00cc1c587430d861d143b78c2f011a3f4c7d1847f090215641048cc709c2108456240a5985e0e942aa8247079e01140528c9f0a4a00cc1c587450ede1d2437483dd1fa60f74623804d185e0acc08c43dd81fe0f742424119823216f423f8c5e8b7b11241ee8c63001a062c03f80f717d5091e0228c9f0a4a091c2308c60848f011462380a5009a327c617852500660e2c3a186c30e821c4426e84e1135a172466c81031fa60ab415d82bf18fa321416d8c03044a0a9c152850b1f46098c00d831f07da0824626824719751216081810118bd11860808c3a88bf048408c82ad01fe04041ee8c5f0b920a9c15d82db18f10f7626f84dd0283171c2224045988e029461783a509be13742aa813f008a171c222800d009a4702022cced027e029464f8c2f188e011422e8c3f17ee0ff4663404587ba327c61783a509b6137c2aa8045079e2dda022c52500660e2c3a186c302821d0435f808d07520ddc02284df09ba15542ac858908421aac1d787810eb2101c22f83db16e9117e1d283ce87bb129422840a5993e30bc292803307161d2438386e9074a15541e980a507ba129422884df09ba0e5c7c2845f17aa318415986e088bf13742e384df088a03fc1cb8f8509b6051c0a28bbb176e0acc08f818d18722efc1658b0a87bb02941ee844919ca05145eb43dd814a30bc1d2855507a6327c292803307161d0c36187490da61d0437e86bf09b6137c22f814517a2117408183dd16ed117e35f80330a4a30bc5ea823d22c233221eec1ef011a13440a284790ab22f445d383a9071e162421086ab0b7a16fc34290e8814b072c0ec815f185e0e942aa83d3193e1494019838b0e921b4c3748741188e1a3426d84df0d3213742708997133226544cd83a718b6267c05280ff0206040462f85c90c5e031e2fc8bf8814b0e9c1c684d10232031c35e81e902da0f7422f8bab17aa336403284610846029437b445f89a2117c22e8ba90df212124cfc1cb03b2057c26d899b09c2265426e899909be00cc1c587490da61ba42eb84490b8e11145eb80ff00ca3f4c08c85f1084643c44cf4c5b89be137425284ab08a204642e380ff088930fe01b804d23f530ee1598fd2987311e408b85f9161d30de20e8a70986b137c2708c36985f32d427084df0c76311a148c10322d1041e01b80f700fd023629b853b0a72023490291e1185214ec29c808d240a041c29b8c3905660aec61f82911865023611e808c97cf111422a408d8a7614e40468c3f020e13f61598c28811b1a3434c85550c5e1a3434c85550c4e30a408385c9057e14ec29c89ad195630a408191f3028a00a408382ad09fa14dc26f84e1187618ec7c59207011a30d401f80150d962f9c35e82a901120c7c6174c3b98720b6c15380151805023629d8539135a32ac08191f3028a00a408382ad09fa14dc26f84e10c763e2c9038c35007e005436586bd05520c7c617808d23ee30ea61fc4df09c24822083c5390a76041c61f4721807247a2370c23d0425155e00a822a820f14e429d81072406479a148c04d1805041e29c853b09ee13ec29b84df09ba041c65583971f0a112c2e391eb195e111401980ff002a0e2c7e98f8b0e82051461c8bc718b61c7c6414107a41614e429d84f709f614dc2ab86e1020e30a40818031028a48148ee8c391f6e0b4c16d8c5b052231dc39086e7023e06148ddc5f106e1041e2ab81072375483636686e2a37714ec29c920509ee00ac11e82130e0a1b9c3688069000a46ea083d20b0a7214ec27d853723ba30e47db804d18060b4c62d810705221c8437391bb98521c0e018811c8dc3155c90585390a7613dc27d8537058e0b2c8f58031020631dc08e86e10dca1c7c3818213047a48148ee8c3918b6320e8dd8fb698ef00c409f8145240a477401c8c391906013463b807b01ee2f9a2abc4f709f632bc8f5810300663f4c1c587410dfa0e3c23c85f90d3a1a3426d8555241e155c906520f89b628fa906c5b51649482e34c85550d1a18ba904cc5b0c7630c2655c4df09c230f431d8caaa40f3e2c01f8068a40b137c2708bc70c762ed2901c5d70d1a1a642aa86269867137c2708c710c7630ca5f3c4df09c22f9a900cf110d9547fe119823d1769))) (q (q (ReplayFast.packedGroup 6 0xe441e852eba58607b40f3894096972d2c19f835713d52d2e5a5833d142d4ba60888454a5cf18d40b684b1090d4b3e88184cea50705ec96747bf86a21efc94152e5839a07540508f08a5c7130433447bf89721efa970c3db1b25087e023821e868b0d0c1a289fa832f045c0cb4b91883e2e4296fc2bf1bad4b760fa84eaa45f1abc91752db897a19a296cc1c309e5063e0f18117031d49c634b9271174d016e1da805aa0b71a4c345905aa5af230420d88baa4a71a4c34b9252a52f4a5c4cd52098d3e1a7434b82ef03be482434f869d0212487a96ac9f716720d2c5b34e6185623982969ce53056a3aaa968c54907894b3e21f84a2a59b172415352cb81a6104a964c41d14114b1e0b58984819f033c02d52c5887611ca961c1f503d207bc49e4b0d96262c3c2548b0ca58315241de52bf819e04dc02d4b2d824e0494596525fa4ca497a95ec339069e0d444f752a99322078c4fb50b18b924aa20cbc34f250642c40cb4b5d96ba109c20e8b5aa57717ec37b52b98aee0fa2404c8a310120d3c43852b78122023c0ef49018852106c4804f2f8d3e1a7494e92571e5d4ad62bc8254a5670a3482e51c1a1ce4702958c09b03bd3bc615e8ef09f630a547d881cd05d54abe2bb8f74a55b0e5c1c8844ea557002400980bca553174c22a52a7915e106c45352a58276174c1774dbf9b7e0fc46e252a3839e0cd2950c4c92295132e265914aa53f004c1e0529d8af2094a94dc41d07b63b5294cc04b02794a5e2108994a4cf130c93352958bd61752949c5ff0cd54a4610382ee97df2fbc1e7528f9086210428f528d9f4e287a945c219225d4a2619c8a1ea50f1a2c34b9190a50b15042b8528383ce0d3c1c2528189823d924e4c9c9138a0cf4548527f8d3e1a4c34e86971fb61ef4102820724f127261a78339139149f617582e9026e08a20c8c6a7022e12dc0c8527b8d261a5c14f9279a4f20bba78dc1cd1e350f4e237844b07a549e60e68334a4ef0a5419851358bfe44d293ac203040e0ba2273c57923f906460f184e70f0a1e0c37686f103220542939c6930d160d9c3355271876249725d3c59b174d49be14d8330a4db275c1ab8ae687ef3a841fb8e98a4d7004400f80bca4d30d744e55267887a30e22f6c6930d2e10e42f685d4a4cb0e5c1c9846e8ba7081c1cb85d30a3d1f763ed87dd0a3d2136425884d0a3d498e097830d1f59498634586970bce0c2c315525f827211d292ec43908dd496e0ff84f4a4b302b408a522f83ea0d3c9175257812e095292ac41b16e5429e7e990a71fdd494e25181cd08ed48960569224a4a30d5c4ea524f9596106c56250d5896607bc86a501f8d5e07b4259901f223549362629044a4970c7c1295249852a3caa8dac13b05dd435686a91b4a48f12d40548d96a48b1a2c34b8626a4871084488524183de07ac482523f8f1e46d291ec1c3093d48ee0fc8ba8a47312dc1ab9160a46f10840f791c8a46b0a547d85233839a0bba80bc1e9068e405a917c4b5245d48c6357922fa03e10d2916c6ab09d548ae25e84a0a4531c9416c52278aea41ec87d5225822e0652911c53921294536021914d2351472635591c909d548861ce86010a6946660159198a43f04340ef47bf8f7e1cd290ec035005e363a90dc13b05d946b629f91aca4330434904521783ce2fd61ab85748373108451541b3884229620d8c31f059906560ca81b1032d055e349868b17e9054e0ab81b302a506460dc8190a42b241c480921388422412908c0550455292e4a88a6105f6292a604c2c9181141be0f6906ea3c302448f0520f9dea0bba5aecb6508362d72905c47916f147c60c08334a3bb0164114493780aa4772339c53b23e219cc2ad492f925e106c49b51358d261a2c89a520986420aa2903c44908dd480e005801301014806026804b05dd463e004918ea3e70c0451051eb8012465a8f0c19901694776170822aa383056423a51978122066405e517f8646095a0c7c1510372063a8b4c1a50175459626680baa2c33f8c7af8434a29b3ebc0335135898e19a2896c10b088944a6515894508f2289a88cc3cb009e42ca87ec42315a92ade87e835106722ada87ecaad068a2b0a87cca21145e0cfc50f43f787ee3632879c093017143c69008066a1d307e40d34a4d94c60d2452650e7809e0f02869ca8706aa298285ac5bb02020a4a84dca6306be26da846ca2f13660d5c510508780260952292c6a90a493f362548fcc9e4300c479050658d4a19727c8c4251f21411e0f4912c8f67455c3d949a783e6269a08cc4ab02311b8629386e08c630dec318501586f2465a7f7c0cb21353f4e0b790709f4707c48454f8b83e641927c2c35320593cce0158f328e1708dc3854be3806a2f8a783c34b226933960f3904699b707a484344358d5e10d266cc0d31edd332e26e8f0699933324665889f067a204a665c33f06ae200a664c88f116a0d2c4024cbb840e081465cc36b196b0dc4657c175066932ae01d9014990b14a41c54c8389160faa63bc61721e5318e2a085430d4131862a3916498b714c48bf4c4d8a623c7261fc4c3187d311e25f908288130ebc87c8408987f10dc61c4c3b8d5644a487e4c3982ee127a5fcc1cd038a06a25fbc54907812fae02981de97af07e406781de97970c2c1134bbf9f6a08ac0968fee975717341544ba989c2034c0ef47f383da) (ReplayFast.packedGroup 6 0x425c84c875f0e39444e8899110808b011467b536383fe44c282fc6ad20be0e0a090c1fd02c1046e090800302354b562a283cb0ae116961ed85890d4a12b431a85a50f461cc43af84890376101a4c1c30505f2260a5a5cb4b25a92da635586a716d14d860fe8173034d4cae0988160a45718fc915525d8c1e4972278c1ff09e132160168c848dc300ac37052678c86499a926c63f2499486e30b921aa3bb15448ee510b86ca442a3a8c3930ea1468e27091a2a1530dfc8545321a6ae3a02975c5ff05a13fae95c8e229ee7167c2c98280823304649904e23a6b63dca6face83046637d26c1cd8304ba388a4d5c3e501411a761178e1082331a7408c4999801a00540404119a5d617fc08c89ab13321504298857082330c3c345811913564cac07b920320524ae47f5935b265b38ec12e8d989fd7493c7b949aba5d626aa426c51f0fba213423c884693571a5c08c89ab079a4cb269ec427083a233a4d5c1191356193c1568d3d0c4603dc7f584c126ba4d6a9afc70f0e6d4d762bb83e4a64b4c946cf535ba6b60fcc1fe8ebea6b7363c1f78d949fd73bac7608feb1ba94d6670382331d714d5e536842714d54a969528f24a6ab003c00b8080a6a7013c5fb4e0f9c1e08cc770535182b2077a9a7c5410b414d361d88c76a6973ab41198e00a69337fc1198ea6a68f05549a2d00907014d0e026854aa6831a4c34b8477261f073424f41b9837228b27f5c52900663fac2f04e1ba61e30de2138c3682331a5c08c85b12659359e6b3823d0462386a97dd2fb25f92d8623c8b6096572cac17e8990a0071aac80185aaa4d749ac97e533f95721ebc565533d94ae1ebc535533984be360299bcd871d0a0ff473b532b84e20a02939d273047208bc68e52739a7e08c46fe411982324c82714cd8704ba38a20d9cd630466345a08cc1190d161a5c99590290be60c3c99682810aaa167c13881b30d261a2c335833724e64aa42c1933726724cee70982311ab94ce65ae92ef15ab2b8c20d8ad4a66f440499ad335046235da99ac23104ba37b20d9c59f0d261a2c33583370aaa49cc95481b2a61f29cc20d8a82837306e451241b393561294178858303662984539930f150506ce97781b314bd4c4671f825d1b352ce659c8e1d046235aa59cc23d046634724f5c9eb16714bee80992f6a52f295c5118353137140ae935902aa52b07d40f489b6a5274a5c4ce526ba0264bea2d3c9ed158106ce35585a70f461e943c4873d075e4bf40d94e2d9b1209747164d679a3208cc6b350f1846235d25f6c04121e12fa65f48beca03311e45c44dfb8fb2209c23c882c8233046434ec69f0d261a7434b8f991a7b17fc4ccc6970d7919be16882db059d17b601580651e7e085208cc6930d1604642f6866b089a19ba2f6c5ff02320d9c1c889990d261a2c34b86692616111c31582c5252a4c4208cc68b0d264a4c2f983671332046434586970c560b1498592ab24d60f44140859f1c4a17b49684d1b9bf634f411d822f1a3534f680c8d3c9bf708e411e82311bf54c8e6ae83ef1aad4c66293852d1d8d4c4e1f78e0ca6233894140454b8a9608a2975c59f050144d62a58275045140661198d10a02f14ec692c2332129343e0168f62933304641ce81190ada4baa4c3c231264525b669282331a1d177e2dc85de917322e46a482331a2522e6118823d1c090c764cd895f1316261c4b6831d13311ef63d7898a8bfb299420d8a6a8bd7149c3d841579a7208c46fb41198d3e1a4c34e869702323e6413e913502ae0d9c985926b0bd617f480b45eb82321a4c34b869f0d3a3e6435e41578b261a4c345866b02ae17ac98887bd21724b5c80c88b9083622fa3dec69f0d261a7434b80190f794c464108823203144d68078118a0331a4c345866b02ae405e2f58fda967f0cf49894943847a356208cd13501461a4c34585830d2e0a042cf85f30c560c3c939866b0cd21af417892a926220cdc25285550982406498c924f07021cec37a93051286046480b8b3ea0334cd480c91d38d56474a80cca0120322d4a99acb550f5e2e02999d3331a2b08e468a53339bea08c469a53318b2e3d9c96550b9a64e42e268ac22f1a294cbe20d8b70a65b17cc35e532b84ea0a02994c23d046237aa993c23d04623842992c25d1c8944068808d04a64701047a053218d161a5c9784f4180563d04109531f82da267a98ec25b1d5d4c6e02180411c1501ae015806a96732ce44fb52eb8bfa14d24f3c9e713e22ae41a38b34a5534bac95449ab8d261a2c4d5531996aa4c5e2138b52a0333bec356901920594c5638c909696732ce41a38abe82bb07f474f815c93cf279c1a9833d155d279e4e6833b13cd4c4e0b58c10a6231a4c345836325254c3e20d9020a587361c1f98e7ea5534b0c954530d9b1a09747194ab58d1640a24f6cab513ae0cec4f6530b801e007405e530983ea07b44cd53079df62e02982ca01022a2d02981c4270f5d4c060fa81ed0ff14bfe20288baa52b1a4c34b9294a5fb1ab41c452fb8d5a16aa97cd0010b514036355900ca04b07d47afc6af09d63d7c88849eba04a27ac19d89d4a5ef1ab42d352f5828a36da979c5f30c514bc62f9862aa5df1ab42d3901320552ad61a9833d156940961a9833d15653a7e0e281d501f93a5e5a08b7b204a2ba2749ce9707f60fc47494e979d3e0fbc74b52ed8726)) (q (ReplayFast.packedGroup 6 0xec42208b7496ff2e3c5bf84d909a6234446784d7170e183c116876d042a10dc1cf83e3078e10ce6738bd919ba10cc6114b9b82f600925c7cb8f04592e661878162971f134c26c84d7171e2e1a5bfc4d909a6135c5c3860f045a08545bf8b8f886e11525bfc4d909a6234446784d7170e0f2401c83e3886e497488f84710d22184c0e681390a3e0f8c251460f89b2134c5b7822d0c1e10dc7f64b75974e104420b83df03aa11d428f460f89ae134c3078b7696bf07340ea8b750945183e116892b0c1e1a5c5acc6930816451c239460f92560eec1c9822d042a183c0ea870d16b212449ea800f0746113a5acc60f045a085422a84d30262266c78e917d187e3a7c500892301522fec5f28145175d183e49583bb072608b410a84d308e61a443078b330e1a2d461ef88bf0a3d2cce0e7840d094524ae238846f03aa1a5c20b422d89a6135449588e309b22e2c26b8b9711ca08b410a8b3319be49c49c58470966724ac576c4d509a62dea506c1f91d9124ae503892b1263135c26a8b9b16be40dc9dc8aec925708b436ac60b08e607148984385a0fa0e12341c6d50a3d08b626a84d7045a24ac3418a0717351a0e11684d709aa24ac5af876d0d0606dc49886bb173240dc506835725dd2bb626b84d5206e28341ab867f036e4202498c4d709aa2d7c27690291fca12944988a0d06ae2bb4378873519c92bb60de914e92572bb41168b330762136426a892b171e281e35a93aa92571364576822d16660ec426a9037140e2d641ab8b51040224ac0de8679015212e46084b5189b20ec426a9037140e2d6433f81b709de423c2528bdd171d2cce89881c5272d2bb611686b9045a13b48148fe5275612944ffc4d5037a19e45a88b7f13fe24841ab80a9182108b626a84d316f6134c26a88e309b22e2c26b8b97072e085466f8c7721d62ccc5769271082e075406d8475045a29f410c8c44a4571044209869703aa11da86fc41108261a4c86f50e18936127434990e0a0d706048354cbd8d6a48aa64cccbd07de3262915c4bd25b248aa929d25308214f5632186470a3d4f4e2c9870ca3a324cc2158b9ca317034c20b5189808610c436283aa9fdb135c2698b7699eb1a5c205847697ff0ff45ff45438a86183c28f4ceb84da4772659c0db00492f761ab90808edb33ac67a821509ae134c23d876d0d7e462c6598fed17ba0f248be4fed99f6135c269847b0eea1c1c8c48c2699eb327467d8523184e00cc8e88cea99bf136426a84d709a62e5c1d88b8a98a31adc2da4c0f8d6e4ea210accf519f608547f646ff809e0f240404215842a33ac9e9876d0eea1afc383918b1966309c01d82c30dc22f7407b8c0e842b2ffc281852107e6330410a83ff19e21bfc37e84470862337a607c3c926f1085610a82c3184d085601782151e9209741198c51188a027c6074cf59fda14c467a53d389ae134c23d4fed9fda32729e8c09501713fb67f683fb19e1474626b84d323a20e2a8c4c2c30dc13fb61fe8cfb0a4246247f68033184d4626252850307de46228e8d1d108f53fb61c58fed086146266788bff1982462466f44318b72135426b84308867135c269814508fa10cc37e876ca79f023c04a870ca317136426b918a8867135426b810308654f3635d8f5ca79701b47d653c9804e019a9e3c6ab075d48c60fa923084b34a7412c870ca78b178c2f78ba6a7870df430686a098db027c63650ff80b243fa0ffc1ff09dd4f061b38670a77f15a42b1851ea77b003c00e80b89def3bdc11650ff8aa20f0223ac61308e90c9619290fea777173415251678a56459a9dcc4b9095a28322e5c5cf0b961a829dbc54704554ed62e285c30d414ece3208334a76307c41aa8f009ffb0174030815f135131f60658ffc98f731f463d81dea75f1824303851ea75b19f432a4ff983e203143568589084a3fe282bc30d20ad4eae26384eca753182c31353a78d6217c42b792870b694e96305939d87623d449c5c1d5082d477e2b791b0a01307c4030902701d539462cf938b082933e680492fc989f159c62740af8d5602ba627c56d017d309635886688f3f0ec487540af83e610b427540898b261acc2da80d3273a33648ef93a50726164c38684e10d6603842a29187011202bc297860b1e3e1e7c7c6863f0dab00741f540af83f2309405781a90daa19a2612d0e90cd61b5631e8e50815f19840ce86a108da077a044cc5b030a464c2f88c4f0ee200bc12e8089015e1b543828c250efe33e29cfc25d189d4e7607b91dfa74a034c2c9870d03f203f48ef84e10b264e7c35985b5189a4e728efc6910d6616d430c91df0cd14e962c993a38d664e862b785b4a73f1acc3cf86a10c7e3d9a9cec0a30ee14e6e2f186bca73311ac02b83c2a72f182c23a44438886128a9cac36122294e4e35c84eca7230ef4960938f8a9a1a829c6c20304f54e2e7d2827a877f4224177414188b20504228405380a60efa9c4c1f11e014e1e5ef8410a70b2a5455c8351159d4e0e9c18afb06aa2c4a9c1c34d06b62d5a9c0c39708a14dfe2c4902aa6fb162482f537b80fe0124027841697bf0f0c029870c95232a445ef8aa0a6f3013c03f537786a21aa48e1911aa6eb15ec1f253738be24dc62668670a6df1a4c34385b4a6db15942b580bea41f04ec63b8f2523ba483a9b5c5ff0ce14da62f886bca6cf15a42b180bea6cb) (ReplayFast.packedGroup 6 0xbaa2f4d0ab034d171e71a825d1b1d1716360821c8b870e643d483fd07f63672276c42715a5136626f84e1078e076a268c42d14e111de202845d16d510f607e910c886711748b74431884e4f1a207c6a9275a417a205c60b08dd0eee2fa85e50a3d085623d8481024e119a0edc545077906de10a81b7089a076a0dbc40b036e10c47bf83ba83b74e4c0ed440d897e40fa205c1db09761d8a0edc1b709b213542698b8b09ae2e1c0ed8a09042a182c21b85f91f3e2c5c4d18117184d0eee5ff8c9c82ff05fc5cd41db836e136426a84d31716130c0ed422d82623d820edc763081e136426981b711a2233c26b8b8709aa2e2c0ed8f1d007630fc1f183b727a9076e26c84d3036e13545c58177081e234446784d7170e06a45fc81f9221a3f3c9ea8c3e837b2d6432a41b7837a085429981b70d12103422083bb08161a1c116876309163e7c61f860103b508b621981bd836e1a242069265081610f422083bb045a1a2c34384d3086e2d440de440d89ae134c1dd840f11b2236c205822d036e11dc87283df0a3e23e45ce86b3036e11dc2058687042a103433c8c38881b085423b840b0cfe103223bc40f09ae0eec26988d911b6102c11681b70d161a1c10a844d089206f41ef851f16ee0eec0db868b09ae134c1d98417079e034c2b291d0881f17d410a440d89a60eec5a584d7141e27fc5cf440b836e102c26a84d709a61ae45cb440b877606dc34584d509a64e945bd43bb8d7206da116c5e50429076e2698c271402266c08b8b0e837b1044599870c836f085427681b7037a171c2e181db24560ec45768b5f08e5076e10a81bd0b8e06dc268860f081624aa0dec1db086608540ed852f1eba14242818501077606f40db84ed09a2134c2458493092224ac1168b33076210345c0869b08da130c300842b03be309c5008b0f124607f408b899a83b706dc1dd840f09da134426981db086e24ac1d888be881f0e5c1ca839324a5076e5d3843d16ea4f5428f83df0e1a076c23b86a0877706f40db84ed042a13542698449077624aa0dec1b709da135426981bd077606dc10a867912550eee1d88b7a837b06dc0de843721c106f60db84ed037a073c20790ef077506f61ef81b7042a1d340de86910d26171420b83b1081a003c28483a30ed910361ca82150a3e14cc3b641bd836e06f41d88417086e4d020dec4d1042a06dc0de874d07be0e54206851f0a661d8a206c00f0a120e8c3b141bd8b8e127c0e681d119ea4ed20dbc4ed042a135426b84d3172e236c46c81b7037a2e7c2f4863f0bf62e9c87183df0a3e24c426984d709da236c46c8215037a2e7c2fd85e909aa2e5c0db863f174e438c1ef851f09a2073c0ed840d093e318c7f6893388960f3a0dec4ed09ae134c0db84d5172e08540de90e1089610c20dec4ed09a6135c0db81bd12662e7447c88d911b613545cb821509a20f7c2058763175a14cc9da851e9267134c26b8b9d085624cc06984d5172e085420b86930ec633c422584b91872283a47cc4d309ae166c2158b7712660ecc8c541bd836e13b426984d711b2236c26a8b97042a164c47c81bd141e499c0bb87b9171206a410a859311f206dc3b18f5d0aca3c725c4c59309a6135c0e389319262105a3dcd3d50a3e0f7c25041bd836e13b426984d7037a1ee44ffd17b0972321a498c3b316ed1ee626984d7042a13b426a8b97036e19fe89f867988961d8a0dbc4ed09a6135c26a8b970982130c5cf8a0f036e06f61af8ad8836f085427684d309ae13545cb84c10986283c5cf844d094a175c33f81bd036e19e432b87b90dea2e240c944ed89da27fc25d8a07126127fe5c780e109da129478c8fe5038a071c2d784bb140e27fa5c7c4ed042a135422484bb125640a41d8892097130ff464e4b7f8302192c1984b598f761cf478041978602065a49ac545230d24a63058f5091f314bc2da44778d2211a459943bb83b6075426886a108ee0e4c1dd840d0762134c45f843327a911de23b849508211d8e3b18cf091bb24142158a828edb13443b18bad0d421244678476387f632723a6c59b0776105a307d3b50b8e170c0eb847288670854299843199820fbc64e422d8d2e2d644954215845a10c42198215086208b434484bb2206071427744418d161a249ce443d8a1a14441dd8b74842b10c411684d909ae085425d84ed09de1aec1008b89085624a210ac43d086208b410a84bb140e4ab4276903f09de439435d81c3038e08041ef8f65082e135c220842b16f22374829444189ae24d447c84b919e110f6218822d0d1610ce25d84ec886310cc2188454886710c45bf822d042a135c2698397086610dc46c843d174e1044245845888670e5c2188b7f0c1e08b43b6821509ae134c1d883b311b210f45d3851f07be1c340e381d501a6110464c83cb14ee3ff45e483ef178510c65bf860f045a085426b84d3072210c421983b1076a236421f843d073e00945d383e101ae1c32219c39109ae134c21b88d9087e10f41cf8447174e437c20b83e1196510c65bf860f0eda33ec26c84d70e9a10cc1e3843117a6335c8c48cac8863135c2698b7f0c1e1db467d874d08660f1c26c8b8f0ec610c45e78ca900860eac3a7876f08fa051460e4b8f89ae134c3b0847a8e9b136426b83c9079a43ac6588cdd08621d8c3a683a91e8e14dc8288c408883135c26987d11266)))) (q (q (q (ReplayFast.packedGroup 6 0x22447f790b6897f12fc0fd84c7116d12fe3e481fb116e1d5c4558fff097e229c457841f1979194e2168423116616ae7ff88a6897f0e547ff8ed3114d07ee0fd88b307220e4c451856f079d104678683ae83f707ec4578ecf094a104425f84bd10b2162c35390a30b561e743c786530bae3f42767c1fb115e410c403907d115612a42088ee5097f0e4c1ca84211fa5104625e88590b161f240f9842d200507ee82188070992410c40384bf115612b40fd8393072a13cc34584111d9e229c77284051db5428e1ca83970c6e4342821c185179d3ffe1c98395210d3f4e96588a69f27108480144bd897a2f3e00f839100220e5405e8e22897b12f413e8bcf116610644538395072e3e4c83588ab072a4a6a7c9c83f116e22cc352858911220d2420e89971f261e74455878f20fa12948a94bcf897a0e5492688ab0832229c13e929b11652f265e78bc89a530acc6944fc188f23c3c4654f0588f23fda6cac185099d364e11e90f098ff3f04976477b87224e023abc395072e31fa25ec419114e12f44488397072a41ac45583db0f92107c85186f31b2512f66ca88af0f921064453841f097a32f445b46f3803e004405c44bd8de6365445787c90832229c20f84bd003e00448418807016e02a425c8d968de7365445787c9098e22dc37981e50992201a379c4a50832229c20f80c50eae201c05486f31ffd1d5e2528419114e107c25f88ab07b63f4c3bd87571e0a20fa7ffc0a9069536566ca88ab20863ffc35384c1116d3ffe3e48419114e107c82184a503e6437c7ff83aea1bf1f24851c0ab107d365620c88a707b61f2400f8011072a20fc05c80ab1b29410e20c88a70f92107c00f8011072a3b4c455907d100e02dc9234fff8f0e1b6c85741b5894e06d265ec7c9003e00441ca900b197a201c05b88ab01524b8225fc4bf20f93c3e3059264897b12f497688a289e31ad427844bd91661f2420c88a7084a031402e8fc1214622dc25e88ab1e1e22bc805880703ca0f6c0758fff20853c3e0f980eb0db61e1c7c784a50be24ab225ec395072e493431f88070936129425e88af01523c3a851c8b30832428c45344198b3e1062851c05d21464d8c45750d1912218d485bd06b1155428e062842503e603ac36d87871f1e091c66d84a5115641f4403441987260e5406e8418a14307340e281aa9c87096c72150878b26104283ec17721d941ce8579073212d415e0fb81aa8bf70a542fd50538ade303a81fc30d1f7540b62139002836306c4168500583ee445a7fec35706893fce1a292bd22e93a1e74382b91d553fb618592489fcf10845324fcf894e28f22a6c54d0c16461a24ac49508ad29162c9935285ef0c0417b8a4497eb12dc5fa8357247e1cd27a8c393076e46944944cdf8a5a337a6eec617254936ce6ee82b51b653b66306913c9d8f1ac43174e93882a19fa72dc427085610744964b65922a43f45714b6193262d845b24db594e6108c5414daf87ce388a6c7cc23022304447924cfb8576326267ac60b258933c634b868b0c5d339e2f185ef0a3d337e01a919c81ab0dfc06a809d03bd337609a847299af23646cf4cc18c1a0bba659c48b099d32c6267848b08a932b694184ce9953107c5384c9d81a603341f44c998a5a467a643c59325a124de305862e9267034c9e949298c1611ca3bbc1e909560eba2d2c5471889121e20e85a4881309f458291af1606109c13e8b0500f225c449991af1606102435581ef09d61e1c3c88937146a1ddc243855521d6401457e448784fa2c1403c8971126646bc5818409126e121c51a47778796121e11d8ee0881307bc355860d08f22bfc09d847318ee4374494842f074a0f2c5808afd26d210842c48b07226612a431a878108121ddc0dd8486926f09f458291af160624cc111807912e201746438937084e07bc35584eb1fee1e040df81270eb22bfc4948afd18ee16248514c8784fa2c148d78b03084e3a02499c07912e228d402e827d160a2bbc7db8f031ff60c4417e81250a9e16748d78b030d5624cc7fb842123162bf2499d1af160601e44b884790c5a2bfc499846e99070eec9d44c45825e4842620cff30235309e511890f00c2257a611c617236930761d8918a97ff05348d04235808208d233fc67f0c7508d611a918c97f715ec24883ea97cb15a49d74bdd813e15fc12a4bd980260f9a5e9c49126e92f3e15a82c1058636ba5e4cbc905660afc72d4bc99b920ac46da4bc38c1a415a5d7c33d20590d2e0b5834b0325096612880d704b12eb60c48344973f06341a2d173257a0d144f24b9d889a0b3a5cdc5f905992e5e02293b4971f17341554b8b884a40aa3aec0ad182106d61ed863902de3f4c244877b036a1d742034b8988b2320c22a4b878b72040c7f3422984e608a25bac321055503b60fc81aa81cf039c0da80ec9347109c7e640c9819226bc20e89a28193106c0644b5f8d5205b42588c1096b3129c1ed8489875e42dc2444b518c8a49ba599c227044a142c8434aed885a4be47c74a0f84a2025c95849ff8c1a18ba057c6ab015e10b485049318a16144c154927c82a7054c0f690d092573a4c75448f987fe363a46ccec707fa3ba245fc25b1b011db613d82808ec70fcc76e474d9dc6366c1f98ed88d8308149c6467f9e4a3c0a33ccc7723ba486a307c37f0d761654350460186fa04cc90f85fb8c1a) (ReplayFast.packedGroup 6 0x40ca46bc33720ad2346102932d01464184465c337035523063e281b504fa08143e688c1107923163e687c5036a09f43e1820511834ef499647d1896640823e6c7c5036a09f43e988c10fa209f43ef841b0f9923063e287df08521f4c20f88ce917b4ecc1b448b78d524ec2448c6b30b691a7635b93a0836b1f4c3e288b7036a224434e8205277a4cb4425469d8fa61f1445b81b51122239c3ef88cf0b120cdc28b801d07d222b434e82f120bd224619b828901a21b042c1889101ee22ea448c205265a213c448883c916f1f4c3e287df116e234c20d88e6916f1f4c3e287df1a7906d600887c510ae145c3ef801d07d21f4c28d850904061444102800f0512034436086970b0622dc85c80f71c464cb41d183c9108a213c41e884b107601e470786ad109a06d488f8848916f145c3e287df003a0fa414488b71177080c99d469d84064ccc34e88b781ee22ce62d8e228d3b22cc1018df504061a72459c2030aaa08ec6fa48a9915a1fa423c88a8915f37f41198e8e91574bdc80991c6914f081c1028cae90cf07d47c94865909a4d2a431c8630ffe0cf441d486386760d4c4014861840a440242fc207040608140e681cf077d20d610382050386071c41a833490b720f445a8349111d215e1038205065a0cbc0e788358d261b023e9c7c50406081441a87d290a735cc1188d008fa7214c3ef87d290ab08bc71447d3a77a081481b8a070fa621549968d990f8602a43ff4855883a10ac3e647d38fa6234c458884f11d6031420f909c90a7034455a86c0906b165413d81c709e9205e18290088fbf03742cf86c08f8b0a043ef87c5114d1f7e3e2881710a6215c98593bd034a452c4329021102e4c2c0d293bd2296219400e85170966129c433886301120fa492647c58022205c42988570a36142428b85110f8a4c2c9de81a5210621940fa841b10be24cc044868310ce1bcc259888310a91f163e28865219609fa3e2c835040a10a420d87c510b6217c66c903507621f7c43084792621229e41a88a3840a4cb244bc589112307d4815485da6164c3240bc27f0406214c41a8e07040a4c3407b8d4b0462205a429c83510ae0cec1aa834d10aa219c42e8852910f15bc7ae48838c6e420243cc42710e312d481046a58d4a1952379c1810de52176103820506c63f7242cc201207119762cc827a8cb7197433a865a908700449b38f98907f17c426693c0853b0a7419a480d802203dc9b048098a5a261a403c0110be21a4462786bc8fe70cc4196857d23f912fe0fa84210b1212fa3f8c0110d6e15bc59447ef802201e481a83d71eae025401d8f088fdb09b4140455d8a76149c119855c8f9f18242a947cb8066040c7cb838a8f9300e403f479d8d52470c1c147818022191432493be8ef70dc4196477983d2079c0f2891a8de7081c102864b0669146625b86588a1f0374069827e897f1ab48e644bd83da33e43f944198d6e4642052c6af01490e5e35892f2850b1adc14242ed8c1a0bb21cac16d095e0d4c3ae439383da4bf21c8c41b097d07ee35383551fc63f2c87d40a5814a4b7200fc359244900661b090ac8023004400f8391072a00647969120816f0bd494540238b122e2a008c77b1e1e008c00880b7072e11e43f640b7816e00444608393016e00443ce81fb0f9212f47ff92d6872700443ce80a3094a0e5c46287c908321f2c0fd84bd07260e5421092cb117512f625290210f5e20243f888068833269c7c7885d0f0e106436d90af11750e5e05b88c10023146463f80b7097a1bcc05b8f0f00461e7400f8011017a0e5c26183db0a1d1bce4688fc10fdd14663bc86f30f3902de264879d003e00448d780b68a0f0d5c5af402383f6008c5e78519094a1f242618fd110f2175c2834519899a2f3a011d36311b61f2443c879d094a1464011878110520a9c44387cf06720d3c44b910b101920a61868ed88f03236c43c80a3094a23841a887cf110e1fc4406878111791fc60d0903e8f9f1fc445e478186ae1e0497688cb00f244243e74823839a0582403c87105e6220a3fbc4210b12474a3f8c78111964bb403c87cf1052108c17c92308f9317e47e8439787260e541cb8ed708ba3b2a3cec391072a388a3c0c393072a1e0496587ce8f033e2c7ff88de8ef301e497645158d520e0a287c7f708f22392283c5190a0e145428787f111ae238431a93768eb7029c608475983a61a823abc60d05d1199e0ba832c8a3b3ff47f940198eae4bb433388830a3a1d643ad850725da143c2b887591046006418787ed00c21f2c13e885d043238623adc75b10461dde1188e168eb708f44114759a5da208c3ad81b28ccf4bb441186670eb21d6c11d8d628eb70e546aa83931aa24bb4283850f0ae23ffc97f8d588eb31d5c1858d388ccf1d5c1858019a5da199c4118393072a39f473c81570032106479e88ba8ccf08e4411445188aa199c2284757a5da21c4411820910851b5e15e8c988ca71a44343862a8b571ac4978421f8a7e087a263c6910cd512fe25390a683f712fc0fd84bd87260e5496541fb83f622dc25e88ab09821d5a25ec4c7254e229c45781fb116e12f442c84a707b63fbc853875b0eb222443bc87810b56201c7d3824126c916ae3c586750eed131e0fd88b7217e12fe25e82850b5612fc45787c90ca607cc25e8859072a0e5c41f80ab211641cc36b82430eb2)) (q (ReplayFast.packedGroup 6 0x96c71d44d5899a06b218cc0d30e190b5644e8427113509ae45884271159083e1038203024a049c40d8c23104d02d605a8805041e02d428c87fe841f081c10281c31fba218a05ac20f038602d480788cc816b09ac103820503863f7400e800f0f861f1c05a865884d709ac0708207040a070c7ee801d001e02d416a930d10750b563c5831904d6083c3e6816d09aa008c0f280c303860de427886c703821eec399871d0e5e20e49c483811eaa19dc16a879a89e3081c10187d51072308c423812709e11f5609284f189e21f6a3c5c20f0faa070c10382051fba1e2c44c47d586321f3410781c30f1621223e6c1e50046030c053910e8f77008c0618379040e080c363873307020bc43ab478b8d6a424218cc0e1040e08140e18fdd111e007400780b50cb220f2135c26b067a0d1c41e426b840e08140e18fdd10c6223a132d1111ef209aa107c7bb041e081c10281c31fba218c41e420f8f76212c3ff81e9040e08140e18fdd107605ac107820307ba09946f783190ffe070c0118203107a444439d87330e621c6463e8845119a24cc1ec878b109212d42608e028f1712ac3c54265907a205488882650e751eee1078519040e08140e18fdd0046090c4018353111d199e0178267856a16ec8b3420f841e081c10281c31fba008c1318203107a212c40a827f0502218c3578de309ae205c10c87331a4220e438c8c23212e099c66c8844841f081c10281c31fba199c4478863041e081410381c31fba1ec440e46678cce0d1c102930b015a35e23d8c2050ff1199e333881100462314103820503863f7401185090406144440288632222408c6258de30e66203c38c863f0ffa425c1178233102e202c7108e311a4233641e591a28ccf007400780b50fba081499c4659840a0d1c986420f801e007405a8207040a070c7ee88632619070e0e18667041e1466102885c8387008c10781c30486199c1028e32838714640e187b1095a12cc44c840d1135146610781c30a32199c103801d040608149868e591c0e3ad49de8f2d1b8e03846a582b3101221ac5ce8e988a33199c1078023040a090c71941c38cce1ec410382050de60cb441581750f9a070c44488b7100112c6258907e83871f343d886a9040e081419681c3065e1a1c31981750de6199c28c90810cb2079c3dd87fd0e7a0be428a45198d52129427984d70e6a1e3c28c880f0952204228cc6590a3212c447147cd9056220433382031c0e008c10c881e8ccf1ec41078207040a0d541af885b0cce20123d8c20f040e081445a87b106760d4c44f866710251ec63d887d5041e008c10288330f9a0864446882b113e090c3fcc8171a4203dc98647cd8406381a3d8c02304c6476a32bd301115a07bc3f443dd8046098c13f437582ee130c819420f841e0f7401182630ffe09fc011826325420a02107c8c10046098c28d85090a2e144441e8851102a20ec42586a9067e07d488887370e661bb438c88cd04fe083c63e884519b20dd41d8928e86eb080c13386571a25099e00880170a220f0c28d85090a2e080c1e5807910c9083e07087190046081c00b82030a22081410c88391846083c40b9097046634844228e3117823362107c011040e080c01182191072308c42584d30a36142428b851104ce0dd430182ef05d2048c09782f106161f6c426883702aa083c3d844118852104232bc2032189135e10382031e020e0c88881ed05e220b43e687f887bb23040c28cc910a2195c103883d1076212c3548ce50c6e05ac25b873b0e661cd437a872b0f1e0f7426b8f068caf214446081851992008c1318207107a20ec3548ce50c6e1cec39987350dea1cac3c78f07119a09fc8a584a51fc2135e32b82b70bae0b3c41b426580460de410382030432099441c8c231786211c3ed84d721e9233601188c584c60a02460c851040e081419681750ffe23041ab883c9183081c102832d02ea1bcc41e88490ffe22de25881e720fd215e0118203040a4c347038e3301ee090c6a58231103920ae1038203040a0cbc19686912465205e10182050462378a3eec20526191f3617c8fd911151f162fc8c0e8dbf0c2c123c20704061d5a0dac5f10c59030635585890dbe42ba011c7c5018206d401182470f9a108c3e042478fbe09f441284211061008e0da80c10f8a008c3e0827d01a21b0440a881f1062160c34981f5048e207419d902a848f1bcc42b88a710560cdc3fe84ab2041008e01180c1103d008e01187c50182091c0da47d381c20a22123c7cd018a1abc10288150676205c830402381821f14011833710ae2072011c7c5018206d401187cd018a1abc1038203040a4444830873b01461e243e98595103a09ec37981cf10564ecc12388328fa70814996884e8f9b1f7c412402383e61f7c10387cd2042008c44986f3119a12ac254880b221623523e6c7df066e215c449883b04be3e420dac0c10fa620b2060c7d30f8a081c1018205036a165413d80c1039e07543e688c50fba212c45681f111821b6c39c88b711d24ecc44d833b07020bc417c82e71115230610280e9102f028c99647dd918a1f3410182050f8a06d42ca827b018207cc46086af0fba1ebc1d78d150f0e017480d47dd84fa081400e800f0fba02d499684b50ffd1f762528203040a165413d86af0182205c0e381cf0a36142428b851111a21f7446b90610146) (ReplayFast.packedGroup 6 0x1f561028207016a008c131827f0502070c1b483712766074c320837b22ee02d4011826304fe0a040e183710f9b1acc2da87c78d2e4da23ced17d08b1115e24b84568487090c3e082470046080c3f282091bfa086443446578956267a173c02304c6081c1018511040a0b9a121c02304c609fc0118263003a003c1218281038602f2277c20324e5090e011826309de090c865828089df005c00784ef10c2020432b851b840a215428d46578046098c05a82cb20a60a0228dc203040a135a277c203040a4cd226bcded04ba35da121c02304c60a0412180b5066e008c00b8511040a195c98886df115213bc10c82f907021cdc399856f0e4a1c641e1912f18fa336446442438046098c05a82030f8e135c121879d0f9a0bc4140827f0386432c12e87d70fce364c28d83631136225423c87d48a371f1c3ce87cd0046098c05a827f0502432c0e182cb0a3600841b786f3088a133c22947e78046098c13f820301ee2ce23cec0170406003c3ce87c18046098c3e0827e8fcb1f9c3f2830310d11f9e17e82f50fc113be3f2888508f2222a26bc017001e1fa403d80f709de135c3e0c02304c61f9c0e1828089df003c00b87e900f613bc25287c70046098c102828121961fac10c82331c7a1b7c3e088a88fd7080c1028dec89df1fa407d80f70046098c101820509de1fac14081c30fea379c6f28d711b4213940c588108feb008c1028219046636ac6bf86df031620023f5c203040a39041198de88fd3080c102932912d91f9e008802304c602d4140851b040e1424101831106d20dc4306927f05de076431847d7816a0cdc3f387d70fd20d8c37981e70ff612c43fa47dd83da4d1a3eac0b5066e22543f3888f024e41bc8d786af11351f1e103820318461f1c18887cd801e005c101879c8f8f080c00b800f0f8e1e7668d879d00f51f1e0118263016a0b2c607828085cf0b9c93e81cd0d220cd23e0c0b5066e222c44287e508f23f2226ac0230406086417c8dfc85ab01e48be426b8bf211620e1c1c304d6135416a8017001e02043e0856f0d6e02d42da8693248a0b2c3c547c1801e005c040856f0f3b03dc26b4759890a0daa18ac56f0c1646c216ac4d501ee13541358209062a0b5426b431580f20c3c43742d583f2058418a84d500f207e40e182d5016a081c28881cd026206a48c38cd90eb22e6c1b54759894a02d419b8361114e21bc31986530bae228492a82ff0f39135e101820509ae08ec1178d7504ba37aa26bc203040a135c12e8de10466389a26bcd73046636120e8c1d10eb1135626a81c304061adc26b85b51a361a4c187878a8f7f3a7c7b044d789aa0b542b784d68f77081c1018cc089ab13542b78203167113561018b3905aa070c26a83148cef141433b451586aa14523d8cc43172d1e6e31f92e28a3309c428c478b997602d214ec179053917ee18585fa8e5f04345ba460f825a4f2a221c4db0c1d05ee0bd84428e5b181c9cd471d8d5e2da238dc093064906de0db8cce81b30044131802301b11c5e35487be8cef143485846758d4e435232cd3312315065e0f681968a3315e4797419186ba064228bc589246d13c62598c3a80b7036c02d44d583f202d426a81a5118e1fac25984eb9dde35a40a28dde89af07e405a8509001e0e8c26a81a502c6188c22c44d58a12003c1d1851701fa32749ad43919d3e057a18acf4f072209ac0fc81c3016a008c47488ad09aa1cdc399870f0e32135c4678315212d135e2aa8023002e080c0078cd91d920f2c02e80811786222c10c82f9047d0e4613581c3016a028c0d2914b11d20e4438b8739115a135605a83370d52135a1c8c0b5066e008c13083158412090c43d836111350b5616a801d1e5a22ea16ac8a304d709ac7a7884a84d702d419b826b05aa444441e42d58046081c1018c231072086428d85090a2e1444399871918fa21142c98c1d251d09ae13580b5066e008c4238839043204a4302883d22220be4914873684d720f427181c305aa02d419b8fc9096621420e1c0b5066e008c0e183dd099602241358243107a212c42281f522221abc2c680cb0e7609943c4821910720b5420d84ea85ab004410382031846146c28485170a222f0c426426b87ba02242658207221602d419b80230406223c44d889303ea16340658265043221fc611889504d63d7c23c8bc30fcd09ae103910b0112132c27841c38046098c13f8207221602d41b383370046132c04481c304d60b5441e911310890b5605a84cb01120d9c10481c284d702d419b8023113622b446782ff212e1c6c38c872d0e66135c1c08675209d070e05a8337004621ec436911310e502d6011826304d60b5418a8243016a1ec413f40b5816a070c805882d0722008c16a8315048608141358e2b08361f0446680b503860224412439180460b5418a8243040a09ac2148e2a862b070c05a88cd062a02241ee4315838602d428b801d07d2493416a8023108a21241c8900b10950b561ee8207040a070c7ee826b10ae20ea135c0b5040e08140e18fdd07ba0c5480584d504d60cec16a808909e109ae1ee80b503860c54805826b115a022420d88a489e3226c20d889289ab02d40e183152016212c1ee84270836213c0448844862b13c4103820503863f7441d84d5062a397a26ac0b50386135427882050406379400e8f2d1a4608c440a44f1840a))) (q (q (ReplayFast.packedGroup 6 0x30121bbc6230066137c585891f06ee0c2c13e84fb1f563d8c624470387fe136c4cd806508461ef2370c8e903ba076426d84df0396329c37088e90e06323426e84e11efe0fbc652470391d214c478e8ca703ba076426d84df03961b865f880fd01c6248c48f847902be23c223fc1cb03b230345dd81dd03a611fc46a8c7a88ff00ac019847f18de1b8436786e50e06469c63c470387fe111c67946e180560ffc67981dd03b2072c0e9899f1866010c03280e118f631d48e7844708ba31e223fc03307fe33cc2968ff118f211244d68c8108fe314a29fc02b0462450227ec03319ee011455a86e088ff14a43814433829a235a1d4c033178a3d8c5f0424589be13745db91bd17a100ce01983a90e862dac12284d908a909163a18c15058632da019c743119a2e2c5b4824500661d0c67b843317c20b0c5d94033848a2da447083a9171611743a18033119214fc23f8405075600fc02184fc88ff00cc26e84e108fe0b0c6028c1717b2460a23fc74309ba138423f8bd9198914fe5af8c1a89fb460c471447f8e8600cc27e8c6b17c23124219918319ed09163a7876f16d223ac5c58743119209146168be1028a11fa122cb0100660ab4161852b0b722ecc12291bf18090916021802b0ea61c1c364874b071a14fc11886fb043a08442b98263048a492c60348eb971623aa5b4cb6918412e2e1d4874316d62dd662d845496d71d0c8f24b5f8e862d7a5b4c743058633ba5afc2c319a92ad679f899e8e871d0c063c0c7193d1d0e55a804519ee149c614803107161d0c594c6c30ab92c065808c88818f0ffc0634b01857e30a255ac6230065267e0158041046201a21d4c3ff19e610bc22488cc806700cc4cf83a919011f2e00d825687530b0c606403380661a3434c862e8067267c26e84df09fa314c8de8c79181a074c0ee81d9039631ec08183ff19e61a64270844d227a31bc01987cb223231c422e912b0e821d1435f86fd0ede0e3c23d84fb0752106c63a47cb8a5a0ffc67984db09ba23546ca87ca934f092c199499f857630a24c3cb01160612a45834703856e3fa2362d20d0e05170622e88e10d8a17024b6c96d06060bfc4c5496d929a0c0452b48d783ba07640e581d311ad246e2a3857091d707640e5815e91d3137c27081da91cb00cc62048e397aa2ed45e888e188ba3d1a46fca9b153a12a455048cd89ba137c46491bd119a307a46dc4df09ba319c8de8ce091af31ec5ea8143184123560a281471775234610b91fe8b1b00c469242658196163413248cf802601fa466c2c319c523264648c2d056a302a464c2c3056631aa463c1d909b6072c270814502be0322462c041008630ba460c5b90b7632544d68c5887ff0ffc66183f119a10ffe26e84e11efe30041ff8cd0892b12cc3d744918922125245dc4a7086122de34b868b0b36165c45ac5f70c5522c620e937c915b002c009809b00f6056c9a848a9806e435a453c079173117de2fb85e70a3522966ee88a3a3ba31da44fc89f0ade22865b584791329227e2b78b6e810b067c042489d8302192c892833117ba06bc835489b8c660cd244cc0a7220d1f4621487d0912b182c315482383ee208c819414182ee0502449c6b90e1a071c78c488f98460f12446c00f1029222e007882c911302a428348878a3e057a442c05717d522062b685670a3521fe0548f6c90e717c4358879a90df12cc218486d814e4182435c825035121a634386930f0216d206dc0db004921961a9902090c7109c9174861816643a242ec1f7039a069c42dc0b10166147a42bc6a906aa489a42ac4372206130478d4851a3ba105487f484d884a484a424c53100760f1c1d140018002001408e48458ad21e044138182907b1a5c34586288ac312ec27981c52205157e259902c89ef158427b855e8a9315249c7483b85fe48ba008c01119cd20e60088be49057004464143bb80220eea341c0110d051ee600887b8904f00449ea43e380220f8a2a1c0110a8505fe008817e8bd300442f44825802242aa40ec011189d205e0089366902700449d74811802241b2407c0112789202e008936c900b00449df480380222132400c01125c91fee00892708ff300445d347f5802249fa2dfc0110b7d1fae00891488fd3004489b4173802205ca3f3c01122711f960088e248faf00447ed47b780221eda3e1c0111f191f060088f7a817f004405f46df80223c2a28fc0111e1104e60088138804b0044012451b8022147a277c1270d5e3c12246c5cf091a111226ac0111e3e15f41dd4267889611ba0e1c03104cd003e011826304fe003c12181c305f220f2173c60b0bf218aa0e1c2430a360b9c26a800f016a0cdc0118263050220f40e187c10ffe04640f383810e6e1ccc3928719225e31f44238845183a210226ac0b5066e0d841b186f30ffe214442488b710790b9e007851b048602d419b802304c620dc17a828104fe20f40e187ff03ce0e0439b87330e4a1c6405b8c7d108e211466c83b11081003e28d8243040e005c101800f10721b7c41b84d505ce3f643ed8303119a13bc3e1807b00c2344228dc51b0046086436fc2430dbe20e23eac6b7110d1f0605a81c306dd146e01182190486081c101883909aa1d5a277c1c306d202d226ac30d0f81090e27784d5061e090a277c3dd0a3603dc27744d58412090c10382030faa3f6443484d510d9) (ReplayFast.packedGroup 6 0x85c62181df0dbe155a5eac5f317a31ac43354bcf8456209436f81de979728dc1ad8a6e978f20940764bc58d5e065a5e0c6910d0e18a25d3cbc1174e27c25e0c35506a628120d0c1a10336077a5dfd09b06a60d544e04bbb827a077a5dbc2c319311d960fb8764976b39cc1618db6935b26b47554bb390260ea25d5c5cd0a352e9e1af8b56973b056c0ac85dc9737056c0ac81de9733010429d91aa972f20940ef4b8f81f203c40ef4b8b817e19a25c3c5f923752dbe0b283ba96d7209c1f64b698a3e3cc258acb15121d2d7e0bf849e969f04641d44b23821204f2328c6511dd52c56562842315952c06295803123712ad634d868f0c55283e1dd81dc935b0b0c6e049a988fe0a9a4d3c31f055526966698c5d038630624d0c1a906dd211600a80170026158c422499f96462c842108b148ccf3ac46c48e551c5a199a4cacd9104ba38da4c5c5b125090fb62bd83ec92eb457c27e488585f20864442491f904e1282478c827046923ae1bd8781048923a61b58e4691c7097c6cd48e19b660b0c1598e66855f238415d82af1b6123866dc82b31c91236e15982bb1c95235e5888b0908422c3a46ac9e7261923460be88cd82f20092236c46d219923260998112918f1f9c07e48c586fa04bc0ef48c1996a0cba456c1f908b922a60fe80d103bd22862fc82d0910b08fc9af8f5a9087462c9bd47c394da23fc535918b1fcd1ef62a1925e8f670c247d947ad8fca1d9e06c827a8ea3015402881de8e9f0ff474c474b864e077a230c52d08c11d0e86c912a89db107427645298a523fd23a0cc8b056a315221ac2f308691c0e04d81de8dfb0b0c5f446e587d20f9c2bd849e8dc3185c09d920f1b1e00943f3817d03bd00ce01988848d9b00cc45445498066152235fc0331159135601984d48d4300cc421469980664eea06ac03301a91a5601990048d1b00cc507463180662e3a300c0330c01177e0198baa8bbb00cc95b45cb8066172a2e6c033276916e601993908aaf00cc77b44fd8066401a27cc033278513860198bbe89bf00cc5eb44dd8066318a26dc0331f311366019863088ff00cc2e6445f80661d4222ec033222d042e019810a887b00cc854443380663ea21ffc0331f690f0601987b2875700cc7c443a980661f0a1c7c0331e3d0a460198f52848b00cc35041df8066077a11ac0330b9644b20eec8130c55076601b91fa839700cc44283c082cb00cc2bc84d4823b0b2c1b84033806633441f78cc3006633441fe91f71801031e2e48c088067327c0198c5b0d1a031c8f1408d8a1a14142b840459e260eb2019c3ff19e60474019808d178900ce08e8bd5006609145f04033806a04740228bd500660ffc679844917a244ac3a486e905222eca046c44d023a2f540468be0823b0114178823503b2072c0b282390066136c26f84e1071e053464c83a9194604744d481dd13410ea602288c522850e3e11a8045047200ac178803319de14ac10987050dce10cc6108001228508d61ff8cf3089a011411c80331932325c1ff8cf30892011411c802b0066113464c8033192a08d460986cf0dca0a4211ac23517fe30d20e9ca9322c22a72022cced08fe074c02282458bae02345e2803508aa10bc12285bb07510236295803307fe33cc2238bb317a200c42dc810307560e3c22e8bc7240a136467b808d11a242521d5c03307fe33cc26d84dd0ece1bf437487a71e52177c0c289a4808b0ffc6798be1089a2f145f080331932188c67b88d10089047601983ff19e6111c2268ce3185a040c22e802b028a04748f386e30d9a267a0eec41b19a9074e23f81dd00661a5434681d30d320eac185845f0bae10f431384f90b6e16ec2dc856709fa051429f855718be30f410382c518062f2c4408015134e0aaa2abc4df09ba26b42228557186113f626f84dd23e9117e61483ab08be188c2b788c719a9117e3468699232910f634686990bae189c20c843d09b200cc29585dd0f561b4414480e108be30544638ca688bf00ac021874300c910f60198d0f005614ac27e43ab806610f4311856f00560eac67e852b08be230427ec5dd0f5a1c1c1098231206230d222fc62319fa00ac0198f630b7616e446d43ab8aaa13641d58cd5118e30b21d5c3ff19e60eac2dc8447198e231c60f43ab8a5600ac01983ff19e607640e585dd0f4e1eac35f86e70da21dcc0af83ab23da00cc1ff84db09c20514000897512f225ec22f8064875700cc1d58145170d0eae01984df182a306c021845d075611ec2108b1c887b1a3434c86271852051427e4377805642520eec03303b21a340e5869903ba189c2fc815f0e8225ca0eec47f03ba072c1bb80a3087a03f401984db0dc22c3c491830f1336018453546e180660ffc26f87af15f60c3c27dcb4f08f2262a21ec0a30066077426d84df0396038c07e8923123e245c23c830f11e10dde23f84fb0dc2077426d81cb09c20ddc3a584050e0610f23a5cbf3189a3242381c4dd09c231347bf8c8e89f700cc26d84df09c22c245b7830f11410dde016912b0e921b4c370804306ee13ec3818743828a30a23a0c03309b6137c5858479161d1c0e2708703132913ee09f87d300c90dde016912b0e921b4c23f86e1008607640e5837702be136c26f84e10e06227a1bbc02d22561d0435f8033193208c402184db028a01841bb8479161e248c185827d1f56)) (q (ReplayFast.packedGroup 6 0x11b611e914c863b4144026822505c2142c0ef809d07d109465ee8f70813316c404c8251012a0c74424827d23ba15a42b1856f0146038407b8243108a11b41be837b1886326c031823110123194523828d149d11b604c85630ad209f418e91dd04a203dc2b7824308da15ec4138f6688db15bc35b84f909b60eac305846d24e63eb48658cb513023a2a422c9fb0af6209c1f545fd84b6352a128c56f0132313413e831d126609442fe809901f2211465f83ef193521162b78563077a182c85981cb09b621140cd8199125509462b790b300261adc95a82508bfb09f418e91dd0132038470980f71aba4cec020884919a63b0218ec56f013233346268cc90132227c18e85b10ade23542b1809519b215a41218b6b04fa1adc2fe49fb9a9e2f6c1c783ab1ada49cc36b8d3e91ab02642b78c4d0ade090c04c80f901e2227c666827d0ac627ec12d8cd12096002400988d5232e2f5a668c89f063a33442b78cd919c208c4532841b219629aa4fdc9fb1c69333644f8cd904fa15bc35b809922f2024c95a91fd01ee15f42fed0cb09f20eac7d592730bf9227e66c827d0ad2158c2b786b7013203847668ccd01ee16c46ae80430486227c04a8c4d16d63b0467784f9075614b499d8a471d0a295c1798f40913f15bc070809904fa3b3407b85b1113e339c07c8c4d199a038466a904b23d61d4244fcd5d0086333435b91fd0afa13e41c783ab1f563bac9398e850a56227a677c6b71f5616c427c4ce199c2384a676d31d1c7d339e71d825b1d5124ae495825b1c8638ec1fd8e3499c72c046ea4ce1a626382266accd126363b0499d8cd38a5a3e0a668d3231a9d235646a8e98991300ec05e4c7b86e20dbc616c2c518a5235646a825b13f70fbc71c48d587de3a8244fc2bd1e8113ee6f6825b1c0d137e07b8d26880b31ec2ee431d81ee0262129c981266d02662b7824311aa3a7c12985690ac616cc2d8827d063a27ec18e8cd10ade090c46a8f7704a615a42b185b101310c762b7856919a2137c129899511aa440499682431eee3a7c2b185b30b6209f48659311272e334c30e83ab185a322441381f902be227c27d840526120c740a28dce99a7334426f88d51d3e4e5c1299311219644042b78e291f5a08e465a4cd18ade090c46a8f7704a628347c38c890c1a18744c08e2889bf15bc12188d5207a3ddc74f82530ac642cc1de84df0c16322204cc61d075632245b581f9013203f24fdce291f5a27ea65dc57b0c99206e17d881a991315a42b185b30b6230b43508c7118d727bc98648d58ad215bc8be8cbb11aa446449982530ade090c2d885b319920eac2bd8c6b100923562b782430ad2094c2b185b30b62336462d8cbb0c3a30b47118cd1061e23546648173191243a2668d20316d633241224cbb98b6094c996827d0b8e415471483fd1aee35bc1178cfa8487090c4104b458a3e05824fdc98109f215ec308425384fa16c42d98bdd040a15a42b189fb0c3a30b4129857d048a22cc7bb49fb84fa16c42d98bdd126609442b485630ade32ec74f90cb1f5a4e5c4fd8fab13023a2c9398cb493f7081427c857d0c21094610285630ade09441de860b11d51d3e3a78d8c93df2d144f789e5069227ea452c617114a0a449074ccf9c5208e48804cc9a73e1dc2308c37d0a36184423f927c998f07f41c84cc59aee0fcc7064cc384723592471c8e31d5d330668283f31aad32f612f8d8699772f744594cb78136009265aca6b129a11e45334caf950a40945314ca786f60c7c1c783ab0599329604d87e897fb1164658836317f923561b488d4994704ac64fc63105990d165a28344891b123422a4c97844200924f7c33b06aa27ba5a2c35306be0d1c59e425184a60944285929e966b2d145ab834916693256359866a968b0d5419d8b449923173423f82ce991f0d341ac835b13f5011602291a8991b0aec15e8dd6991707540e38160991315a435b85630c3a0c3c1d48c8391d60daa640c09b22fd155e7cd8eff0aad31561b88c5506dd31fe26e857094b7252c23c8a5a98f707e40cc80b309be2f3a63cc6490c8a220263aca510c6e2a12638c56311d60ea41b74c6f866a191461045578a8e155a635c5cd0b961152633c29506dd23c6478824498c71a5c345862a822304447954c5f8a8a11d2616c37b048a0a446164c5d8c8a0cd2605cc0b0d193166409862698ab0b1419a49a9821226a2629c64b23e117762ee80bc989f163c1dd9286981b004c6064c4b80660f0a624c1f90351307e3308c1e98830dac14f88c0987b0dbc08c8368980f098c01181990166301a61dd24519e217dc1884c13982636ea61ac6b109f130ce184906298630ffc1154c2f85c60912616c6450a3507ee25481fa985311ac0ef42a185420cd4610c6490a35050e0a18d0d028e359260fc66504891856191819906dd184630a86110a35306e131802306fe0924191851f03bd02e601d80b8982b109c60a459d84c6008c2ce859918330eec9224c178af6091260ac429125d304e1598e4e9823186c3108244981b006c09e4c0b8646077a27dc4fb16a530262e8864c980f0dfc28f88a8967702d405f8bd488db015c23649f993f20d1c59d4c0583ee069a600c0a713e12ffe78a8e2297e72f545f8c691072d2fae05a86b3101619aa5f2c17524ed2f863068628828705340a18dda97b334bc97a8e6c97af) (q (ReplayFast.packedGroup 6 0x17bc3f841c999a6015486586b3004e223460c831102320b2c16293a3112215a430e8c71134a493c0e480271266336465d8ec9014632ac3b84cbb89be32ea670c4cd1849334e02a8367004e223460c831103f2009c446885b01ee05cc26681a898330df430686a10d7a1cb432f85ef0fae30d202ac05518320c3c1b84ca183322e3a60cc055004e2234187836b1832216e7b0885b1d3d30660fe80f302b21172478cab923de2b2a39fcacf157227342838ac880ab0154013888d194101560fc873f00aa334c178802718323134865903d141a06a492788f08e7f009c446873f1941335626183e68e7f07e4013888d0e7e028c0788199016202cc0d2877103be1b7c18882cb08b11cfe02a8f77141a30642d885690ac60eac39f8e2298331adc013888d0b6a163c2c88c1899431adc1b8836f05962914650405580aa316c669825122fa14cc35b862680ab01541b78cd32406009c4468a450d6e03dc66a4a458d6e16c430e88ea892329142da4055a196334c90180f301ee03ec1788027111a1adc66a85b10ad2188c30e88eb0ac60dac162805519b2493c248939717f223c6252933e8923493c4d288f108a9015635b8027223224d449980551252124465dcc9b0ee20ff44d24491848a172c2488cba99ab16d47ae8fea9147228c6114cd3804e22346664cd1813a0092666c6b70ade33262da8cc58b22313a660c6a90caa41ec88d4cbf85360a7c1884c93a752112c4944c6594de29ac25b89b89883080407e4c339be608cc7374bf784be096c6be49e3839a028436f49dd991e27741aa89e297b7027437f49bd894e12d44de4bd7868e2772273c4b309cd2eee195810d0555276e19d835313b52e66717825d1b152dae1be86df004a077c08682ee966b38b412f825b1af529ee86584ce93f702d403680730bd1265609287dc925701e41eb48d59f9a2972460c2a7197122fe4a78a5f05f6292244fca5b14bd1f1e53d895308f22a123b1c45908aa067424784ce8dff10cc5dd468d86e20dbc14a8c3289f729f425789be89cf12e44df44df80721bfa26bc0a1104a05f41b742658432099204cc81311d501161bd81de804f01142d18099004e09f48ee80f70d6e16d42c884e709be1a4c2c785fd016a038459c84d7177e44546278b3489af135c29384fa8bfb02d4008866a89bf026435b85b50b223d742a5804504a2009c2fe84df171e06645c386268bfb011404c827d0d6e16d427385910b1e3d742a58251004e1d8c04c86b70b6a16447ae854b008a03e407b8251004e1a340cc889f01321adc2da8045004e03dc07c854b1eba164434681990bf91d8e3e38763033222fa3b1c7630fea0daa45fc099004e09f412880450a961adc7ae85b50b1e164427387c7113f0dc43fac627059633c23e3c6930f8e06942f88c248f8f00ec61e91970ec71a4c07c8b8f00660cd41e28207027630ea346c3d7039517f604c86b70b6a0464022827d09ce094401391dd187a2e1c35b86290a6a0c4493d87f489f7135c27d89fb1a9516e607b81628ab73d742dc454b8d1e1a7c2da44f782be137e02b81310789135e722825b1d7111b62fe8d26808b009c04c86b71eba16d40228a4500f21012022c0990d6e16d47ae827d004e47742d180e11d3e011459c9325220213dc3cb86d108da010426b446d8056019a022c58f040a4ad400992d117ee0f5c0229052880b16442c786b704fa477407d804f148a4b4403a893720a6101428480b51bba0b2c18844058d3e17dc3708c3a84a31a2464942438216115202ac46b08a901162998f50804f026413e85a30d6e16d42c8802701ee03c407c80451da2354c2738e370d3e0384015852704b622fc74e8e0b0406152c004801300aa1012022c099004e03dc35b85b504fa139c2c78cd90b4603847ba8243008a11b402280431dd23b74015825b07e23ae477981a52556152c59c8e1d00ce47e41d640459aba35ac6ab852704b60fc46a58d69034a4aac2a58b39008a3472121c0e109be11b472240278132090c35b85b504fa168c07082511da236446a98995004e149c95a88bf0026152c70542518132090c13e85a301c20944495825117ba227c46a42519dd24c945ee87628487026435b85b50b1e09f42d1934304863b446c88e0b132a14ec119852704be00bc2ad8e9d0f32492c3838e5d1e920acc6e64243813209f435b85b50b1e09449a185910d1a4c9429c87c71aee360412d8d8d04860ab42c68d6e8f8f1a5c317825f261a090c165862684871a5c31780f301f61a4c12183110f8e0dac62088c105ba4822121c6970c5e00e407980fb0d3e01e40ac824316d61d0c0ef468d813209f435b85b50d3e094401c80f301f6164434b868c8ec71d8c6cf468d840a4ad4317868d189e480a128c5a3013209f466c86b70b6a1a7c1284b6b8d2e090c008862688db149c015846c93f700ac45f492b913e440246accc11ab922fe11b8b98913f149c67f846c90934c3412f88be908b366412f8ea887e7331442283f30466367a422c2331db91a36102806d02b2077c346809b11991d0e0368173063b23441b7425181c2094418e899517ba388a18ed319243a335c7118bdd08da4402128c0fb01e6094418e8d9107fa3af218ec251243a4c6466b85391c462f742e38845063a1d0c2ad431d847608cc6c3831d1aed21165ee83fd0b8d094699682511d81) (ReplayFast.packedGroup 6 0x9963058c0f04a6096626f826684a71adc1e783b1080a16d2098c07500de03dc07d8055066e009c44693a700c611e456e83570bd22742031c33712d60d5c2f4893a80ab018c01388bd1976015401380631179015612982f1061e0c3401380631446018c01390cb14561adc4958055144e04c46494055804e018c5108a1b143a10d439b87250e661abc26986b704fa28641bc80552566181450f93a7113a28bc51486350d0a160c2da4253804e018c5118063004e2884178894503da0e0439987191262094c02a80e104b2351475685eb1c0109660138063235e1adc129888d22520f541db8c4f0b69094e013806304ca0964013806314420154446827d128a1adc3a183ed0b6241542b4856f0ac6480c73682fb143a183427c8611102215ec01c825287db009c0318a21128a096444686b70e860fb418089a514350fb602e899513fe287212cc02700c609941f6802700c60964132c0791445096603180271446018c0138a2105e225140f683810e661c6449887370dda03ec02e888d04fa46bc0378075092209941858258892328ac4a28a2722524122132c94505e228841888a1d132a1f14894406380c6015413e82650cce12440fe824f0dc2155c341449184ca15bc01384910dc11a0e11c86828dc3018c02a8e708d0708bc6894667804e09f402e82650aaa15bc33390cb20aa2f0c442466784ca316c132856f01ee018c0138ab912be0c1499b449195720c144af426580c6015413283bd877a08ec11c8d48877b39bc11e8d2e84cb018c35b805504fa099482886090c5d0996619823b045e381212cc37d0dc1018e12c90cb061a0154013888d04fa124433385b10ade09942b1856f03fa018c8a283bc80c7188c2b780e11f0e028c62686831166018c3a04683926615bc2b185690d05199e02a827d004e30ec45c91dd04c9124612c90cb061a009c13e805d00f212442aa8884892309f403c90cb004e1244132ccd904c9124603c86b70921173e0bc87e884b31adc1788027111a09f460c85b10ad215bc30e85632196096418888a506fa13e4350882715962b3c5648bbd095223c212ccc19219615bc13e802706160964132cab915162a9456582651589096613e8027111a30645228259126601541f690cb0c4615bc2d88c9b189a3ddc74f83ab0af620142e885cf12522ef43334c9b804e223466c89330ac615a402a82ad07da15bc2d880e111661a0e34183aa977b257c5658479158d22ce6218bbd1012326a341c8270af61a0c1f58f670b9e004c74f892907850fb6013888d0ac615bc2b485b10d6e09f407b920319de0c4445284f9126a209c66c83ed116533be13e80270ade017486585550616221264fca93154248e44e2419192be2b3c56581911399320e35b8be698770f548ee88b898331adc013888d1832183431385b50b1e16441dd4c198d6e009c4468be78b6a2ee62c785911875057659182ce80ab009c0ae8055117a32ea3a1c027117a1d0a498c02704fa327c50c48bd8ade288a3a1c027219646c430591288a9b22f41b84181846637f20aec05503020574127cc43045e2ee20aeccef0b621adc0ae8027111a093c30686a11905093e0c08cef02ba015413e8fab2666158c2b785690b62009c446824f102e2ecc1d4838f0a26182c865924f19b215341e18009002a0e8c5f3424f8ac615bc2d886b7004e22341b8836b03f205d4475860b2196312c60c418199de01540ae8181049e1a6c1bd913d06d5093e62d807301f6158c2b485b10d6e009c446824f102e2ecc1d4838f0a26182c5a2801b0f362f9a127c27d20aa2f0c03980f301f615a42d886b7004e22343a1836b03be1e0404c8b451352093c65c41818ac615bc2b485b10d6e009c446827d13320604306861111d624c20c0c56f004e06041bd8c4306d60da42658089249e08bc63941818ade266407980fb0ac615a42d88027111a33cc40b8bb30752182c37f818106d20e3c0ce8fd499e71adc1b8836b02ea23ac30586fe99df015465dc6b7194733c42da4c9f842e477463e8cd914492ff607b93369773310c1188bb88b733a2411e8d38863b209418e415d80aa09f435b8cbb0b62158c0ae84f90c1a49f4164865284a703dc711415d84a632ec02a85f3004e22341b1856f0b621adc2d58ab50c162ff42dc815d03fa01cc5a2801b193d2ff6865827d1f562ff2129d0cb04a5306666c924e97fb009c5fe4c0b9442251417d8a1c97fb288c5458acb154a2b1c4af8981043211e46fb48859572288c5458acb110a2a9218fc239045e345a129c5f900aa32ec12985b9004e1adc0fe85b1111a2ad431586531072302c1b79159059a3a7c18f8c5b17fa1602605c36119460582129c6b700aa0b9c2fc827d19763eac2b1856f0ad216c435b8055004e223455a862b0ca620e4129836f0302302c1d1800907863364927933322523062605c459004e129453d854d249e260499f454d87be24ca0c0c27d01f603cc2a692031332336494c86ff181606041f3858084a72ad41b0825319a70e8c166800d0c61094e22c81a504a532ee02a8027111a31c635b89a5934a16d260cca2b144228bc4a28a1d09ce0bec8b049a58b1e16442fb883c83934aec0e443ff98860ffa0e9ca9d1536271425581d28393416c3eb40558392009c446805519a61acc1878369148a1cb42da8d030bde1f5a3f8c72d1a06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb4463382cc891b15f4192848d04ad22ce349811918a922b634886870c4d21361f383aa82a70f7403d81530a35134690a8db5242a213426848a98ff2105a452ca9d153211e44ab48a38d6e23aa1bbc23d06ed21b61a9886c914310749bf4857895a215a060c421018117a605a85e8867f0f2c19f489d913a2722098cc8f026122761a689da83af075c4d448858162301a42ec0b510b919de289867690cf07a47a142c78b920b1a42dc37f115120462e88bba901b0f2c49a4135826a33d20bdc64302f50ffe10b83fe8fe7106c5ac440f86aa103a3f8c58910cd1d6e1a9875a8f8b07a45fa4673846e19ca2c6c53b0b19174e79582230ba51ece15f82c11b791dde0058f6a84fb238413e47439d86366c1fe8ee28d071a0c74646bf812e1afa3a0c45508b2130c22246eb991a4542370c00b119d1b1e363830105fe253a363c979060a28fa350c30512e51286251844709411a0e74283fb1ced199e4b68a368c23133c24784548bff49d440845eb8946111c48f44738b9611ca2adcbb300222ad22abc10d03bd152e2b186b7107222d22a4c6b70c51147665f832e870b1aa41c244cb9b860acc72a44918d5226c42ba448d86520b3a21ac81719290f9e246845886f3277c57d835716250cfe82a921b12690ce640b83aa862f2a8421a8a9284b32adc5484131826249a4561405592ba259c12c805484fb327c54e4267939a2b3c56592391571094e1298abe84cb0b341b182aa834f02741f34191816202cc01240cb86e222b41b5408998ee2ef2031c30505f2256202ac26504ce48c2013c02700aa0cdc0318a2106f202242488a2f0a920df419b888d0196064450d81752511022601380631442015419b8945034e28bc2a48063004e069c5178a2104fa286402a84cb011228ac512831714360ce41808a1f1eb63e9c28e8732862f009c0318a21034e28bc2658a2b0d5e07b41bc837d00aa0cdc446831707120bc45f9860d0d410c5e0318027034e28bc51081ed06f21cec399871912620c5c0938a270616486a0d3c379004e018c510827d00aa0cdc1a88357067e286c4d98a1f03f205d414a87f3034d0de6031802700aa28842a58491145e0cdc2a4802700aa0de42a5449183fa0cdc446835106ae0cfc50d89b3143e0dec0ba885d092115264d9833d143e19041a7854914350c5e013827d00c6286402a8089144a425c80a8241062e4a322a5c02700c6288c35b8027111a15bc5f34063a196018a0c8c12f171e3012065c12f101a1eca031c0270322018c02a8337080a2a4c55c802700aa22342b780cb13960d743f88ac28a9317fc64a451d84824c52269c3b30f7112465c7911c86f30cdc1bc43ed867a2f32065c0cb00c5064602a8337004e22340c883ed102e17c464a43ed80c6015401383ed0262124419b840487db018c02a8337004e0de644683788323015419b81910be24da43488c948323018c02a8027111a06441f6815489232a8421ac3571389101618788a087db0cdc1bcc37910ba3d821bcc1fd01ee27ea0c8c06300aa0cdc13e802700f20f5493191dd1a36064485c830f0196094c28e84e5113a29ec6b340cb80f2009c446885a80c7432c013806306f22ae2031c0630b66015419b8027111a0de4065840507da0cdc2b18817192a17f430c829113cd101618282ff0ad2158c59d895687db032c044806300aa0cdc1bc85b1004e223440b8c950c460e3c9278c7281970de402a802702aa018c02a8337004e2234065830505fe0be412c895712b21e045f240cb86f2018c0138acb0b6616c402a8027111a032c8f784b3159d032e5de860b159e23ac06543798ade018a133c41b12c10996259896a80c7018c65d425992d60cfc4ad4253a4a22b920d9c1f901e601bc03a8b96832306cc0c3c23d0eed054e02687ce81970cfc55740638196018c01390cb1595032e01380631572032c17891ef094a054c30584e300c61adc02a8337004e223413e8c0f0be217d42fc85e50622483c3eb88a309f2437419588df01da06420aacacf06ae27320a9c4e30196018c1788055066e09f4013815319b22b144788ab91516257c56384a51eb607d4093873b202a05a40c380ed1399054e03180cb19d21adc9b7855a82630d441a789d88197009c03190cb177a1adc446854b019631dc5f340cb804e432c5de86b7111a4dbc2da85490b1e20aa031c6b7004e223413e91af00c62a3413380cb20a609940a940cb804e0964446827d0195018e35b8027111a09f4031813120a6054e1ea83ed07ad04c60318131004e223413e8ce901970f541eb91dd0d6e4dbc1288f5d0b6a340c2a483c50b1e2ee4299851b00ae17241774063804e2234031825309be31dc641406381e603ec02e84d302620bc402a833704fa009c674815319b2018c4ae8a89157a2aec0f78379024e032c89186eb0e321b1c63e909702d20c5c10c824103be2ab455182dd0659054e03786b7190e16d2031c07500de03dc07d805d00aa0cdc013888d0d5e3d6c0fa91ef0e6e129437681ad274e018c0aa8153024e06344e843ed876e14cc641830b114904c6098827d04b20f548ee8b3884cf0df462182191551096603a806f01ee03ec01391af157e015419b888d274e2b941ab85e913a904c613e813107aa477485c84e51ace0f5c2268d0282631adc013813112ba11e455e93a904a6182c12c41318262) (ReplayFast.packedGroup 6 0x388c62d9245115a1d3413d8c69042e2f3c4e485370d46047c9968055029e2b7c569929b15c5053e3d784791579047e02e8b5d0192386c0a7838303da1cdc39d870f0e4a1e2411f817b0a4e00c408f86e30d861d842ac847b083a44bc598401d81aa01d4013863b003a0814140827102ba182c205925f049209341b786b103a5057600e802701aa09048d7830b01e618ec209807500de03ec07b82f10f6e077c37f8c0d02161234251874d08a64aa419b84a502ba0d8c11984a10eda0e042de873b0e6a1bd438a84ef0c721022277c9d502d62aca250d2a90f5e13bc5b084310f061c542508479258e24f23dbc241040a4aa419b82f102d20c8c640817f063a18f461284a50e9a08cc27785bd0edb2d845b1929b16b516f61c0873b0e6a1bd439887150b7a18e450a80ad032518e64508261141116f656f8ad320e22aca277d2a90f5e2d8435584310f061c542508479131e26144c686390fe512864fa8261157908ce9548b5d01920e0439d87350f121bd438a817b04662b8c204ca1524b22d22119c41d14120984569417b886224ca00ed1af01e6035419b807501ee009c00e81cd014205ec09c800f103e20b441888790ff905ee00e81cd06160354079806f01f61bfc0858453235e009c0ae86650232198414089c904f5057601084cf195a05ec343864704860e74336851a803b18ec9cb80fb01e6077c18580d500ea01bc00e82031f6e0c74358866c803b009c07b80f300de01d48d780fb003a1d340ae800f1bf50576012815d0485007631d802701e6035407d801d02bb316c922876c803b007418591af079e302c2b685670c3a2d3a06ac07500de03ec07980b501aa0574188860d177610240ef86df013e05741888075016a03ec079806f01aa18345dd840901ee17a41194409839a0bbc1368f4520a108ce03780d501e603ec03a80b502ba0c445dd8bc90c76104c30691af01ee009c178805d03be04ec1708e2318b61af4456874d0662128453d84cf04fa13bc1199349175a2e7c6cb427d884e107458b41d38c4e172c440415d81f603cc06a807500de18ec01380b5180e009404d81df0616057420582810492460416740d580ea01bc07d80f70bd202d43db83110c1a0354358866b103a1af206ac7b7235e03cc07d8311004e03dc14080b500ea01bc31d82f118ee074c012827d05e2027406a82dd17920cb44ca427d816a278c05087a102fa133c6358453237a2f2413e41d3a35e02d403a806f0036155c085813316322f2446485bd081205e444e8c6b114a074a4cacc6b04fb229413e47b78c7603dc07980fb00de01d401382810616223c05a8c07004a43ac3db860b272e447c0e689aa911f142c7db865c8f6f03dc07980fb00de01d418580270502223c7118c5b248a22b413d8fb70a1a1edc16742339b4e08cc6e948df84663aca3e7c7cf0751223e05a830b180e2f6c01247bb972e0a2231dc63b11be18841e587bb209a0a223ddc3dd0c423324143463b89be013c07b80f301f601d44ca83110c7604ec79287bb03be042c012809d1c45053e5ae80c903da4d140a7464d8c9a304231dc0f311be013c54d888f17ce1b04310861b0aa218ec20a89fb0775223e0278a9b17ce03cc360899501f60c4403a80f709be223a54dc027050126562fc88df8796340c14483cb115a49145fd8311186a013c07b80f301f601d43c588df03660b8436f8bf50bd1237e1e588ad248a2fec1888c350f16340c140807501f603cc07b899509be013c1b892a9111e0b8416d87ed03be0cbc5e48c6b02fe237c2048a9b1542227483f488f911e09ec1d98bfe981f0b7419081de97f70f2c681828906163c0c1e584df1a0603cc07d828107964914360804f00ea09ec1218cb717f5302e00d8b3a980f155c167488f963209ec04f8bbb082a223a3dbc5570f6d2fee0ef824308aa27b437f4bf5804e0a041b580cb049204ec5ee827a97e7092436f4be78b3e4b425f2cc6d08292f767b992d0979b307c22c4bbb85ba155c65b81de9773009c5cbd04d04fd09860568260833b068c0ce81de8e23104c8c585970e21123e22c848f08a92d669498efb12664c1a59dc45908aa1d8c2678b1d886e1bfa58cc60d16d50a860bc82a09617081c4124ac7833e06640ef4aaf9d2647724fcc0250aaf04242ab49ed88d60f3a2d3c9ed13f2169a347c69b0d1e18ba552c60d0c4d2a664a482f312952a460bb8a8b8986312217bc30305ed2a2623c8ada94f72c944bd847916391f3e11187ce944f2c3c4b984791615255e5498957060a286a152c45508b22e2424591d8821b4b342e48045821a042402282a4891f123c22249ff93f60faa4bfc30305fe25722bdc30305fe0bd44bf45778aee15ec1d546298d6218a24fdc577182d237646e8429084e241a41ec3bb1079279e8f9894489df28ec51f894709de28d24b6ca3f1472108452046a1964a106c58c46678cce25b43508afa93bf46dc8c3859b0631276e61a8310939313e461849b186be0d4c58349a9a4020c424d2c57d0af230424cad2450d7218b445684f9062122e645c8bdc8feb1a5c34587f4926b032472d892f172224ce20d9018926312d4502492b8112018a0aac1551571247e8758bfe91e34ae45fd824480c7018c60548eb92d20c1451648e18a16140c2b848cf81922d741828e1a917343ac78a406380c62a8c17e895c916b)) (q (ReplayFast.packedGroup 6 0xac2ae80410a761e4c3cb8f110da20874057806685230a347d08667047e175c1488cb5146e29ac3058ec714de295c8e287c514d230fc4dc4291851a3e8411f8d1b0412289c3058ec70bca04d414481830fda4e0c13983bd019604ec460428d8cce08fc30f86191d160e0c013856307ba0e6c65a8a3714d60eec09a829123ae293c7958a47051a39342728e488737009c1048973161e245c0308d3b09ca34d21c1c3830a5e15c42a392851d16187c65a8a3718be486c0eb8c12870714bc2b8854724e50cbe1ad89970cfa1a9211fc6671d16199c11f839b065e0e0c1e7c91712e6018469f439b984e34fa1c1c209065f32d4305829d84fe18aa11fc653184a199c11f829d144e3a3458682a9987e0dc214ec0270ca6309411f8337053a2ef41b88c3f15962b34564895f159e07bc4d1429d8cce08243298c25196a29ac5378e8d0952319461f8a6884ff1adc144426b8b724c82133c557055109364ab897f13cd08fe11f862d189a199c341423f8ce208fc33381ad12be2f640988a94847f08fc013867110921fb433381ad1ce22efc4ee80ad10a508fe0c182890b2a0dfc05a86530c5a1adc26d883909f209346138063047d0936424884504de15fc386910c847f34bc6a082c1152906ce0d9832e84671a7414441b386620924466410383662d5c1ae89f0820304040818e62803b0074107c37f03072a6c13f41539cca0acc6ec410f8c42173432640559f4a1052025c25f1b3d007600e8083004e0a044cc92030096183402a85f10d621af4470808d0f36043c63b84df22322e2420a410f888a2dd202ac04b061600740418027050203cc07b920326aa01541b880cb039a0b8436f8a8b007236bc20a859f18da09ea02ac04b0616183400e8083004e0a0407d80f301ee4d5402a8233021e04ec49481df02a608fc13d86230c42154442889fb1055054e3f68c23064e3bd2087c01d00aa08cc26f8083004e0a04025860d01e6266490191872082277c285827b1f4a0a943108f4d07d5015600e8083004e0a04025830b0c1a46bc07d80f301ee2664901935500aa316c01c859d004a47a4219920104f60c9c83b4055849a02243a1404b803a020c07d80f31332480c18885f900961ac441f811900aa0d8c3cd818308661bfc040860b00722f3202ac01d1332020c07980fb004e0a0402583110232083c615404b862217e400e8083235e03ec07989990096043c26f84550ec60152087c3110bf2007404191af01f603cc4cc920326aa099c305925f0072043c0a94267803a020c0138281009603ec07989990dfe099c62d80390b3a47a413d8c810a0645f2133c01d010603cc02580fb13320c442fc91af021e2cea025c3110bf200740418027050203ec07989990096137c781823304f60b3c22a9181064e015661486fe8097007404191af004e0a0407d80f71332480c9aa82f121d6015401c8025009610cc9cb826711c62d644224267810603dc5de82671efa1d3202ac01d0622020c2fc91af01f603cc4cc920326aa0154305939724be0734430815280ab015437f424d923e212211fc31104f63e0417080cb10922f2454a42339ee64d4a087c30b003a020c013828101f603cc07b911d047e3c0c728920321ce043c119423f803a020c013828101ee43ac48f8233810603cc07b9203111e0fa4711420f8d620e6c31883c1048a09ec30583270dfd06ce1a8834f1409054e22a826b099e184458e40d9884e12cc5c24055859e19dc247401d8c76007402a802701b209fa08bd0c9097636ba02ac281003a18ec31183cf0a66188430d8263004601544d282710fda154c5d54055803a188c14480f300aa167413d4055803a188c30d86210c760f3c299828904c6008c87591af00de03cc07b82f1042e44d43d88153062231dc17082db04461f3c0d9851b019627ec3ca8849089a01543a688a50262083c6df84ed022e275a107ce53056637020a9c5f900390366311861b079e00e4299807b01b2179c2e489a881b301ec0268fbd01b2188c1ee87e5182209ec2be815283a70b0496f414f8f52170c0a7417f88562e420bdc24b254619720a7c8f91d8903562da8f5d2571007600e83dd199a035208fc0d90cb903fe2c68dfe81ab0a2400ec63b05e2009c07980fb00de01d406a8337003a053c18891af01fe05ec14090eb023e077c17082dd04f619740bf869326ba0dac1b484c5184905fe629815d07ca1a4c8c5417b813e1fb458c415d866a0a74668414f81aa007403a806f01f603cc07b80270c760c2c140826321d6008c0a7860b08164e5c92f81cd013e223c0bd815d10d6122c1f2417b8c1604643588807048905761b78c5518f222b20a7c027050243ac185807500de03ec079826300463c5408f888f03be30341f4411f82fe069a00ec0d5066e01d407980f7004e0bc400e8311235e03fc140811f0c1a03dc35e83cd1c45047e065836b17e6278a07fc05d0406081c007881f0fb2308c1078dfb0fb90076079863b00ea01bc07d80f7004e00741408263004606cc412886b01fe182c20587c10142093413881d30c4a111c4f640ff80ea007406a806f01ee03ec013828104c6008c0d9812306ce0d8418591af058a0ab4079863b08260cdc1788c0d253203fc085811f0fda09c424683ab029e3b8c76f8e131cbe1704766414f87e6386a08fc263004621ac25281850826) (ReplayFast.packedGroup 6 0x3a3c11e8d3e826b35041618d06816f093c0a885670ade15b42aa8129049a04d430c861f02ca02dc54e8837153e2a4c2f283bb097e27ec54b848b0511059612785e3111a05ea05bc0b7026a175c094824d049e05442b3856f0ada15540b287db12d225744b591c5097e25944b088271ee60e3a0b2c0b7026a0834094824d02a2159c2b7856d049e1794123847b111a0a240c183bb02ca0ef6068865c848f11e42eb8555091e2b7455e8847238a12fc56b849115a102de09a86190252093c0a885670ada212c05b821b8bc605ee10d83a8816f04a40a8824d12ce083409a8ae50ade2afc0f68aa915c6212c2b383bb079e116c39180b718f22aca09ac129049a05442b7855518c604d44528a9d153e2a4c25f8289183a2a5a09acc63041a04a4126824f02a2159c2b7856d0aaa04d43ed896712d225744ac81f525fa12fc39b873312c21c9438c817b0ab60ea4301860b1eb2258c4aa92b3225e03744ad8217049609ea0bdc56f12d209344ae83bd12cd04d6329820d025209340a885670ade15b409a86b10c56181c3058803091e02dc23c8427157a20ec67089d0816f2afc5548ad903da4bf439b8725256602dc897905d15662a3410b828b02f504d61068129049a05442b78135091e091c23c83e8826b15bc2b386530f160a24631856d0c1611ec09a818301a209ec238851b087249742ea83c70ced091e2b7824715c511c6289824b054e23a21f4c1ef154e2b7455e839b0ef9091e2b38abf155207b497e87370e4a091c1e7c3cf15b1091e897821724e50836094824d049e05442b3856f0ada1554306824707d208342eb861f022217942f88a0f13f611c44b3896912ba25ac8e284bf12ca2584248c8270ff20e3a238c2470512123c2458470891f2a24571447188e211e455e84bf15a1122e3fc831888e32b9455f81ed06a212441f9c67d25f50fa64528a9d153e2a4c9a684bf152d0ef64b581f525fa0e6e39d878910dd08360a8856f0252091c1449273049a060c127856d0ace183463183a901a23a4416082b51ce20fcc727412982a20e6c094815107d233c47d08d1b0512060c3f68273041208344b882f912de30d44be8355077a103e65c83f385ca032a106c23b04190fa609481510aaa093c1f485d704120fcc4bc897b12e21ab40fa85f112fa0d541c392ef0e6a19f48ea43f3860a0bf45818aef08f2044457f43e98aaa04a40a8865318c60824106897912f625c417c81f512de30d44be8355070e0fa4977420d860a0bf40a58b03160a2bbc23c8c3515fe4d3486e8afd130e1fda094c1510736083409485d704120fcc4bd8971081217c44be44099eb61cd43c78355081e139483243f3825217c409483f31f42346c14481830fda09cc68f825b077a032c65c810905ca4b321f9c20d08f207bc094824f041205442aa8567081204441e7c47b24e504462b68247243619e479581111e4a174c8eb859918f20e3a106c129041205444bc8b030be22c9c28a87370e6a1c943c7820d164a0c548ef856f1636180c3068d1b024e41a4579421b8fca060a106c6ad0bae2c9c1aa865b0caa129433e86350c6e22ac5908af70aaa44fc22583d6825308340a8862d0ace15bc2b68c630ca608241e7864f0d6230d431586030c1629ec1f989790fc61f844b8896f12ee156c7ad812904350fce358862b0c16180c3298c63186a193c238847910ea21dc57f8af1141e0fcc7ad44718d6218ac301865318c630d4327887b10fa2c0c579855b03da4bf41f9c125043715cc39b872505b20b5c118821b1a8217842dd84fe879f0544316856f0aaa08241e7897912f625c44be81f507e50fa61f48738879f0544316856f0512060c0a8862d0ade15546318209079e07bc23c84091a7e159c118814508e2368c23dcf0324224e5a238c18301a215bc90d813b0fda032c6db825b1b51102653d8aff163e0fce7ad83550e724bec1f4c7910cfa16a42729080879f15545818b25164e07b428a83550e6e4bec3b486810cfa16248408b17094a1e7c8c58b1b074a0f1c0938f3b08cd0e6e8ef856f0c1a430468d426b81a2060a0a8c26b144609ac54a815104d60c0e1268e8a82a309ac5de81350c1605444af83030736009c35b8c270c5617942248f251a0e0a9c694439b86062b2c2528acd26062ae21c1d1b105110aa61a68fc884d7199c1358e8a851b009c48b426b82a212941358cb5129a29ac30581ef227a29bc5e582a90c5a18ac2aa86b714ae0a3453642a984d632d409a8a3702a217942248f25054e304a135c151094a09ac3168555041225cc5138b0f0c1607bc31586b70d622bec9c18b1116260a3697d867d070909ae0a8826b1a3608245138449047d09ae1c1802704120f3a11fcf251e0611bc238854f2421054611f85d70cce05445118acb152a09ac7d085b9177a17c45678ab9270a47141de82a9159109ae11f81511446093c56588410cce14bc13580270ac6309c69d85e50be21f5c567838f0952209c564426b847e1864297815114462b2c33385710a8e15140ab8bbd223e17c45648acf0952087669d82311bf10546333823f051a08742d180270d6e09ac69c85b91d122534293924102a219cc148c263030509ae8d8860b196a0824513421d851a199c148826a82a337dc51b868f1f4233c431784f90c16291c5338b2d225e272439380150dde4b3446d8150815f))) (q (q (ReplayFast.packedGroup 6 0x60c14480d104f50c0e05b8303199d0c1e68a84e5047208bc68c41118222067e2fc80ae8223044416880ae82cb060c1de8288822304440b280b68223019405b80af060e067c0498135041e1fb438d8ca7071e1be48b8851304de05441b781a50221067e18380af033e17e4631828183060a24078827a833f02bc2fc8547016e003c183820f015e0b343298c6303330c541c08281033e066414482730aae1d440c84381a5560cbe45a93b6862b16ac61a82890c0e48443978b8e860f02dc71483038fda49ca132c881049f15e42be838e848f31dc23d421d890a02ba105ccbd1ce105ae2ab82aa82a30b3461a8265051203e42ab411b812602f2088d33309ca0872032c0af090a01940b58111016e12043ba86e9015e17e41568151030a046c11c8d0c82a3264445a898280cb04444d780b7015e17e44cd8d3f09021dd43b786d30e8a05441e38e7b1d0a082c021842b00c905ae05785ab022226bc34885f3184a2f54252833706ce0d8c4a08989132205ac356875c82df003413241519a7e3a446428e76829b483408d41118286449a05bc0af090a02bc05b824f0222254423c8a790c1616ac5438a4b14c2434c7f690dd1e560e1c5298b4714fe0a2c399816f1e4d04462aa824f015e044432785ab0c16109c2d487a30f4a1e2439e814d14b63e1441f8938829b109c0f78479278e12d40a841118aaa093c05b80af055a0444070824712a6109c2d48d5d0f4a01ac39e86cf070e1ca41834111884e3574088814d15da12cc4a9424f816e253c123c147029a343205bc0af090a02bc2aa80b7048e25340f78cb514da182c35585ab14de295c1aa824e848f02dc53541518f8e20fc4dd4111920e23b40f784790b52240c3d1860b0f1216ac4378908816f1f4c088856d02a20f1c1818247015e11e405b883114f20e7c17b840b272e0f8c53984471d3e3dfc7698a7e860702dc483415182220544123c0b712a105461e8847902a229e41d88e1b1d090546213815082231f4c541882d015e241412383c702220bde45b918a848f02bc1568c991ced086e20d8910842b259c0308912841b3a0c11e8d3483f70b0473541519a6a05146dc414b8472358a088cc371d0902de2138e84815f052c1818151022233c434e814b022218b42eb8fa119e202dc0a881fb147e251c52080af146a28cc61a8a4306aa19d2057c8191d1234e41bb80af0a7237dc73c820d1e0507ee088862d0be207ec0a581110c5a02dc10a824712a2252c1a6821a848f175c18083ce842b1b1c52f41fb9d16052e088862d016e05442f8814b1486286c51f894708f228ec18a860b14820f4c51a83b106aa25b444b8a388297054405b81110c5a17c40a58a2f1456251489483150c160f4c51083b10372407a0fac24b0305052e0a58151022233c434e414b82a202dc088862d0be2175c0fa814b129e25444a58953069a0e1c39a87390f1e1e4483284e5065d052e154814b0602227c5308a5f14c64d341ad8a590842437446a41f5822218b42eb80b7224e0e044a74111816e05442aa856d0ade159c123811119d207d410a8a3f1032251c52081ef05ee18640fd83a90b06203c4b691c883f715542b6856f05ee29044a3881919d2159c5218517147228d47b981fb071e209c51e42f79482194c6318a33146a30d452183550437109c812421583ea0444674824702a2159c2b680b70552183493a82f70436050c10a43cf94c60d6c33a42f783ea044477842a985ee2a6210ac94f1296254c25982a883eb04447454149812604d613892b48223091c0a8856f016e04d40888a3f128e28cc23c814d14764d3463b896d078e32646a641118ade15540fa8111129e25444a5834d02924442088c2f706020df4088889e83eb15bc3298c63042a253c4a8894b05e60d340fa911112921cec61a878910de254a10ac56f05ee0534180889f14c2297c9a68c7714b20f1c2108d4d0dae357a09ac0b7026a449c4a34135826a17c410a81350bae091c0a8856f016e449c1c0c951129610244a94215826a175c12381510ade155405b894f1506297c10a85f1150908560f6834d07e6330209ac1510ade155405b8135129e25444a58f5b02931ce43c883e8826b318c0a8856f0aaa02dc09a8a3f148228d423c84bf14764e9451c413598c6194c12381510ace15bc2b68555016e08543588c350c5604d4303860b0292227c1a683810e721e441e7847914f20fa621385a8879f0e0439c87910e6e1c945418a4914ee228489792fb0b5229c410b858b11ba0c6451880d31f8e09ea10acc63048e05442b780b7042a07bc23c83e914c22a1c53c83cf1c36407a1e7c56f079d0fa663186530aaa0fa444f8a6306b64e9452c84210fee3f3425b8a5d187e26da1f4c56f0e3a15541a684bf049e1f1c53a83cf983a0a22127cf5b0e721e4439a878f0b524bec27290da842b15544178a5f15062a141a681ed25fa1cdc39a92fb0ed21e3c340867d0b12161c2c2858b0d4a0e145388a310bb6176425290eb0df60e941e38773089e10bc10a4247849a3a2c05b894502a2286c8948a210c1644f45178a2b03de15bc516839b223508363168fa119e2183461a818323be088413682730512103c59a80f90c020f541eb8191089632ac557417b84723562094c57b025225c417c896e82530c1417e8aee816f02dc6618e8a816f02dc094824d02cb) (ReplayFast.packedGroup 6 0xa643d64473854e04ac0af4471a02616a2235c455035e2f22227c2c11cc1011602282a686bf43ac781824e83a7074c4d643298afa0ca43e5863084a7094c2278b6706be27da227c35506a6285a1f9c1f31131029e1f99021014d02fe05f866a839700cc0ef81cb01ae009221cc0970e05103e2da858f0b2220f20aacba702a9102e35b8bb8868b0d1412c435194be0d4454243f3980224620dec6a903790fa651580a514410f8e01383dd18e10de635b802707ba228c2ef410382060de21e9cb230e950ef621f8c38860f1154235830685db0aac8c08cdc85531d5c094424798be146c2a1847283b717e4094c129055228ca0a8cbdf03b504de4808ca91209019609b815105da019209bc247077a0a240c1813700ca080484782f7217a028c25d84c90e7d0ef60a883d6848f01941238151877a04dc032888d0d72054429883a302c600241e988e10512204c808844d22750f4e03281830a62262c35c8137111a083c01385632192309c8988a0f089a111c0e385132276194c36a860d13920f0c031865d21d63f1c69c8d351a6634c423b8d3682a3019435c815100ca1ae409b888d041e009c92d903701760f4c031824d0c1a388c4fd854a87a702ec99b43c5804e1aec7f280ba85db18b42269392826f019435c813702a340a4144413780ca1ae4651806526c604dc10783c500ca1ae48d79131206e060c14481c5038e31340a885630a62262c424820b04da05bc93982ed05520b44519413780ca46bc89881c7038a40dc09b83c50d72054650382890ac6060c1318023041e0dc41b7854b0f0217ec125865d1302054209bc0650306098c011820f235e40dc14480bb0b62212409b83cf8afe388a1e2c0650d720ef48d787ba877b15bc0328381a35e0a22197cc1b06d5067e0139169033d0c7e0c182f781a23102173c557054d0a5e7a78288848f060c10ac6bb2099067e86482888333306c1b4417b97ba0c520b7c20509a9052e1108182828723fc532842314d501960b18064826f1adc2b1883909aa18aa057c5451895022626e85a080cb02bc242813701120194745895f14460c1455c41378ade019444680890aaa02bc09b83c702860bdc0a58a2b128a28b428b8a24829702240a5817b1d01052e0578143026e0f1c032888d05ee15bc276806515a9050e09b83c70ade02240a58137078e15bc14190eb011201940a1816f02f601942b78137078e0a0c87584ed16c905be69c8e81042a01849218b648287259c4b488ef12c21aac216907504723a0209bc1370ade01944468089015e050c3a1414b833e3b8a09bc0650112052c515856f145a109c7714111a1d6060a044c065015e02242988111177a262c30585f90b5618ac35b88e10ae2151c2a28475062a102c0e681c502de111c16881b1134104460448065111a02bc1e3856f022244a409b81659aba08e474241578ade0a2209bc88d026e0bdc276848f019104de14190eb126904461e3840b18ee159c123856f0bf2497444082cd2302060c1258164811302bc0328137177a182c08882890b56238404482e71256018c42890ff027643747b3814f141a4b3a044c065026e2ef408888e102ae151c23d808921ba21447b3933682af02bc2fc818305120344631827b02de4cda09bc11102ae0f440cc811100ca223405785f918c60b9c03185670eae0bb409b829703aa0f14440870d0afe0c52173d21b00c506660888065015e0ab41e8819924e644a41d881b917d239d20ccc11102af055c05783d11e0618342d591dd04e601642fc828901fa07e41974157815e0444032888d02870f44781860d0b5647741398059041e17e414480f904860644197411180ca02bc2d9856f05ce2ef2032c0af090a04440328ce9015e050c1818ced03324c420a1c1430a62044403280af029617e463181570ae2151414480e10f863b8a0abc0af00ca050c0ab9311040a052c08883c71dc6067c17b8e1a833f0a0c87584d082af050c626819f18c601940a1814b02220f1c18a81430076044403290f311724b2c1c0414b863e055a0a1c065077a3a2c0a583d7028625321dec3bd060601949888065015e0ef4181811119d233b40ccc5f9040606621dec0af00ca04447618d65055a0a2470c80e110110e1e05680ab11e50e0670d8ee2849f167c1c0421d91fe10a45354111815e121408886b7004e0f740328ce9015e15bc2b4854b0b62087498888e3049e15f427c8ca719a5087608880650e85044610e80af0ade17e4088414b8b7208ec0a5438181ba09ea053c923014e2802183c45508b211a4967430384da060a140c415030505be0d886f880cb02bc2fc806482230b440139169189a1162032c0650c5a15bc35b8c630ca613e44c080af0bf204420a8c22702a2092c9ca411180ca18b42b786b70c56182c65a80af02220b4435b862b0c16181c631865309f202bc01383dd0c5a152c2b1856f156a0b34013816f276e0f0c0c1933321d644320b7c009002a05bc1b082aa82df0dbc0a88183023f092c08f4151804e30c4113918f049638a2088c6b70c56181c631865309f218b42b4856f004e4bac1b380bb266e05bc1d14065815e17e403240b784da2cca032c62d015e17e405782d10606044403280b7015e17e4007820f0ca6318c0cc820f0502060c653826f0df20c1c28981a502a20dba0ccc2cd18c6194c2a38198862b)) (q (ReplayFast.packedGroup 6 0xf9440042e78f7e02fa14dc51f188a1fb428583e509ad09f613e86a084d7083c2ee417ba27e3e9412b8647093504b65008b53072a2dea077c26b01f902fe14d80b503fa03bc0af812b20b23e744628101068a00ec6558887012604b478b8c4d061e0ddc5e4832d078e4b2c01380bf14362a7c54b841d267502fe1e392cb0a62155405a8101004e11b42b386250a2a0ed405f8e0704620e42096c29b020207f40778f9d20b223140af8345016a00ec4438093066604b48a2817b05cd0dde262847285cf07f401d815f20b23e74462915b074614042828c4505ce2f2459c8a36866707f405a803b110e024c0af90591f3a4514167812d03fa2314199817b1e390cce09580270a02141462282ab06ee0cca1f0cbc90662145205bc849016e2ce21a2c0ef198d0a6e187829a82f7009c1ea8f0302f50a6e08080ef068a0e7c19b81fd02be04b482c8f9d118a45148ad82f1027e009c8d7818306e20da41318c1b0d6219049d9802309c211cc0d781d70536093c940845317ba4d742aa84a5091e10241f0933b0146009c5ae8209133e09f44f0931f16490f8621883e1152e2a7454f84bf15250f862c4823107c110c62768ad48813009c0708e1b0b4216241f0806b0d963c448d68ecc87c3357c1618d0a868b07f4077815f025a41647ce88c522b60404013837106d21ac43208c31053614c463f429b8306098c01192450d7a0c5460d824b0742204a077c34500f2316c08080ef22fa140428188ad053503be0808c5b22ba03bc1a280b502b203cc2df91af099d0d161878c5b061a0d121c8ca43148228f42438a38868b03bc039806d020207f4013915d248a22b41b8866518620da4079818318360c5216ac36d04a701cc03681fd01e6060c08581df0fd2111404d850d04561d9a077c30f01dd072e42d818282ff1bcc1b640ef8202114c03c807300da05640fe8027061a07fc0bf80b505aa14042828531045619c48ae9245115a0db425780ef08764e5c3f481cb0367026c18a40ef83fa06cc22280ef021506ce0d7807300da04fc0d9834504a637147598e5709fe3c8405b857e836702d40d9818286db07f421f87a10fd1094e75b8dc50386395a0bfc10118b622b46128370820314cc08082d502c5054e0be85ce8203040429981fd1e3a45f41c84101889a07f403c8f9d02be04ac096810103fe054c819888b0321054e22681ff0be204040fe80791f3a0e7c178844b004e054c89f849f093a191c0bf82cb016a2d2c4438095013e0f846358ad3157e22c4571417f85e2175c311888b06da1fbc7ba8f1518d62a7455f8ae50e2e27520a9c44d03fe17c408084af02a60b2c1298eb482a717c422681ff095e040403c905903fa3e74462815f02560b1c1cf86230c4205fc51f8ddf056639a2080c1fd00f2057c096812b1f3a0bc422685d7020217c40a990330322003c40a854b103e102441941538be201e47ce9059073e113422581fd02a644fc24e88a706da02d4443809501f9054e2f884e300f20e7c178844d0bae009c25788a70c4618840bf815314fe290453091c5150d054e94a84310f1a1cf40a989b5138245544db415382a628d490b8a4282a7218c0a9417fa0b207f47ce88c502be04ac163812d22b6003c6b38887188a13841128f9504921dea0a9ca6302fe13c2080c4e3089a112c29985f10bf201e482c81fd1f3a23140af812b058e04b4013810102a640cc0c8820504061e2c1bbc6930629054e7ce84af1eca44fc24f836d068a191c31180b51a8a146c756853709960dda080c07920b207f47ce88c502be04ac163813f01c2358431181531dda08f46ec8d6102021b1403545a1946a408451f44f789ee0f422c7c56f1a05163619d835514a9162670a82c31b4d161e4d889dc8b0b1b9424e435186a228fa273c4e70b0a2702257c4af1426285c2568a1081cb07c481380e48b0b12d4542457f91be380a2bdc6b90c5d08e64c18b2a841b083411c823b1ab50ece409862f0ace283a034c3b311510016368800500d102662b48098895f12d425742a180420a821adc35b156d0ede30983b6877b130c1de42798af209e22b9c4a5029d156e1ee802711cd15661ee802711a5154e1ee80271185153e1ee8027109d152e1ee80271061135e00984d68a3b080c5e743b5904e17aa1acc6450a39026635b809885371ac42fe40d7876a035a14cc29b05310d061ac889d068227922a1caa1138a12dc54e453f826a09121adc34d06820d6c59e45398652091228bcbe5049d10ae2158429084e245228ac89d15ea2f5c549427984f2495a215c91308562b8a27fcbf7173113ee27d87b3176907ee0fd82bd1d0d07ee0fd8e8689f70aec15c82bd1b910a8e2ab82a2895f12e425743b7876e11ba268cdc11d46350c0a281d31a863aac2688dfe88271c34209859b078513be02687c889ab006c089843f07d505360a2814c89a314ac29f44c9801e208206bc0d7082d05fe1a7817e895f12bc5d144c58546174419944a398f20cc20a6c14d00d1128677e842b084e248a195d307084e4cba06dcc1501b50b7e16e82df065607440ef435d96aa2e141ab8a0282ff0d7453140db82fe24b420e892e81af035c06d4491937a13ea247c80102bd113e22792d2891734ac1188df08657077c195826689031b7c177447b97d23a5223bc23d1a8511c623892fc88eb34241188da48533) (ReplayFast.packedGroup 6 0x15547fc89ca818306c449d806d11ea03144ea89d70d56160c0ed81df0aaa16b406087a30ebe0fe420341df80da167414141db836224ec4d989d50d5601b447a81f30b064f1c8e58f690aaa16744e141b193aa0b944eb81df11ea10b44eb81ef03be23d40d881db13a10b963ff8cc51399094e2c9859f047e275479c88f500da077c49d41b188f206c211fc68b047e40a447a423f8b26167c79c41df834e009c4eb86ab03de160c34b81df13a211e491687870f2216b42aa93690abe27620efc02713ae076e35585830d2e157c4ec936910aa15544e985ad200222ea0d8c1ef0b0610b480641a7884e10a44eb802711e9032e1298244811301b400e81a701120f2c88c880d004e4b54297854518b603cc07b88950d62060c781806d049e01540d8812901964e6422a40cb819613ec1058a94834f01b404483cb2232203401388e1240603ec1be833f027610545d483eb092e24a2044c08900da316c07b801d266d02261788c5b01f603cc07b814f1c460b9429781a720aa18649038089082e1c442a0859703b649d417485c90a35076e07d80f30d3e14bc01392850b2e187c178806d0dfe00841d940898c3e1864036802717a6076c1be84f913f602220d3ce23029e0bc4036837f21d6247c22481a7047e077c5e9826300460dfc29786190c3e0e3c47882750fca30342e482e885cb03dc0368c5b1c46053c17880fb01e6060c1bf90eb123e069c0ef913118c60c5c13d932d1ff60b94166824c862f01b401388ce85ff0c9429f42f5903a2f4211fc23f211211ba171c06d00390b7622093a50b361fec2cb82d58ada20aa15bc08300c90a9625d84370ac213cc348923c842300bc10842a1856e42d214dc00d002a01fa12ad12907d1089e1718226807b0e7c01e409b8b4e026c4f542538afa095211ac531074507f60368027133a109c4cd41d18126433a0d9c35316b906be5a983531401066656684271595033e1dc80ce82f32d545018b7d0a0e2e12039c2dd00e6077a0b9d26d1581026e210809b02e627a419d89f282e70d1c1a98b36819f04e40674101913a04041a1851482cf46145614153865e060a05fcea71bfe08dc6a1409d813a02fc0e8413f9c5208ec992405580aa0d7a098c52d02cd04be10180590049047e0678130817f12641f5409b9576273c19e8ab0811b0bfc17a8aa280f309d4617407381360c9c791826680db04fc07b813f00f2132405f81531522208c26681fd02c204fc079806d00e617a49958079004e147c097812b030606cc14d808d06d6306c08f833282a704fc0ac80bf03fa03cc10781df0306054c0b9413f817e0ddc6634131a5222daa090d2c91429044e23b8ea6821f280c2138a00817f043c07b80bf00c9040e0988234817f043c07881fd017e040c10783d707a215143118243228a13dc0c18f73082a4f3c1524103861e02fc0fe914502be044c095813f06420d040818dc71cb2118474c4113821e03dc032810f01e2043c07b810f0226024c048801b014602fc0fe91450ee20484165845907ce066422a4121821e044c04880bf03fa024c190854c82270c3c0fe8f9d017e043c05191450ee20c841b8854d170e1ac422881350241043e087811303aa03cc7d64113821e07f47dd810f03fa4cac0898405021e07f4307817900e6044c05a8b45035e01e40c181b326c6094c00d92cd004e493c77c85f1152e2a4c54f8a9d0a861fc2129c027108a46bc19541af821e07f4995810f02260b440bc8079021e183c0c181fd00e6044c05a820f168a06cc05f8243004e0584235845507ce07340d783e1235e235c422847a846b161c18b41218f3608d2089c17900f201cc0368121021e02fc0fe802701e6083c46281df0256044c046c5f918c618b404693b7059a269c18a41b38826027c1af4113918a0dc408981af08a105fe01383be82f3043c0324121821e0734090415384c6008a087d1af041e331c0878179016a056405f802700f2188c22a836d0c3a0c3404681fd01e606cc12185411ee64704222410f861a083c1298cc702f205fc05a815903fa03cc0c181df0b7e16740a9810f134a223a129ccc702f202d40ac915d248a06ce05f845506da07f401380f304a6090c0ef87b503661fa20bfc0b502b202fc9b485f10d2e1a6c30582d508a905e6663807902b202fc0fe802702f20c3c1b48371061a188c30e837b08a2116460f81af0a324a142a6850902a505e6663807302b207f40bf830906fa03cc0c181df10be05e20bfccc702b202fc15082cb08b211541e084cf06de0dec0bf43c1817e0b2c22c81190cca19841e0820f02b202fc0fe802701e6060c18a824303be1b0465242a1998e056405f81fd06d20dc41bd845126d21ac45c3872d248a05fc0d7860b0c1214d422282350542034c5ff41a78926069a1a1caad0686272a204c80717a10f96820827b049e4b021dfcec906550d062f883e717a10c860af812f0cee11ca173c6231099066662a88b30cca130411a417986d20c8c0bc817d0642325c1df41018682145205fc19918b602fc080862c839746dc87386131f3d066605f80648227060c0cc854c817f0b9c07b82e700e601b40ac80bf02262c2c0e5411385ce01cc0fe80bf00da01e40ac917d0a1205cc435844702261f9c1c8c20f03bd0a46148802285cf02fc173837783fa057c42e888503050d161078ac68667)))) (q (q (q (ReplayFast.packedGroup 6 0x53601380650ade020a014c0290299096e12d8dac831b1adc826418b804e01b44a84189831606340c48d9c831736340c58eb480f7001c03d428585c60a2213fcc6d16fe3e9213bc0f705ca3cb2137c2db058d054e218802702a5099e16491d6845b024c79b400580622c048b680050e09000600085ec80eb15e403a40d7802e035a115c687045908a635a822a80fb00e403e405180a208a212cc0890105094e1bd83d2846f081c14c40d78012035a119c0b5094505462a28150845b1a4c194422b8c7e4b6a10fc429084e245c0138b1084372c3c58488d708460a32054c387018202a447d41218242109c20d8a0a84230fec1f78eda83eb01b418841eba6fe29c20ebc007004e0caa0dac139241506061d5806482fb001c144415f806e4f4206fc0df097212cc50040df92622e0a029d041049e014c1f240a18512060c2ca827a813308dc384870a812f07dc03683dd00ee01c40ac819d10d5023e1ad808f160e2a8419d8af8811f193c12c834906aa2bd2045c1f700da0dec0ba808b011e057c34a8161086618740c383dd0ade228c2c985950dc2037a047c08b00da0f740478163148a061a047c0970116075404781f7207e05d403681591ff6194c6318099066a09ec14281d68133023c0ac8c63011601b41ee828903ea026204bc08f06c20c3c168408f811605d41bd81f700da0f743118163011e447401b90f3272a31e427e408f811607dc3118161207e0754086808b02ea01b41ee808f0ac60a22047c52f06f62dbc637408b83ee40fc03683dd011e05843168fa103aa022c0c391b10c1207d41dd408b82ea4e54045408f82ea02840ac869502fa023c456812b0669023e0be80a102b21a540ba837b0c3618840478c05012e0cd43498c51030d025e04b8252811f188430d80a102fa01b40fb81590d2a05d41bd8037011e13f40c08253066a1a4c119418182ea04ac196417d80da0f740be85130a0a172462c86b7030d05f6050806d03ee40fc18782a70536056434a818304ee31448d9415382a6086c4894153883e10a4569412b84de060a050d059061e07dc1bd806d02564914050827f008d04ae0fb903f1ec204ac16380a081e7129c2568a848143442c7b0812b045a4164187817503ee01b41ee81870d6e02844568627066a0cc430486070e82060c0a9824b0742146a050c06d07ba1adc1bd85f50bca186c3eb88690489022e086833480eb09c49a7406f80ca001e1718006808f11fc0f540459c0e097c6bb400780de0114050806d01ee02240be84df1c9e060473d838d1bfa011c7428d871d1e38a44578527005e22e473f808b075a1d4c3648707000e087c147821280df028407b80fb01e601bc03a8211036a081c8c9809f13f1088e0138a2c8423011405080f7011238a40c0ce8f1b0e37f40c0852704222ca438041b5a5863a120bec0a117f90576115850d02d501160c1817d02ba01d403780fb226a455c079808904da12147d0804482fb057403a806f01f644d48ab820301e6022428685130a0a41441158bb304da0c7421e8c6f0eb105760448485011201bc07d80f7014201d40da85e9020639c2022c20313921ac418e8cb9087a0112050c2f100da03ec079806f0112009c10780a10d620d0c49b8129072e0464303834f06820c542ab83d305550286036833f0306083c17880fb01e601bc03a80890142057413884850c5a179409482a916320c84133415d81420bc4044802719e20c52050c06d05e2022419c80270fda0bc404480a1090a01b407b834c814301d4036833f00de03ec07982f10c0200940c18223004e1fb407b9135011205f421e80a102ba31bc2fa8bc0869f0bc4358834313922fc4094434d849a0dac42443478b1a43e21a1c60d1d8d0d062f982cc867f0bc41018207001e1f6440f875710350cf63a78ea886731214094429780da0a5a113c6910d120ffc11343338462387a197cfa119e22722190c01b001609243b343179e2e2e3c16d8fab102209d41d5407d809e0f2403e42fd8a8a0f1c2b842f581120a22040c60d0c5101fe03f806d01010ba60a288e485cb2e743bb42df806e478437080f509f90b6634484c6856f02d417a4283816a20745ea42798a62246a129c32504f2091211fc8051159086655f80ad13ed085e1a7834d018107ae16f804483bf009c1ee85b30a620f1c2a285cb0a3627ec234919b0785076e01383dd0c3a0ce4451836a834f19c41928c24830f01b414440c1830e24ec03680c10511061e06089d703b627540c389d90d4e07bc4d989cb0736077a060c9cd01821a720c3c9cd03d626cc0ed89d501821ffc358880709f233a44e38245024a0bf4301860b13a2086439382d9042e061c2b783ab13ae0194355805d034e3fda0c3c0c10d6207ac4d984f9138e0bf409285f103b6275461284a5047e1e143768187224508fe0f581db13aa3f8c4e54219824a1dac377846522460e9402e80650c3a0f520f5c9b303b6275406087ff08f227444e686b1100e182c27c8245138e0dfc62182191385069e0ed81a713a9077e182838883b7060c4e691af1fbe275c2b7821483630bc415b40c1939a1ffc66289d70362076c4eb868b00da23d412989cf084a3efc06041b183be275c49d81b1235e23d411f89cf084a07ac34b857b05e2160c93589ca83b724ec0d881db047e273a0edc93b136606c48d788f500c2) (ReplayFast.packedGroup 6 0xc3203ecac1004e2432027cea9009e01f4226811101f603fc17181ad0896316c06d936f02a642ec424833902f612bc75a411183fe007207fc277009d01f602782e3009e03ec62d807d09de03fc11282c681ff371c0e980fe80fb013c6e380fb18b600e405a8277044a01f475581d3108a070c07f8e53009a0b6c0ae807a80fb340c06d404f81f6316c316844d2726013c0eb8cbb01b5013e07d8c5b0c5a11349c98dc70be2112c7d08039016a3a8c7358ea5028e04441e4804f039601f45af83e9127d044662d820b1b8d03ee07d83c9022103ee8be85030a6608dc12a8ea90072128407d819884ab45f429980390a6218b400e806d1f7e1a2c9bd42378072027e013809e84173a9c74d8e6b04160aec0189222844b4d8c00e415d80e2056c1128273041e01dc0ae420b9d4e08ec73540ff81fe3a9a07dc0f7109203ec036807f23d2480c1868257064e0b3c00e82a90415012e0258eb880f701ec03f40178012005c00a92ab118d01de038807711a108c611880270b4a3c5c0e281cd00ca0ecc19d933684633c5c17a806484570964032422789760992103cd6f04ba36b20abc027051904f65a6841f1231046e08d891d1242249c47b83db026b0d5c292411b883e27f45b6888916e5042e05886df068903ce07983c31501027e2c9937a808f0ab402384fa807f027c0bd8c6c80532efc8464021989a046c81b8119016203c407c806d004e00841e683c7007614c401480b5059e0b449b8831706ee064495f803f030608dc08584d107c2386a085c3410216054c99d410b88da096c676933b028a032201fc13504560602014cc4d023640dc08c80b101e203e401083cd078e00ec1568337068a0d9c0d2836108a6042c09e82cd05e2060c78b802904e20b62014c2630046064401f80b1030a01b401d85310aaa1d9c32e85830d264abc3de90450052054c99d8254805301b40138157040e089c6ea933b00523572113c0c916ba13940f688ab1742215c5d242079dc6359470c82311c35055e77284eb019104f610386df2301046e6268c890076046407c826b023601b401383cd078e14c40328f1703060c541d2925d24c2303208cc1571899008662683c721d600841139087050d008662683c7231614c496586590d2e447c34581190d2e034c036862b06160d1c00b8021016a1bcc09e82a4868f1fe49338caa86830d1c52690f8864b0c2c9db424d8c361fac12640598aa201641a042d9864a06020d8c0270ade06c211cc239117d04a609482d90c5104a601383dd08690206178828926e60204044806481030d9c2f882f1010204a21a6c19b016602c436f833e82670d34099819082970024009814b0bfd0fa60fc90a5016a06440d643e78d6217c4403866887cb3d941f2856d0ace1ee21f2c3d707aa0e7426943e1a6b2022486342d58a02140c16a43d38ff64e921e1c4b314f90cc619882ce86f70914413837a87830a3c76043bf812644121dcc5ef0bc61f9461a43b398b601921d6c01506610eae01383dd0fad0ea607b8064874b098c01187e4838309c494e41b7836e0702179c1b70d090936331865f0489023612683a5001a023451082f314390e9650d8a93049a0be40068a8e8747109c2a940a78ef2029c4328b571232336c1f987830376430a1d0cb83124628045a98acb0d5221b40dd875a854b0d141b74047808e2f22132c2a50d121a1c1324005828a00120b5c2cf05a20c2c0b5439b80da26021cbd36f1e690e3e01b819b12e90e3621792e6871307e443082cf06ee00920f3c67106d2190433441e58182079c0f2890c87070e0c192422f9bea08bc11d8e10841f083c5cd416b841e05aa0aec20f02b90e1e107923a812f083c04b41df841e077a1c1c20f08710c5e1078316865f083c19741db841e076a17fc20f05fd01ce1078072808f083c023437f841e303a03cc20f00f10a8e10782a285cf083c173437d841e14e21bcc20f06f1091e10782468343083c0d0422b841e08aa057c20f015d05be107816e86f7083c4ff4243841e090a1bbc20f0aad0676107819c86db083c2bb435b841e2d3a1a9c20f13f50d3e1078c90869b083c6504349841e307a1a1c20f0ec90d06107851c867f083c5c74033841e00ca19dc20f0d990ce610786be866b083c34c4331841e18c2195c20f17510ca610784da8643083c23f431d841e117a085c20f02150c36107843285fb083c1d542c9841e0ea2122c20f04890a7e0b68656853b083c359863f09b909968818437261d041e02781068037083c1028264801b20a410782fd05922f0c7e2830d0c1a01b41ee829f011e0a742e491d7001a006c19485470a5e187c28d8b6902c627ec5d88c5b07ed0a7e14f830d0c1a01b418e854905110c765e1860d00da0f747eb831c853f3f1414f82fd17860c3403683dd0bea0ca42a383210a361f942bc909320aa3e6a194c30d0c1a01b41c14321841e151c610838e863b228c14442fd861a183417e808b227a1a3217ec2c910520daa172c08b06d50b26164840482cf27bc0b342c99f8a0b2414ec60d061a01b414e416781820fb40b342dfa67a29bc2598a6a8303083c0c042c78656009c88642ab8b3e1664440832a854f182c8814299841e0b7a147ced507ea3b92113c03b27a1032e1078c6104da004c11380ca851b14c417e4277841e09da0a8c59302a2421a04cc53b0131)) (q (ReplayFast.packedGroup 6 0x42847b041278cba0a1a091c6b7081d0416144810514c104860fc81cf035104160828065000e29b2082ca6d020a29e417891af1506152c02f87af05ba386a082c2f1031646bc541847900be47ba07dcf331dd103ce2d887810301031601383dd0c3a228a052cffb065d022e0a981b3024101de1c0808b030a2b8c25a807681172b040c388eb0182022c0798ae6811703040c3896901162b6c2a7900b15c611e406280a5094a0f9c00840f381e640dc57140f38966031203bcac101162b6c0c3896908f23f2403b80c481d712e443f408b81d62b3407d8ae3011603cc51685670ada153c5608305018a1294144800700ca188c2598b8b15cd03ce343868b02fa0602045c60b01f62b8c045936901e62b9c49b82f1092a2b02079c60b26d22b9c07d8ae301e61a1c61f8ac115c212a406282f10602121454f40fba06e03ce06081e301e62b9c560817301f62aac17d812315c612c40824123896e031207dc0f315ce03045608ce50e761cc409d82a701f504161138ae081f73c941c68ae081e703040798ac1153e17cc35880fb15c6074c44a8ae105e212ac06240fba17e0a22079ca0715c603045608301096a03168f780c515b611e4075c18712d1031656684e30a9e1ebc045856d07a6054a045c42b000e0f541d8815280ef2b0410b8a9f0b4e05cc5668077246a2aac17c8a2c80ef0bc42a781cd011601dc4b4408b85f617ec555408184961602039cea91d420fbc74c405f894a07a402f8873011601cc1b380c501d60d941b3818301a207e404082a3004e402c0379357055d0206306818304c6008c0a581f9026643dc1b2806d01022fe46dd82eb04ce0b0c74840eb86ce0d940c181f900da009c1318023094a0c4430686b10be203ec10580f301d604cc87b40fb80da00740fc80b101dd03ce03685f10d62183400e818303f2009c1318023094a082c075819101dd03ae0c182210dee0c52039c1e900be060c04580d103f201b401382630046129484f83e91f72002400980eb01e6088418a848126d601ca079c83f062103ae04583a9094a06b40f440c583d2017c8058fcf147d022e02f84a50512021e0c182630046096a02fc0fb0966075c1ee81e9094a07ac079890514be05dc144808b037a07240df8223129e021c52f86a903e215d439b873b0ed21c9402f40878246049c1538a7680bf1d7c36e894f0bf21adc52f837303e220bc53587d50ade1164336845320a629c420c8aa5073a0ed42178a77018a180c52483d908ce06dc075840720ba44bc83090990a7a0e9c043810500be17120dfc30f037d07262fc86b705e206fc11c81b117c106fe2fc837508b200841f141bd83ae07ac0e48288811712940f481d701f612cc0f580f30512297c3548351037a19ec319867d18ea411461c8c3f07b210bc0e48a7714be24140459389129e1cdc39d81270ed21d7c2318cb50faa407453841bd83d603ec259835103d2075c079828914be1aa41b9890503e20f7411281bf27121cec39986dd0ebe0bcc30181bd047e28c47d183f9213229c43ea8a6a847f175c35b92670b2a0914323823e844b075c0e4c1370faa08720dfc1eb01f612cc1a881d701e60a242598a3f120a1adc2c1868114be1aa40f89389037a1cdc39987250e5628ac83c82bd056a06ec0df82d7063629240e48a5084470d5451541eb83ae0a247a781e881f707a481b81d703d203cc7ef8a8714de1adc3ea856f01f5075e0f484a5004e01b442c80f302ee075c4198a85150e109c53781eb0f8e10dc61f83b70d0e089441341eb844632ba0ebc85901e607a425284b314d6009c541806d129e20b40bb8a5f044607b40eb8e1b03d5088e0fc88ca83d307a427384a5272507a650388730921018e515806301d310a4213822311f5018e0318a2b094a288481084c10051018e0608a2b03d2129451484cf01d223ec013806d145a109c45d878d0e7a28843d78baf05e202340318a1f0c1a3ec2074c0e1018228ac05480e90d5e2882074ca2b085207a425283af0f061e1c3aa86db01d242bc0618a25143210541ec840284b717c479a8817072d0966003831e846f0da411b83708287050c10d82091629095e1e8802107a909566738a1a846f3f5426c42258a120b520e1c211051d02761a9809c80d3140403440ff807608b206bc56f01fd0206013808080eb16c403a4015802a035a067c009019d01a6286806881b303dc14c401189c6004401380d9096a043a06cc011094a138c16382250386462c06980270746499c45492bb01b1070e11284e3058e12940088177070e07e401982370c7e332c1de93990a22070a11bc011004e03620e1c1911891004611284e3058e129425082370c7e164c8718f3507be0f74008829d038508de21484b3124d08962148427094e24840138b7c80ef01dc7cd420b84e2095c31e824483ff034c00383b1205e16bc1e881dd99563a7a0ebc00707c9074e3058854839732fc62e41c98c9613e20e1c1c9112105ee6a38e1a82df341412f8d4a82bb14ac77541118af215f417e401b8bca006a07fc5630ad202241ee80ff0c3a020c14d898b0dc2316c35b837b0222470417341118a1e4f4a07fc0890106322c0068ffb014202242b4898b0d6e316c2b183dd02de0f3c0ee4031806200bc6b740fb8b6a16449b79267187e0eac1ce8bee81eb18342ff40db8026002407a80f723c2) (ReplayFast.packedGroup 6 0x32743d187a5188203f43c4873d03c207e49e392fd04310176358812b03cd002e032800785c6025c07b91af000e022402e8027266e335c11d93570015025e00380970bea45f204bc0890c5900b6000800b805a357400382e3007201b400587211d0a03d41cd402d805a357400382e307363a12016c02d1aba001c07b8097066e001c07b8d991d8201b4511894d015a10044dc836106ce295c5278a6f03da220a016cd5d000e0b8c07b802d00da28dc4cc866714461bac15780c71b0500b6016800701ee025a016cd43005a3b0400d8d5f05823262016cd43005a02fc69a8ec10572326205fc0bf05b634b415880ca805b35747608ee9005a0b4c07080e71c2502fe76082d301c2350c75c802d01b202fc6ff80e797da1c2a06cc0270fda044c1eb8ce71445032e01387ed04a902e6013807700da041400083990172032c6738337003a37546ae80d90036189422c90291dc612940a28993204226ba06cc027017201b400e8d5d1baa0414000839902e601b4013814507ae2672065c0b9004e04141428303267502e6013810500ee0ea49968303045e022499940a18c7a19241b7408f828a371a042c027010901be037808d8ade32ea042c14b05c9020e7b7807c80df014403e859300de00dc083884280df035c037407d858e0032037c0510d6e01860068f5d058d01460288c5b1975014635d8fe5009a014492d80270eee441408b40518d763d741e584f5038e3dba026c02724b6020a006c15b1dd20564006802700a2339c04980b9009a003402880610036339c2d985b101963b04775933b176e3752030c15904ee0132028c159009a09dc02681590306009c0288f1704e60232028c05102b2009c08c8ec080a3375400d8eeb0a521d243838eeb2676338a026c04d00a201bc0324051801a013403080850a8e014403e932d004e3114046c3450175021603e804d00ca01bc0138c8b014101f6026802707ba01940ac803700de024c28f808502c101860ad8ee8809b056c774804d03623a12026c00d108a339c049802707ba019401b8b69077d0036013840b0036023c0ac80a3001a02340fd82d11215003602684a500c200340f990850f0e1b6c03e80e700ba0594046c2f1009a1294205800d09c605ba030c08f081601342528061001a006c56187af05e20b44046408f809a009c0c19169011d013620585b30036009c1ee80d9009a018479a863f101603cc2538ac8809b0134205801b0b1e2b3a06cc07d000205641cc80270782057c6ae404d809a102c00d807d000212cc77386fd1ba101be0378158809b102c00d85b3004e01342c780f2809b102c00d804d1aba05642b780d8809b013475440f3984e3f0c565407d917a102a030c7cd0306006c04780610ade05340944061811e006c359800d09c6009c1ee82f1267e15942b58beb22d22e2a006c027001a1acc0c187bb011e018480580ba80c315bc565400d8306023c0c6816300c201f4515830505f2259c0068aa880fb009c0c780ba80c3058c0c685b3011e028c01383dd0b46288403e8abf1586063c8c780c103ca018407386d90de20d2c556925b01e5063e14b81b080c301847df895c82c706340b1816f8ade4cfa0b1c3c5011d03ce0ec80f282b715542054159811e060a093c01b0b1d023e04780a98ade063204bc8451445023e6cc8127011e025c02f84010001025e04b8a231b3200041cc88d904764cfa04bc0271b324cb442280ab06060cdc054822f264e025a054c8fd20422412047c127004e3664047839918b6000402f80a91dca133403282f105bd049e6cc8127004e0e640008f4f0151049e10a808f8036009c1ee80d7030616540798181102e01940138127001a0c2c047836b108a309c6a141278d6e165402a8159061e049c5ff932c824f009c0934159866a0dac422844f1529053606c8064828307dc1a180ae802300447e4412b86d21984091837f00f249e2080c33702020ee45e8412384920bfa067c36313b501ee6e388e3028a05ba026c6511dc9008e0fa8e9f05dd00060c18ec10002008c62d801d031a061a011c03918b6098c011822f009a01ec03f81232365000676080cf0002029e81d8ee880033b040c1933b05e208c42a3827304ea09b429882630046029c48d861d05920bf463c8001265a0a9467340db85b60eb4601400180360a246ae8dd501c23bac0ae8ee30efe1c1437382c3028a0002053c2f10462151c139827504da14c41318023004e036c30e856f0592029c093cc271ab9029e01382f11ec24d8c05340db804e006c9968ce700420d148b48236819f0ecc106409781464cb44228d5d050a060c00e815b02b204ac0138595041e0e0c1918c810a06025c17e87ba812f0564359836f06d6025c0ce82cb0f39029635b80c51eb901c6138837c80af06440678057006606840a0400b8026002c03d406f81b6076200dc62300de006c0a6406f8c4601c4037828880e3006c311822a803701b41ee8623003601c40b1803700fe1b845b4918e80e3188c03280d705e9006e311816300e2187c00d800d0149006e311856f0ace322c03683dd0036049c1dd407380e63dfc19e418b85da0b3a0bec6a70966104209ac13525ce120c83f417392863b82080c1010c82040a0aac21d004e4d5a0a5c28907ba133412d413b86022f14272818e814f055406f83a1267e029c3d789f08267))) (q (q (ReplayFast.packedGroup 6 0xb4c0fa40759d76381c291809880cf004c1b840639a9608f475c40138be2004c00880b50811004e009800b187a060c06886c106d20b2c0318fa5060610540338661235e0bf4038c001004e00b470d4067a35e000416388071849018e005818301a2004c61e827b06d20b2c360830b1e06004400383d50016009c30e82fd0692207413c84588027001c81e91af0016000403680270c8217c40c180ef106a2f44067869704e2072c15586bc8023009c0098010809f44945bf829504a5004e8d78001058e002c178800700da004c50692a9007e266c5a98a010d5a4bf439d87350dea1cc438a806300ce01c45c1813516f6098406f80ad0482013a038c067002600fc5a986ad000e2834439812c80cf00fc5654063835e2b2a01fc4270001004e26480a300160bc40008007004e109c0fe931707261ab439d87350dea1c54009803f007602cc0cc810f035e04b41308241009e0fec6a78dcb028a3b0a027c197260a2c3c61691248027034c00080270026024404a80b1279e0664209812d0d26419a01fc00b00024c5c17881fd07261ccc3958427004e066405e804f027200fa027c0d303f20cfc22e817702e2196474b812f0a2d00fe000842716ee02f40fc80270332002c98b82f103fa0e4c39b87250e66034c0e686df165e181482e828b009e43ac20a8053063a09fc116803e809f1ab41b980a303a22ba42c5826905e6226c5a0404b8002009c04d404586422202021c0f101660d340858bc680831adc06a4031866635b2017c041005e3ebc0184041809e352c071823d0a4e46640478eae8063013c05188490aaa0f54675855d008900be0518849009e352c071823d005e019c0208043008a33ac74e401f810e009c8b240118512007c0258b550022280c5c086af00c62df2008c001000e012c5c0801f16fa07e4163817f0cb202cc0588acd002205c40ba812f1686145c8118aea8023012c01880ed066e0042018c04b00e22e1403a806d000e00044ce8b55006207e40bf819b00220d545664075803e2df40388b850c6a012c5c086a7094a24940f984a100ee1fcc2448b7107b2105457580c300e901de0258b8103e606ec03ac17d015601da038c4cd1406012c5c0801f16fa2b34056829f16a9012e025807080c70e5403b401f803e018c038ca071709018e00f804ba06e061c4ce803116a9007e5aa801f00962e141aa80768097007c19b84c10c7e13a200fc01f170210a4070804b170a052c4388a028097007c3e88b80803f24945aa801f170a42fc025401f924a01b44ce8001003e07e40bb84c303560cdc206801183f201b44ce8001000e154c5c082c702fe00441c380b3016206d2025c4c10c7e012c19b84e880972d54025800100222e02025c06d133a2e0423c81d316f100c6501801f03da1aa4327835d1e021cec05c80eb1249007e0f686a90c9e0d74780873b0dea1e2439b86ed1406007c0bc80311702219c25b9047027611e40ca834b03762c445bc8147028a2d0c2fc82a7086e1154072906b124a001c0ee4031803e193c0bc84bb2725007e50180ad00ed006e005801f00c621240188075003601ec0448007207a43a40008027016a09640c1861d0c4a0a0c088818100e2220432180bf095e133c0bd4031803e006c031800700f6000401380b704b2386a00fc01b00c6212403d8007207a02d406980690306015420a8b5104963f1c44092208037001c031884900f6022481e90e9055a007c0c18f7300620154124804b0302006c246404b809602dc94b90171c0d007e000801f058d018e03d8001000e018c06580e701b20c7c92740e783061874312807106bd0366000825902a5032e031801b059d02fe141823302cd018e0448007207a43a405f801f00c62ce4063c027000201b40dc912903fe288a031c0c1004e01dc178800700da2ce44a28063144204940c484bc817f001c03d80891672287203dc00701de08040368e9f207a17ec8748001004e02fc42481c11f4a0c64064808b00f502fe00380ef04023a7c04485fb000202fc0e08fa50632054a05fc00701de08040c18001049e054a044c007207a43a4000802701123c0c00582db23ba33ac196884905ee01dc05f801b0cdd02fe053842713d5029e4248eb91a9608f404bc0e914550226003818305ee0c0c0c190eb000201ae4248152805b001c59c402b8002001c1ea82c6802f0c742294005800e0f52000c001000a384a000c00b002e00041568dd5057e3aa41618eeb0566397c2e4921904de042419f4005802e00041568dd50566397c1618eeb000a3ba40038d5d0056029c07080e701e20b4c07c810c802f37540038d5d005600140538ee90a4e084c38286d101c23b8c0a2806a8003001c6cc80011aba4cb41818e1300820014774823d01c24f2436987990ab9000600b8001000a038401680fb0e0a1b440358dd5028a3b8a00bc005000e029c66f40058016001c00b83990002188c0ae8ee31aba3bac6ea82c30009007e003831e802f3b0400580070c4605746ae8eeb002e06146ea82c305d23b8a00bc08901f2007c8988016803f001c005808901f23b0431182f1094a017c0e1933b06da3dd47b3823108ae0caa00bc00b000e0bc405c855500da4aa423880f9002e16a43d186f50f124f1c4c889f714be2afc00f933b064a2c0a044c00b000e155417880b91b3215cc711836d0b52) (ReplayFast.packedGroup 6 0x16cc00b80da800f01942058623059e019420586231792087c587400180ca00ac008806508160004003401180ca102c00b8065081618742b185690d6e00a4006801f0b620ca40088311004a0db47a5938700f9009600986231812377417781cd038a07540578417008e086a008c40b0b621adc012834f0021009620580650c460c2c014861d001a144c1b682c703160092014c06508161aec78c81c5189a3f9492d85b1002e00a418580650816188c62b8330805316c430e862306220bbc9748378804f00a4013402d8b260292012c7d502a100662d881de800300042b780048003001400086b7052e07dc00c802501ae018200cc29700fa1adc28785931eba105c7ce8140800300640d6801f052e000200cc08506ce00ac0d681f7035205d4187836a800300040fb8019061200b40c1400183ee00041b58175005606a2000c1ad026600dc006809f000100c66a78d0507fa3572015c005030600ac2ca818d0152076c062807d06160152017c1830b2a063418781da805b015403e402b833e0012000c001028500a6000811a804f000409e402580020e3a011c291048d008600081368037000437040178522291200ac001184d004e148882680230a44402400f80024de2005c2910591001e00080ba800b00041444003921e0006002800f0002001c07880131efe000c108801507e23afa001c003206e000400381530016107421380f10026003c01384cd034a2e4c039835516b9002e00380f100263dfc00190370002054c005806d004e0324178801103de106c5c684a7002a13345ca885716b90056007800104223b12009c003000e02c40598013001e07e400a40118006004c0088017099a0f9a00bc027000640dc0008ba516ba000c81b8001000e054c07880b10166004c03680270192003c0fc800b05e207b442b8ba1002b05dc2618585063a006a003c00f000607e400380fd029e388c0668cd4801f000c0fc800701de003c10282030026093c0c1400f8022003c008800303f2002c003806d07aa0054223844d002e02c40d2819b016a00cc078804307120c4200bc011000e0f5400190370002009c5068e1b0cfe00b200ac00303f2001c00a812101f90056008800707aa0e7c0028003206e07e407880b10002001c0138e1b00b22ce2009c003206e000469e85590836156a002c01103061f7c002400f81e2000c05880b303f2002c0038623001e055c02c824300ad003e001800b000e060c31180f1016202cc0fc825703ea183402186df0442047a002c00303f2001c76480b1001602cc069806d03063dcc20a90eb002a01640c88043049e0ddc188805506c209fa001c013000a002c03680f901e2060c00780030622183400b8371049a017200bc00b0306004c007800300da0c440108017007900860808102802f002c00280030306004c00791af0c46004401182b7002e32ac20a8001004e09f41048152802f46bc000802708b2115477a8bc904fa32c420a40038026003c00280030042005c00880238306002c003806d0ada31e40c0814906b20e9200bc0030026003c00291af0002009c01e8011002e022a010c00300160c2c0c1801300aa008c01e800501e203e4005862300420b3c33b816a804746bc025401780160c2c0c180f101f201b4034805506be3dcc3cf824b002a17dc12982ce8007002c18580031e060b2c002800704ae0042001c0050006008c0c18cab082a46bc0158005004600ec00582cb0026003c07880f9004a024c07f81a70c2a005a012c003004e1fd418a4023804a000e00582cb06160014010801b1e06000a00dc00707a20042001c00b00260b2c00380310a8a002c00980050596008430e82c5055a003c0c180070006122c01a80111ec615b42db835b11020e941b780a106da0202001c5450022002c009800505960084156813122c61eac3a387a70e3e16ec30e800f000e15b41ad836f06260a4c1508003071611d2009c05f0036004c0138105000a028c8d7800100da109c52f894f137e2a143568197167e28fc1b18a50803700048d78097000a4aac0138e1b01a6055408280a300da109c52f894f137e1ab41ca8197167e03e40c18a7d147e29443cf804e8027193c8d784e700da46bc95480130482193c0138105000a028c00582f1000200a42138a5f14561c4c2ba40138c9e001405191af00160bc403692a90026297c4df83570aea1cec37a8115032629440b4816d14fa192c62a91248027009c01f8104800b0004013801b020a109c009800b000a006c0118bbf00da46bc9548027020a15541788a5f150a22ac33e84e70709008e005801b002646bc1788a21145628bc06392390181006e008800f005e006c0c1800502ae004c8d7800121d60dc4035800b0c3a1894003826d022209c402280228037002c002861d0c4a004c00d805b0306048c1b7405b800a001c007800b00360044009903d06de31e462a402f80160014311845908aa004c8d7800119664d6a002c0130016001408e80250026000400d801102063ae40178d8c807b001c0314025800e0f5c00840058022002c00280070036004c1b78183207a22b462a8249049603bc41a91af000e002c00d83030fea0b1481e8e9f007a01c402d831909aa0092002c06700ee001c03a8011235e00040028ceb014d01de009810280eb004c0818067000e002c6a58eb900ea)) (q (ReplayFast.packedGroup 3 0x60a00bc00700c900462058001002e188c00d88490b6200442b7807d003a4dd417e401d988e08a463d40118002006c00b88490b62060c127835f05c2081c06e85b30faa43ac0298617013a0e441a9845b00f20044880862326223c9401180190a422f8c2e3838b0e8a1dbc22c81450cc2068c23e84e3060d006e00b8f15005a3e9200bc0650023000406b8001000e1f5478a8849002200bc00e4011800e1f54006800100a204fc010400f850201f2003c001000e00e4711800101ae006c020400780fe0124007804d01050006003806f0001001e13b8001881615bc032802b000200340c183c50b2a001c032840b0a8e) (q (ReplayFast.packedGroup 2 0x9a003c56f0002003a001c08d002d000600d87d500024f3400880030019000600d87d5001a0044001925b003600743ea80070022000400a818321d600c400d87d5046a006400486d522d50076006801b0faa0044001c00308522b2a00dc011001a006c001841f1589006e2b78011001a4dbc12881530886) (ReplayFast.packedGroup 0 0x142058127000e00342d880030002158c2b4861d05fa002c81b88930026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29824 : (runProg 6 (evenMask 217) (s29824,get4 s29824 0) p29824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h18 h36 h38 h54 h74 h82 h84 h86 h88 h96 h104 h106 h108 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s29824 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4138,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z793 79),(R Z5153 u36 36),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1942 38),(R (R Z6096 u54 54) u118 118),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u106 Z3011 106),(R Z7348 u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4426 u96 96),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5306 u84 84),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R (R Z2268 u36 36) u42 42) u60 60),Z6492,(R (R (R Z2268 u36 36) u42 42) u60 60),(R (R (R Z2268 u36 36) u42 42) u60 60)⟩,⟨(R u63 Z3241 63),(R (R Z7668 u104 104) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4776 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1406,(R Z5537 u96 96),Z1406,Z1406⟩,⟨(R u113 Z2525 113),Z6719,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3489⟩,⟨⟨(R u79 Z660 79),(R Z4981 u36 36),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1627 u24 24),(R Z5783 u36 36),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2750 u118 118),(R (R Z6944 u54 54) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4214 u36 36) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z960,(R (R (R Z5197 u84 84) u86 86) u96 96),Z960,Z960⟩,⟨Z2038,(R (R Z6152 u74 74) u108 108),Z2038,Z2038⟩,⟨(R u124 Z3110 124),Z7423,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z244,(R (R Z4514 u36 36) u96 96),Z244,Z244⟩,⟨Z1280,(R Z5339 u86 86),Z1280,Z1280⟩,⟨Z2345,Z6566,Z2345,Z2345⟩,⟨(R u127 Z3263 127),(R (R Z7710 u54 54) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4863 u36 36),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1479,Z5577,Z1479,Z1479⟩,⟨Z2541,Z6782,Z2541,Z2541⟩,Z3560⟩,⟨⟨Z712,Z5030,Z712,Z712⟩,⟨(R u106 Z1758 106),Z5863,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2855,(R Z7053 u74 74),Z2855,Z2855⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4274 u36 36) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,(R Z5232 u84 84),Z1023,Z1023⟩,⟨Z2121,Z6283,Z2121,Z2121⟩,⟨(R u127 Z3154 127),Z7483,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z300,(R Z4576 u36 36),Z300,Z300⟩,⟨(R u18 Z1306 18),(R (R Z5370 u86 86) u96 96),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u106 Z2380 106),(R (R Z6623 u54 54) u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3319,(R (R (R Z7752 u54 54) u104 104) u118 118),Z3319,Z3319⟩⟩,⟨⟨Z578,Z4917,Z578,Z578⟩,⟨Z1505,(R Z5668 u36 36),Z1505,Z1505⟩,⟨(R u113 Z2621 113),Z6828,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3632⟩,⟨⟨(R u15 Z741 15),(R Z5072 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1814,Z5990,Z1814,Z1814⟩,⟨(R u49 Z2932 49),(R (R Z7121 u74 74) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z3982 u84 84)⟩⟩,⟨⟨⟨Z158,Z4346,Z158,Z158⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R Z5265 u84 84) u96 96),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2204,(R Z6432 u108 108),Z2204,Z2204⟩,⟨Z3213,(R Z7617 u104 104),Z3213,Z3213⟩⟩,⟨⟨Z353,Z4692,Z353,Z353⟩,⟨Z1375,(R Z5409 u86 86),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6668 u54 54) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3412,(R (R Z7824 u104 104) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4944 u86 86),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1532,(R Z5740 u96 96),Z1532,Z1532⟩,⟨(R (R Z2673 u36 36) u60 60),(R Z6874 u108 108),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,Z3697⟩,⟨⟨Z758,Z5112,Z758,Z758⟩,⟨Z1912,Z6028,Z1912,Z1912⟩,⟨(R (R Z2991 u42 42) u60 60),Z7295,(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4152 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 Z875 18),Z5168,(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z2002,(R Z6118 u74 74),Z2002,Z2002⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z7360 u54 54) u118 118),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4450,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5316 u86 86) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2319,(R (R Z6528 u54 54) u118 118),Z2319,Z2319⟩,⟨(R u127 Z3249 127),(R Z7679 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4783 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1423,(R Z5543 u36 36),Z1423,Z1423⟩,⟨(R u113 Z2529 113),(R Z6738 u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3498⟩,⟨⟨Z688,Z4998,Z688,Z688⟩,⟨(R Z1631 u24 24),Z5825,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 Z2814 63),(R Z6987 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4232 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R (R Z5203 u84 84) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z2045 38),(R (R (R Z6164 u54 54) u74 74) u118 118),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u124 Z3119 124),(R (R Z7432 u54 54) u118 118),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4530 u96 96),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1286,(R Z5348 u86 86),Z1286,Z1286⟩,⟨Z2351,Z6579,Z2351,Z2351⟩,⟨(R u63 Z3268 63),(R (R (R Z7716 u54 54) u104 104) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4877,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1491,(R (R Z5598 u36 36) u96 96),Z1491,Z1491⟩,⟨(R u49 Z2549 49),Z6806,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3585⟩,⟨⟨(R Z719 u74 74),Z5043,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1786 u36 36),Z5930,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2882 u24 24) u54 54),(R Z7070 u74 74),(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4294 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1063,(R Z5243 u84 84),Z1063,Z1063⟩,⟨(R u106 Z2168 106),Z6292,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3165 127),(R Z7571 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4626,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1321,(R (R Z5377 u36 36) u86 86),Z1321,Z1321⟩,⟨(R u106 Z2387 106),(R (R Z6636 u104 104) u108 108),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3328,(R (R Z7768 u54 54) u118 118),Z3328,Z3328⟩⟩,⟨⟨Z583,(R Z4924 u84 84),Z583,Z583⟩,⟨Z1509,Z5702,Z1509,Z1509⟩,⟨(R u113 Z2632 113),Z6836,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3641⟩,⟨⟨(R u79 Z745 79),(R Z5076 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1848,Z5999,Z1848,Z1848⟩,⟨(R u113 Z2947 113),(R Z7127 u74 74),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4008 u96 96)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4370,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1153 u24 24),(R (R Z5272 u36 36) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2229,Z6446,Z2229,Z2229⟩,⟨(R Z3224 u118 118),(R (R Z7628 u54 54) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z377 u24 24),Z4718,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1389,(R Z5469 u36 36),Z1389,Z1389⟩,⟨Z2478,(R (R (R Z6682 u54 54) u108 108) u118 118),Z2478,Z2478⟩,⟨Z3420,(R (R (R Z7830 u54 54) u104 104) u118 118),Z3420,Z3420⟩⟩,⟨⟨Z618,(R Z4949 u86 86),Z618,Z618⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5751 u96 96),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u124 Z2684 124),(R (R Z6879 u54 54) u118 118),(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3719⟩,⟨⟨(R u15 Z762 15),Z5130,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1920 u102 102),Z6050,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u106 Z2997 106),Z7303,(R u106 Z2997 106),(R u106 Z2997 106)⟩,(R Z4078 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4174,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u18 (R Z887 u17 17) 18),Z5183,(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R Z2024 u104 104),(R Z6130 u74 74),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3057 127),(R Z7380 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4472 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1259 u17 17),(R Z5328 u86 86),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2329,(R Z6544 u104 104),Z2329,Z2329⟩,⟨(R u127 Z3253 127),(R (R Z7687 u54 54) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4791 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5548 u36 36),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u113 Z2533 113),Z6767,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3517⟩,⟨⟨Z694,(R Z5008 u96 96),Z694,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5832,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2837 127),(R (R Z7007 u54 54) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3773⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4242 u84 84),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z973 18),(R Z5218 u84 84),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R Z2104 u42 42),Z6244,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u124 (R Z3123 u108 108) 124),Z7441,(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨Z275,(R Z4542 u96 96),Z275,Z275⟩,⟨(R u18 Z1293 18),(R Z5355 u86 86),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2358,Z6591,Z2358,Z2358⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7726 u108 108),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4889,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1496,Z5628,Z1496,Z1496⟩,⟨(R u113 Z2570 113),Z6820,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3613⟩,⟨⟨(R u15 Z726 15),Z5053,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1796,(R Z5958 u74 74),Z1796,Z1796⟩,⟨(R u88 Z2892 88),(R (R Z7100 u74 74) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4310 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1070 u86 86),(R Z5254 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R Z6343 u54 54) u118 118),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨Z3196,Z7577,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z334 79),Z4636,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1340 u74 74) u82 82),(R Z5391 u86 86),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨Z2401,(R (R (R Z6648 u54 54) u104 104) u118 118),Z2401,Z2401⟩,⟨Z3357,(R (R Z7794 u54 54) u118 118),Z3357,Z3357⟩⟩,⟨⟨Z588,(R Z4934 u84 84),Z588,Z588⟩,⟨Z1513,(R (R Z5712 u36 36) u96 96),Z1513,Z1513⟩,⟨(R u113 Z2636 113),(R Z6851 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3649⟩,⟨⟨(R u79 Z749 79),(R Z5082 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6008,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2956 113),(R (R Z7154 u74 74) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4034⟩⟩,⟨⟨⟨Z176,(R Z4384 u36 36),Z176,Z176⟩,⟨(R u88 Z1159 88),(R Z5288 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2237 u108 108),Z6460,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3228 u118 118),(R (R Z7641 u54 54) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4741 u36 36),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1394,Z5515,Z1394,Z1394⟩,⟨(R Z2503 u108 108),(R (R Z6695 u54 54) u118 118),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3452,(R (R (R Z7848 u54 54) u108 108) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z645 79),(R Z4968 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5765 u36 36),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R Z2696 u84 84),Z6917,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3729⟩,⟨⟨(R u15 Z766 15),(R (R Z5138 u36 36) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1926 38),Z6068,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u124 (R u106 Z3003 106) 124),Z7322,(R u124 (R u106 Z3003 106) 124),(R u124 (R u106 Z3003 106) 124)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4198 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,(R (R Z5193 u84 84) u86 86),Z922,Z922⟩,⟨Z2029,(R (R Z6142 u74 74) u104 104),Z2029,Z2029⟩,⟨(R u124 Z3099 124),(R (R (R Z7390 u54 54) u108 108) u118 118),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4494,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1267,(R Z5334 u86 86),Z1267,Z1267⟩,⟨Z2341,Z6559,Z2341,Z2341⟩,⟨(R u127 Z3258 127),(R (R Z7695 u54 54) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4849 u36 36) u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1465,Z5563,Z1465,Z1465⟩,⟨(R u113 Z2537 113),Z6775,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3536⟩,⟨⟨Z705,(R Z5016 u36 36),Z705,Z705⟩,⟨Z1712,Z5854,Z1712,Z1712⟩,⟨(R u127 Z2847 127),(R (R (R Z7020 u54 54) u104 104) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4262 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u18 Z984 18),(R Z5227 u84 84),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u106 Z2112 106),Z6260,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3140 63),(R (R Z7466 u54 54) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4558 u36 36),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u18 Z1299 18),(R (R (R Z5363 u36 36) u86 86) u96 96),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u38 Z2368 38),Z6608,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7730 u54 54) u118 118),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4904 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1501,(R Z5659 u96 96),Z1501,Z1501⟩,⟨(R u49 Z2597 49),(R Z6824 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3617⟩,⟨⟨(R u15 Z731 15),(R (R Z5063 u36 36) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1800,Z5982,Z1800,Z1800⟩,⟨(R u49 Z2920 49),(R (R Z7111 u74 74) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4328 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1075,(R (R Z5260 u84 84) u96 96),Z1075,Z1075⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z6412,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R Z3201 u54 54),(R (R Z7586 u54 54) u118 118),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z343 79),Z4678,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1366,(R Z5404 u86 86),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6656 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3393,(R (R (R Z7810 u54 54) u108 108) u118 118),Z3393,Z3393⟩⟩,⟨⟨Z599,(R Z4939 u86 86),Z599,Z599⟩,⟨Z1517,(R Z5727 u96 96),Z1517,Z1517⟩,⟨(R (R Z2668 u36 36) u60 60),(R (R Z6864 u104 104) u108 108),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,Z3680⟩,⟨⟨(R u79 Z753 79),(R Z5087 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1871,Z6019,Z1871,Z1871⟩,⟨Z2972,(R (R Z7163 u74 74) u108 108),Z2972,Z2972⟩,(R Z4054 u84 84)⟩⟩,⟨⟨⟨Z185,Z4400,Z185,Z185⟩,⟨Z1171,(R Z5300 u84 84),Z1171,Z1171⟩,⟨Z2249,Z6472,Z2249,Z2249⟩,⟨(R u63 Z3235 63),(R Z7655 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4762,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1399,Z5531,Z1399,Z1399⟩,⟨(R u49 Z2511 49),(R (R Z6710 u54 54) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3462⟩,⟨⟨(R u79 Z656 79),Z4975,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5776 u36 36),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2739 113),Z6935,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3735⟩,⟨⟨(R u79 Z786 79),(R Z5145 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1933 38),(R Z6082 u108 108),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u124 (R u106 Z3007 106) 124),Z7339,(R u124 (R u106 Z3007 106) 124),(R u124 (R u106 Z3007 106) 124)⟩,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4142,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5154 u36 36),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u38 Z1948 38) u54 54),Z6098,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨Z3018,Z7349,Z3018,Z3018⟩⟩,⟨⟨(R Z192 u84 84),(R Z4432 u36 36),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5307 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2300,Z6500,Z2300,Z2300⟩,⟨(R u63 Z3244 63),(R Z7670 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4778 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1408,(R Z5538 u96 96),Z1408,Z1408⟩,⟨(R u113 Z2526 113),Z6721,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3493⟩,⟨⟨Z669,Z4987,Z669,Z669⟩,⟨(R Z1628 u24 24),(R Z5785 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2806,(R Z6975 u104 104),Z2806,Z2806⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4216 u36 36) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,(R (R (R Z5198 u36 36) u84 84) u86 86),Z961,Z961⟩,⟨Z2039,(R Z6159 u74 74),Z2039,Z2039⟩,⟨(R u124 Z3112 124),(R Z7427 u104 104),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨Z247,(R (R Z4516 u36 36) u96 96),Z247,Z247⟩,⟨Z1282,(R (R Z5341 u86 86) u96 96),Z1282,Z1282⟩,⟨Z2347,Z6568,Z2347,Z2347⟩,⟨Z3264,(R (R Z7713 u104 104) u108 108),Z3264,Z3264⟩⟩,⟨⟨Z512,(R Z4864 u36 36),Z512,Z512⟩,⟨Z1481,Z5578,Z1481,Z1481⟩,⟨(R u49 Z2543 49),(R Z6786 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3572⟩,⟨⟨Z713,Z5032,Z713,Z713⟩,⟨(R Z1761 u102 102),Z5865,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2859,(R Z7056 u74 74),Z2859,Z2859⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4276 u36 36) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1025,(R Z5234 u84 84),Z1025,Z1025⟩,⟨Z2128,(R (R Z6286 u54 54) u118 118),Z2128,Z2128⟩,⟨(R u127 Z3162 127),(R (R Z7484 u54 54) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4578 u36 36),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u18 Z1308 18),(R (R Z5372 u86 86) u96 96),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u106 Z2381 106),(R (R Z6624 u54 54) u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3320,(R (R (R Z7761 u54 54) u108 108) u118 118),Z3320,Z3320⟩⟩,⟨⟨Z579,Z4920,Z579,Z579⟩,⟨Z1506,(R Z5669 u36 36),Z1506,Z1506⟩,⟨(R u113 Z2622 113),(R Z6832 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3633⟩,⟨⟨(R u79 Z742 79),(R Z5073 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1815,Z5991,Z1815,Z1815⟩,⟨(R u113 Z2940 113),(R (R Z7123 u74 74) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z3986 u86 86)⟩⟩,⟨⟨⟨Z162,Z4350,Z162,Z162⟩,⟨Z1129,(R (R Z5267 u84 84) u96 96),Z1129,Z1129⟩,⟨Z2212,Z6436,Z2212,Z2212⟩,⟨Z3216,(R Z7618 u108 108),Z3216,Z3216⟩⟩,⟨⟨Z366,Z4694,Z366,Z366⟩,⟨Z1376,(R Z5412 u86 86),Z1376,Z1376⟩,⟨Z2454,Z6672,Z2454,Z2454⟩,⟨Z3413,(R (R (R (R Z7825 u54 54) u104 104) u108 108) u118 118),Z3413,Z3413⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4946 u86 86),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1533,(R Z5743 u96 96),Z1533,Z1533⟩,⟨(R u124 Z2678 124),(R Z6875 u108 108),(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3699⟩,⟨⟨(R u15 Z759 15),Z5114,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1917,(R Z6030 u74 74),Z1917,Z1917⟩,⟨(R u124 Z2992 124),Z7296,(R u124 Z2992 124),(R u124 Z2992 124)⟩,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4158,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u18 Z876 18),Z5169,(R u18 Z876 18),(R u18 Z876 18)⟩,⟨Z2015,(R Z6120 u74 74),Z2015,Z2015⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z7368 u54 54) u118 118),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4454,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1235,(R (R Z5317 u36 36) u86 86),Z1235,Z1235⟩,⟨Z2326,Z6530,Z2326,Z2326⟩,⟨(R u127 Z3250 127),(R (R (R Z7680 u54 54) u108 108) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4785 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u124 Z1424 124),(R Z5545 u36 36),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u113 Z2530 113),(R (R Z6741 u74 74) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3500⟩,⟨⟨Z689,(R (R Z5002 u36 36) u96 96),Z689,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5828,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2815 63),Z6988,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3763⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4234 u84 84),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z967 u84 84),(R (R Z5204 u84 84) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z2046 38),(R Z6166 u74 74),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u124 (R Z3120 u108 108) 124),(R Z7437 u104 104),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4536 u96 96),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1287,(R Z5349 u86 86),Z1287,Z1287⟩,⟨Z2352,Z6580,Z2352,Z2352⟩,⟨(R u63 Z3272 63),(R Z7717 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4878,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1492,(R Z5604 u96 96),Z1492,Z1492⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6808,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3589⟩,⟨⟨(R Z720 u74 74),Z5047,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1787 u36 36),(R Z5934 u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z7079 u74 74),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4298 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1064,(R Z5244 u84 84),Z1064,Z1064⟩,⟨(R u106 Z2170 106),Z6306,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3166 127),(R Z7573 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4628,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1327,(R (R Z5378 u36 36) u86 86),Z1327,Z1327⟩,⟨Z2390,(R Z6640 u104 104),Z2390,Z2390⟩,⟨Z3351,(R (R Z7774 u54 54) u118 118),Z3351,Z3351⟩⟩,⟨⟨Z584,(R (R Z4926 u84 84) u96 96),Z584,Z584⟩,⟨Z1510,Z5704,Z1510,Z1510⟩,⟨(R u113 Z2633 113),(R (R Z6837 u54 54) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3642⟩,⟨⟨(R u79 Z746 79),(R (R Z5077 u86 86) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1854,Z6000,Z1854,Z1854⟩,⟨(R u113 Z2952 113),(R (R (R Z7135 u54 54) u74 74) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4012 u36 36)⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4374,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1154 u24 24),(R (R Z5273 u36 36) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2230,Z6448,Z2230,Z2230⟩,⟨(R Z3225 u118 118),(R Z7636 u104 104),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R Z378 u24 24),Z4726,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1390,(R Z5470 u36 36),Z1390,Z1390⟩,⟨Z2479,(R (R (R Z6683 u54 54) u108 108) u118 118),Z2479,Z2479⟩,⟨Z3432,(R (R (R Z7832 u54 54) u104 104) u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z621 15),(R Z4951 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5762 u36 36),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2685,(R (R Z6881 u54 54) u118 118),Z2685,Z2685⟩,Z3722⟩,⟨⟨(R u15 Z763 15),Z5134,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1922 u102 102),Z6052,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2998,Z7304,Z2998,Z2998⟩,(R Z4082 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4186,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 (R Z888 u17 17) 18),Z5186,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R Z2025 u104 104),(R Z6132 u74 74),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3061 127),(R (R (R Z7381 u54 54) u104 104) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4482,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1260 u17 17),(R (R Z5329 u86 86) u96 96),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2330,Z6546,Z2330,Z2330⟩,⟨(R u127 Z3254 127),Z7689,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4795 u86 86),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1447,(R Z5550 u36 36),Z1447,Z1447⟩,⟨(R u113 Z2534 113),Z6768,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3527⟩,⟨⟨Z695,(R Z5009 u96 96),Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5834,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2840 127),(R Z7009 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4250 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u18 Z974 18),(R Z5222 u84 84),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z2105 u42 42),Z6248,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3124,(R (R Z7442 u54 54) u118 118),Z3124,Z3124⟩⟩,⟨⟨Z284,(R Z4544 u96 96),Z284,Z284⟩,⟨(R u18 Z1296 18),(R Z5359 u86 86),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u38 Z2362 38),(R (R Z6595 u54 54) u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3292 127),Z7727,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4890,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1497,Z5643,Z1497,Z1497⟩,⟨(R u113 Z2575 113),Z6821,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3614⟩,⟨⟨(R u15 Z727 15),(R (R Z5057 u84 84) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1797,(R Z5960 u74 74),Z1797,Z1797⟩,⟨(R u88 Z2903 88),(R (R Z7102 u74 74) u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4314,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1071 u86 86),(R Z5255 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z6404,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R Z3198 u54 54),(R Z7581 u104 104),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z335 79),Z4638,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1341,(R Z5393 u86 86),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6650 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3359,(R Z7799 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z589,(R Z4936 u84 84),Z589,Z589⟩,⟨Z1514,(R (R Z5713 u36 36) u96 96),Z1514,Z1514⟩,⟨Z2645,(R (R Z6854 u54 54) u118 118),Z2645,Z2645⟩,Z3651⟩,⟨⟨(R u79 Z750 79),(R Z5083 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1868 u108 108),(R Z6011 u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2958 113),(R (R Z7155 u74 74) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4038⟩⟩,⟨⟨⟨Z178,Z4390,Z178,Z178⟩,⟨(R u88 Z1161 88),(R Z5289 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2238 u108 108),(R Z6466 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3229 u118 118),Z7642,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4751 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1395,Z5517,Z1395,Z1395⟩,⟨(R Z2504 u104 104),(R (R Z6696 u54 54) u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3455,(R (R Z7849 u54 54) u118 118),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z646 79),(R Z4969 u36 36),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5767 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2700,Z6920,Z2700,Z2700⟩,Z3730⟩,⟨⟨(R u15 Z767 15),(R Z5140 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1928 38),(R Z6076 u104 104),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u124 Z3004 124),Z7332,(R u124 Z3004 124),(R u124 Z3004 124)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4202 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,(R (R Z5194 u84 84) u86 86),Z926,Z926⟩,⟨(R u38 Z2032 38),(R (R Z6144 u74 74) u104 104),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u124 Z3101 124),Z7392,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u65 Z237 65),Z4498,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1268,(R Z5335 u86 86),Z1268,Z1268⟩,⟨Z2342,(R (R Z6562 u54 54) u118 118),Z2342,Z2342⟩,⟨(R u127 Z3259 127),(R Z7698 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4855 u96 96),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1470,Z5573,Z1470,Z1470⟩,⟨(R u113 Z2538 113),Z6776,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3538⟩,⟨⟨Z706,(R Z5017 u36 36),Z706,Z706⟩,⟨(R (R Z1736 u36 36) u42 42),Z5856,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2849 127),(R (R (R Z7029 u54 54) u108 108) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4266 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u18 Z985 18),(R Z5229 u84 84),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u106 Z2113 106),Z6264,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3151 127),(R (R (R Z7472 u54 54) u104 104) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4560 u36 36),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u18 Z1302 18),(R (R Z5365 u86 86) u96 96),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u106 Z2375 106),(R Z6612 u108 108),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3298 127),(R (R Z7732 u54 54) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4905 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1502,(R Z5660 u96 96),Z1502,Z1502⟩,⟨(R u49 Z2598 49),Z6825,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3618⟩,⟨⟨(R u15 Z732 15),(R Z5067 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,Z5984,Z1808,Z1808⟩,⟨(R u49 Z2921 49),(R (R (R Z7116 u54 54) u74 74) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3879⟩⟩,⟨⟨⟨Z139,(R Z4330 u36 36),Z139,Z139⟩,⟨(R u18 Z1081 18),(R (R Z5262 u84 84) u96 96),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2189,Z6416,Z2189,Z2189⟩,⟨(R Z3202 u54 54),Z7587,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z344 79),Z4680,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1369,(R Z5405 u86 86),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6660,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3395,(R (R Z7813 u54 54) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z608,(R Z4940 u86 86),Z608,Z608⟩,⟨Z1518,(R Z5728 u96 96),Z1518,Z1518⟩,⟨(R Z2670 u36 36),(R Z6866 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3682⟩,⟨⟨(R u79 Z754 79),Z5103,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1873 38),(R (R Z6022 u54 54) u118 118),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2983,(R (R (R (R Z7165 u54 54) u74 74) u108 108) u118 118),Z2983,Z2983⟩,(R Z4058 u86 86)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4406,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1181,(R Z5302 u84 84),Z1181,Z1181⟩,⟨(R (R (R Z2263 u36 36) u42 42) u60 60),(R Z6474 u108 108),(R (R (R Z2263 u36 36) u42 42) u60 60),(R (R (R Z2263 u36 36) u42 42) u60 60)⟩,⟨(R u63 Z3237 63),(R (R Z7658 u54 54) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4768 u84 84) u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1400,(R (R Z5532 u36 36) u96 96),Z1400,Z1400⟩,⟨(R u49 Z2515 49),(R (R Z6711 u54 54) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3464⟩,⟨⟨(R u79 Z657 79),Z4976,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5779 u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2743 113),(R Z6941 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3738⟩,⟨⟨(R u79 Z788 79),(R Z5147 u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1935 38),(R Z6083 u108 108),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u106 Z3008 106),Z7340,(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4146 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5156 u36 36),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1978,(R Z6108 u74 74),Z1978,Z1978⟩,⟨(R u63 Z3037 63),Z7350,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z193 u84 84),Z4446,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5309 u84 84),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2317,(R Z6516 u108 108),Z2317,Z2317⟩,⟨(R u63 Z3247 63),(R (R (R Z7671 u54 54) u104 104) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4780 u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1411,(R Z5539 u96 96),Z1411,Z1411⟩,⟨(R u113 Z2527 113),(R (R Z6729 u54 54) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3495⟩,⟨⟨Z671,(R Z4991 u96 96),Z671,Z671⟩,⟨Z1629,(R Z5787 u36 36),Z1629,Z1629⟩,⟨(R u63 Z2808 63),Z6979,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4222 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R (R Z5200 u84 84) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2040,(R (R (R Z6162 u54 54) u74 74) u118 118),Z2040,Z2040⟩,⟨(R u124 Z3115 124),(R Z7429 u108 108),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨Z249,(R Z4522 u96 96),Z249,Z249⟩,⟨Z1283,(R (R Z5342 u36 36) u86 86),Z1283,Z1283⟩,⟨Z2348,Z6572,Z2348,Z2348⟩,⟨(R u63 Z3266 63),(R Z7714 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4865 u36 36),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1482,Z5581,Z1482,Z1482⟩,⟨(R u49 Z2544 49),Z6790,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3575⟩,⟨⟨Z717,Z5033,Z717,Z717⟩,⟨Z1765,Z5870,Z1765,Z1765⟩,⟨(R Z2880 u54 54),(R Z7058 u74 74),(R Z2880 u54 54),(R Z2880 u54 54)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4282 u86 86),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1027,(R (R Z5236 u84 84) u96 96),Z1027,Z1027⟩,⟨Z2135,(R (R Z6287 u54 54) u118 118),Z2135,Z2135⟩,⟨(R u127 Z3163 127),(R (R Z7486 u54 54) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4580 u36 36),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1315,(R (R Z5374 u36 36) u86 86),Z1315,Z1315⟩,⟨Z2384,Z6628,Z2384,Z2384⟩,⟨Z3324,(R (R Z7764 u54 54) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z580,(R (R Z4921 u84 84) u86 86),Z580,Z580⟩,⟨Z1507,(R Z5671 u36 36),Z1507,Z1507⟩,⟨(R u113 Z2623 113),(R Z6834 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3637⟩,⟨⟨(R u79 Z743 79),(R Z5074 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1817,Z5992,Z1817,Z1817⟩,⟨(R u113 Z2943 113),(R Z7124 u74 74),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3990⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4354,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1141,(R (R Z5269 u36 36) u84 84),Z1141,Z1141⟩,⟨Z2214,(R (R Z6442 u54 54) u118 118),Z2214,Z2214⟩,⟨Z3219,(R Z7623 u108 108),Z3219,Z3219⟩⟩,⟨⟨(R Z374 u24 24),Z4696,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1381,(R Z5414 u86 86),Z1381,Z1381⟩,⟨Z2465,(R Z6676 u108 108),Z2465,Z2465⟩,⟨Z3417,(R (R (R Z7828 u54 54) u104 104) u118 118),Z3417,Z3417⟩⟩,⟨⟨(R Z616 u108 108),(R Z4947 u86 86),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1536,(R Z5747 u96 96),Z1536,Z1536⟩,⟨Z2679,(R (R (R Z6876 u54 54) u108 108) u118 118),Z2679,Z2679⟩,Z3703⟩,⟨⟨(R u15 Z760 15),(R Z5127 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1918 u102 102),(R Z6031 u74 74),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u124 (R u106 Z2994 106) 124),(R Z7300 u104 104),(R u124 (R u106 Z2994 106) 124),(R u124 (R u106 Z2994 106) 124)⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4168,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 Z877 18),Z5178,(R u18 Z877 18),(R u18 Z877 18)⟩,⟨Z2016,(R Z6124 u74 74),Z2016,Z2016⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7375 u54 54) u118 118),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4466,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1236,(R Z5323 u86 86),Z1236,Z1236⟩,⟨Z2327,Z6536,Z2327,Z2327⟩,⟨(R u127 Z3251 127),(R (R Z7683 u54 54) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4788 u86 86) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u124 Z1430 124),(R Z5546 u36 36),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u113 Z2531 113),(R (R (R Z6746 u54 54) u74 74) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3506⟩,⟨⟨Z690,(R Z5004 u96 96),Z690,Z690⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5829,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2826 63),(R (R Z6990 u54 54) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4238 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,(R (R Z5205 u84 84) u86 86),Z969,Z969⟩,⟨Z2050,(R Z6168 u74 74),Z2050,Z2050⟩,⟨(R u124 (R Z3121 u108 108) 124),(R Z7439 u108 108),(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4538 u96 96),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1288,(R (R Z5352 u86 86) u96 96),Z1288,Z1288⟩,⟨(R u38 Z2356 38),(R Z6583 u108 108),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3273 63),(R Z7724 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4879,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1494,(R Z5611 u36 36),Z1494,Z1494⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6811 u104 104),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3591⟩,⟨⟨(R Z722 u74 74),Z5050,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1788 u36 36),(R (R Z5947 u54 54) u118 118),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2884 u24 24),(R (R (R Z7080 u54 54) u74 74) u118 118),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4300 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1065,(R (R Z5247 u84 84) u96 96),Z1065,Z1065⟩,⟨(R u106 Z2179 106),(R Z6332 u108 108),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3175,Z7574,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z328 79),Z4630,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1338 u74 74) u82 82),(R (R Z5379 u36 36) u86 86),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨(R u106 Z2393 106),(R (R (R Z6646 u54 54) u104 104) u118 118),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3352,(R (R (R Z7780 u54 54) u104 104) u118 118),Z3352,Z3352⟩⟩,⟨⟨Z585,(R (R Z4927 u36 36) u84 84),Z585,Z585⟩,⟨Z1511,(R (R Z5709 u36 36) u96 96),Z1511,Z1511⟩,⟨(R u113 Z2634 113),(R Z6841 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3644⟩,⟨⟨(R u79 Z747 79),(R (R Z5078 u36 36) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1860,Z6006,Z1860,Z1860⟩,⟨(R u113 Z2953 113),(R (R (R Z7143 u54 54) u74 74) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4018⟩⟩,⟨⟨⟨Z172,(R Z4378 u96 96),Z172,Z172⟩,⟨(R u88 Z1156 88),(R (R Z5274 u36 36) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2235,Z6454,Z2235,Z2235⟩,⟨Z3226,(R Z7638 u108 108),Z3226,Z3226⟩⟩,⟨⟨(R Z379 u24 24),(R Z4734 u84 84),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1392,Z5499,Z1392,Z1392⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R (R Z6684 u54 54) u108 108) u118 118),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3434,(R Z7843 u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z622 15),(R Z4956 u36 36),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1549 u96 96),(R Z5763 u36 36),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u124 Z2687 124),(R (R Z6883 u54 54) u118 118),(R u124 Z2687 124),(R u124 Z2687 124)⟩,Z3725⟩,⟨⟨(R u15 Z764 15),Z5135,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1923,Z6054,Z1923,Z1923⟩,⟨(R u106 Z3001 106),(R (R Z7305 u54 54) u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩,(R Z4084 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4190 u84 84) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 (R Z889 u17 17) 18),Z5187,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R Z2027 u104 104),(R Z6136 u74 74),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3062 127),(R Z7382 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4490,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1262,(R (R Z5330 u36 36) u86 86),Z1262,Z1262⟩,⟨Z2338,Z6548,Z2338,Z2338⟩,⟨(R u127 Z3255 127),(R Z7690 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z465,(R Z4796 u86 86),Z465,Z465⟩,⟨Z1452,Z5561,Z1452,Z1452⟩,⟨(R u113 Z2535 113),(R Z6772 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3528⟩,⟨⟨Z696,(R Z5013 u36 36),Z696,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5836,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2841 127),(R (R Z7014 u54 54) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3794⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4254 u86 86),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z978,(R (R Z5224 u84 84) u96 96),Z978,Z978⟩,⟨(R Z2107 u42 42),Z6252,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3127 63),(R (R Z7451 u54 54) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4550 u96 96),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u18 Z1297 18),(R Z5360 u86 86),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u38 Z2363 38),(R (R Z6596 u54 54) u118 118),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3293 127),(R (R Z7728 u54 54) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4893,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1499,(R (R Z5653 u36 36) u96 96),Z1499,Z1499⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6822 u104 104),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3615⟩,⟨⟨(R u15 Z728 15),(R Z5059 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1798,Z5968,Z1798,Z1798⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7106 u74 74),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4322,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1072 u86 86),(R Z5257 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z6406,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R Z3199 u54 54),(R Z7583 u108 108),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z340 79),Z4646,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1343,(R Z5394 u86 86),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6652 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3378,(R (R (R Z7801 u54 54) u104 104) u118 118),Z3378,Z3378⟩⟩,⟨⟨Z590,(R Z4937 u86 86),Z590,Z590⟩,⟨Z1515,(R (R Z5714 u36 36) u96 96),Z1515,Z1515⟩,⟨Z2647,(R Z6858 u108 108),Z2647,Z2647⟩,Z3672⟩,⟨⟨(R u79 Z751 79),(R Z5084 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6012 u108 108),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2961,(R (R (R (R Z7156 u54 54) u74 74) u104 104) u118 118),Z2961,Z2961⟩,Z4046⟩⟩,⟨⟨⟨Z180,Z4398,Z180,Z180⟩,⟨(R u88 Z1162 88),(R Z5291 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2240 u108 108),(R Z6468 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3232 63),(R Z7645 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z390,(R Z4752 u86 86),Z390,Z390⟩,⟨Z1396,(R Z5521 u96 96),Z1396,Z1396⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6703 u54 54) u118 118),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3456⟩,⟨⟨(R u79 Z647 79),Z4971,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5774 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2719 49),Z6929,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3732⟩,⟨⟨(R u15 Z768 15),(R Z5142 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1929 38),Z6078,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u124 (R u106 Z3005 106) 124),(R Z7336 u104 104),(R u124 (R u106 Z3005 106) 124),(R u124 (R u106 Z3005 106) 124)⟩,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4206 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z940 u17 17),(R (R Z5195 u84 84) u86 86),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u38 Z2033 38),(R Z6147 u74 74),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u124 Z3106 124),(R (R Z7395 u54 54) u118 118),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u65 Z238 65),Z4502,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1273,(R Z5336 u86 86),Z1273,Z1273⟩,⟨Z2343,(R (R Z6563 u54 54) u118 118),Z2343,Z2343⟩,⟨(R u127 Z3260 127),(R (R Z7703 u54 54) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4860 u36 36),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1471,Z5574,Z1471,Z1471⟩,⟨(R u113 Z2539 113),(R (R Z6777 u54 54) u118 118),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3542⟩,⟨⟨Z707,(R Z5018 u36 36),Z707,Z707⟩,⟨(R u106 Z1752 106),Z5857,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u127 Z2850 127),(R (R Z7032 u54 54) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R (R Z4270 u86 86) u96 96),(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u18 Z986 18),(R Z5230 u84 84),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u106 Z2115 106),Z6272,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3152 127),(R Z7480 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4568 u36 36),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u18 Z1303 18),(R (R Z5367 u86 86) u96 96),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2377,Z6619,Z2377,Z2377⟩,⟨Z3317,(R (R Z7739 u54 54) u118 118),Z3317,Z3317⟩⟩,⟨⟨Z562,(R Z4910 u96 96),Z562,Z562⟩,⟨Z1503,(R Z5662 u96 96),Z1503,Z1503⟩,⟨(R u49 Z2606 49),Z6826,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3619⟩,⟨⟨(R u15 Z734 15),(R Z5068 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1812,Z5986,Z1812,Z1812⟩,⟨(R u49 Z2926 49),(R Z7117 u74 74),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3880⟩⟩,⟨⟨⟨Z141,(R Z4332 u36 36),Z141,Z141⟩,⟨(R u18 Z1082 18),(R (R Z5263 u84 84) u96 96),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2191,(R Z6422 u104 104),Z2191,Z2191⟩,⟨(R Z3203 u54 54),(R (R Z7603 u54 54) u118 118),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z346 79),Z4682,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1370,(R Z5407 u86 86),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6663,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3397,(R (R Z7815 u54 54) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4941 u86 86) u96 96),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1519,(R Z5729 u96 96),Z1519,Z1519⟩,⟨(R (R Z2671 u36 36) u60 60),(R (R (R Z6867 u54 54) u104 104) u118 118),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,Z3684⟩,⟨⟨(R u79 Z755 79),(R Z5104 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1886,(R (R Z6023 u54 54) u118 118),Z1886,Z1886⟩,⟨(R (R Z2989 u42 42) u60 60),(R (R Z7166 u74 74) u108 108),(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩,(R Z4060 u86 86)⟩⟩,⟨⟨⟨Z189,Z4407,Z189,Z189⟩,⟨(R u88 Z1218 88),(R Z5303 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6476 u108 108),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u63 Z3238 63),(R Z7662 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4773 u84 84) u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1402,(R Z5534 u96 96),Z1402,Z1402⟩,⟨(R u49 Z2516 49),(R (R Z6712 u54 54) u118 118),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3465⟩,⟨⟨(R u79 Z658 79),Z4978,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5780 u36 36),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2744 113),Z6942,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3739⟩,⟨⟨(R u79 Z789 79),(R Z5149 u36 36),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z1937 38),(R (R Z6094 u54 54) u118 118),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z3009,(R (R Z7341 u54 54) u118 118),Z3009,Z3009⟩,(R Z4122 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z4148 u96 96),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5167,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2001,(R Z6112 u74 74),Z2001,Z2001⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z7351 u54 54) u118 118),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u1 Z199 1),Z4448,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5311 u84 84),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2318,Z6519,Z2318,Z2318⟩,⟨(R u127 Z3248 127),(R Z7672 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4781 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1420 u60 60),(R Z5541 u96 96),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R u113 Z2528 113),(R Z6736 u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3496⟩,⟨⟨Z681,(R Z4992 u36 36),Z681,Z681⟩,⟨(R Z1630 u24 24),Z5824,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 Z2811 63),(R (R Z6980 u54 54) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4230 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z965 u84 84),(R (R Z5202 u84 84) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u38 Z2044 38),(R (R (R Z6163 u54 54) u74 74) u118 118),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u124 (R Z3118 u108 108) 124),Z7431,(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨Z261,(R Z4524 u96 96),Z261,Z261⟩,⟨Z1285,(R Z5346 u86 86),Z1285,Z1285⟩,⟨(R u38 Z2350 38),(R Z6576 u104 104),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3267 63),(R Z7715 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4867 u36 36),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1490,Z5583,Z1490,Z1490⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z6791 u54 54) u118 118),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3578⟩,⟨⟨(R Z718 u74 74),Z5042,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1783,Z5874,Z1783,Z1783⟩,⟨(R (R Z2881 u24 24) u54 54),(R (R Z7061 u74 74) u104 104),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4290 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1046 u17 17),(R (R Z5237 u36 36) u84 84),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u106 Z2167 106),(R (R Z6288 u54 54) u118 118),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3164 127),Z7567,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4586 u36 36),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1318,(R (R Z5376 u36 36) u86 86),Z1318,Z1318⟩,⟨(R u106 Z2386 106),(R Z6632 u104 104),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3327,(R (R Z7766 u54 54) u118 118),Z3327,Z3327⟩⟩,⟨⟨Z581,(R Z4923 u84 84),Z581,Z581⟩,⟨Z1508,Z5699,Z1508,Z1508⟩,⟨(R u113 Z2624 113),Z6835,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3639⟩,⟨⟨(R u79 Z744 79),(R Z5075 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1847,Z5996,Z1847,Z1847⟩,⟨(R u113 Z2946 113),(R (R (R Z7126 u54 54) u74 74) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4002⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4366,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1142,(R (R Z5271 u36 36) u84 84),Z1142,Z1142⟩,⟨Z2215,(R (R Z6444 u54 54) u118 118),Z2215,Z2215⟩,⟨Z3222,(R Z7626 u108 108),Z3222,Z3222⟩⟩,⟨⟨(R Z376 u24 24),Z4710,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1388,(R Z5416 u86 86),Z1388,Z1388⟩,⟨Z2477,(R Z6679 u108 108),Z2477,Z2477⟩,⟨Z3418,(R Z7829 u104 104),Z3418,Z3418⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4948 u86 86),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1545,(R Z5749 u96 96),Z1545,Z1545⟩,⟨(R u124 Z2681 124),Z6878,(R u124 Z2681 124),(R u124 Z2681 124)⟩,Z3706⟩,⟨⟨(R u15 Z761 15),(R Z5128 u36 36),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1919 u102 102),Z6040,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u124 Z2995 124),(R Z7302 u108 108),(R u124 Z2995 124),(R u124 Z2995 124)⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4170,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 Z879 18),Z5179,(R u18 Z879 18),(R u18 Z879 18)⟩,⟨Z2019,(R Z6126 u74 74),Z2019,Z2019⟩,⟨(R u127 Z3056 127),(R (R Z7378 u104 104) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4470 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1238,(R Z5327 u86 86),Z1238,Z1238⟩,⟨Z2328,Z6540,Z2328,Z2328⟩,⟨(R u127 Z3252 127),(R (R Z7685 u54 54) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4789 u36 36) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u124 Z1436 124),(R Z5547 u36 36),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u113 Z2532 113),Z6764,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3510⟩,⟨⟨Z692,(R Z5007 u96 96),Z692,Z692⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5831,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2834 127),(R (R Z6999 u54 54) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3771⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4239 u84 84),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z972 18),(R (R Z5207 u84 84) u86 86),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2083,Z6236,Z2083,Z2083⟩,⟨(R u124 (R Z3122 u108 108) 124),Z7440,(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨Z268,(R Z4540 u96 96),Z268,Z268⟩,⟨(R u18 Z1290 18),(R (R Z5353 u36 36) u86 86),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u38 Z2357 38),(R Z6584 u108 108),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3274 63),(R (R (R Z7725 u54 54) u108 108) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4880,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1495,(R Z5613 u36 36),Z1495,Z1495⟩,⟨(R u113 Z2569 113),Z6818,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3595⟩,⟨⟨(R Z723 u74 74),Z5051,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1789 u36 36),Z5955,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2885 u24 24) u54 54),(R Z7096 u74 74),(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4302 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1069,(R (R Z5248 u36 36) u84 84),Z1069,Z1069⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z6342 u54 54) u118 118),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3177,(R (R Z7576 u54 54) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z331 79),Z4634,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1339 u74 74) u82 82),(R (R Z5381 u36 36) u86 86),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨(R Z2398 u102 102),(R (R (R Z6647 u54 54) u104 104) u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3355,(R (R Z7792 u54 54) u118 118),Z3355,Z3355⟩⟩,⟨⟨Z586,(R Z4933 u84 84),Z586,Z586⟩,⟨Z1512,(R (R Z5711 u36 36) u96 96),Z1512,Z1512⟩,⟨(R u113 Z2635 113),(R (R Z6846 u54 54) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3647⟩,⟨⟨(R u79 Z748 79),(R Z5080 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6007,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2955 113),(R (R (R Z7150 u54 54) u74 74) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4028⟩⟩,⟨⟨⟨Z174,(R Z4382 u36 36),Z174,Z174⟩,⟨(R u88 Z1158 88),(R (R Z5276 u36 36) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2236 u108 108),Z6456,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3227 u118 118),Z7640,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z380,(R Z4735 u86 86),Z380,Z380⟩,⟨Z1393,(R Z5510 u96 96),Z1393,Z1393⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6688 u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3437,(R (R (R Z7844 u54 54) u108 108) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z634 15),Z4966,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5764 u36 36),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u124 Z2690 124),(R (R (R Z6899 u54 54) u74 74) u118 118),(R u124 Z2690 124),(R u124 Z2690 124)⟩,Z3726⟩,⟨⟨(R u15 Z765 15),Z5137,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1925 38),Z6062,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u124 Z3002 124),Z7321,(R u124 Z3002 124),(R u124 Z3002 124)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4194 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,Z5189,Z917,Z917⟩,⟨(R Z2028 u104 104),(R Z6140 u74 74),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3063 127),(R Z7389 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4492,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1265,(R Z5332 u86 86),Z1265,Z1265⟩,⟨Z2339,(R Z6552 u108 108),Z2339,Z2339⟩,⟨(R u127 Z3257 127),Z7693,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z471,(R Z4816 u36 36),Z471,Z471⟩,⟨Z1455,Z5562,Z1455,Z1455⟩,⟨(R u113 Z2536 113),(R Z6774 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3531⟩,⟨⟨Z697,(R Z5015 u36 36),Z697,Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5853,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2846 127),(R Z7018 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4258 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z980,(R (R Z5225 u36 36) u84 84),Z980,Z980⟩,⟨(R u106 Z2110 106),Z6256,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3128 63),(R (R Z7459 u54 54) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4552 u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1298,(R Z5362 u86 86),Z1298,Z1298⟩,⟨Z2364,Z6600,Z2364,Z2364⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7729,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4898,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1500,(R Z5655 u96 96),Z1500,Z1500⟩,⟨Z2594,Z6823,Z2594,Z2594⟩,Z3616⟩,⟨⟨(R u15 Z730 15),(R (R Z5062 u84 84) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1799,Z5980,Z1799,Z1799⟩,⟨Z2912,(R Z7107 u74 74),Z2912,Z2912⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4326 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1074 u86 86),(R (R (R Z5258 u36 36) u84 84) u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6410,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨Z3200,Z7584,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z341 79),Z4676,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1364,(R Z5403 u86 86),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6655 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3392,(R (R Z7806 u54 54) u118 118),Z3392,Z3392⟩⟩,⟨⟨Z591,(R Z4938 u86 86),Z591,Z591⟩,⟨Z1516,(R (R Z5716 u36 36) u96 96),Z1516,Z1516⟩,⟨Z2654,(R (R Z6861 u54 54) u118 118),Z2654,Z2654⟩,Z3675⟩,⟨⟨(R u79 Z752 79),(R Z5085 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6016,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2965,(R (R Z7157 u74 74) u104 104),Z2965,Z2965⟩,Z4050⟩⟩,⟨⟨⟨Z182,Z4399,Z182,Z182⟩,⟨(R u88 Z1165 88),(R Z5299 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2241,Z6470,Z2241,Z2241⟩,⟨(R u63 Z3234 63),(R (R Z7650 u54 54) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4758 u36 36),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1397,Z5528,Z1397,Z1397⟩,⟨(R u49 Z2509 49),(R (R Z6704 u54 54) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3460⟩,⟨⟨(R u79 Z648 79),Z4973,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5775 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2738 113),(R (R Z6930 u54 54) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3733⟩,⟨⟨(R u79 Z785 79),(R Z5144 u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z1931 38),Z6080,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u124 Z3006 124),(R Z7338 u108 108),(R u124 Z3006 124),(R u124 Z3006 124)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4210 u84 84) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z941 u17 17),(R (R Z5196 u84 84) u86 86),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u38 Z2034 38),(R Z6148 u74 74),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u124 Z3108 124),(R (R Z7397 u54 54) u118 118),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u65 Z239 65),Z4510,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1274,(R Z5337 u86 86),Z1274,Z1274⟩,⟨Z2344,(R (R Z6564 u54 54) u118 118),Z2344,Z2344⟩,⟨(R u127 Z3261 127),Z7708,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4862 u36 36),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1478,Z5576,Z1478,Z1478⟩,⟨(R u113 Z2540 113),Z6781,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3553⟩,⟨⟨Z711,(R Z5020 u36 36),Z711,Z711⟩,⟨(R u106 Z1753 106),Z5859,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u127 Z2852 127),(R (R Z7034 u54 54) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3829⟩⟩,⟨⟨⟨Z88,(R (R Z4272 u86 86) u96 96),Z88,Z88⟩,⟨(R Z995 u24 24),(R Z5231 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u106 Z2116 106),(R Z6276 u108 108),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3153 127),(R (R (R Z7481 u54 54) u108 108) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4574 u36 36),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u18 Z1305 18),(R (R Z5369 u86 86) u96 96),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2378,(R (R Z6622 u54 54) u118 118),Z2378,Z2378⟩,⟨Z3318,(R (R Z7746 u54 54) u118 118),Z3318,Z3318⟩⟩,⟨⟨Z565,Z4916,Z565,Z565⟩,⟨Z1504,(R Z5667 u36 36),Z1504,Z1504⟩,⟨(R u49 Z2610 49),(R (R Z6827 u54 54) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3620⟩,⟨⟨(R u15 Z735 15),(R Z5069 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1813,Z5988,Z1813,Z1813⟩,⟨(R u49 Z2929 49),(R Z7120 u74 74),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3881⟩⟩,⟨⟨⟨Z152,Z4338,Z152,Z152⟩,⟨(R u18 Z1093 18),(R (R Z5264 u84 84) u96 96),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2198,Z6428,Z2198,Z2198⟩,⟨Z3210,(R (R (R Z7616 u54 54) u104 104) u118 118),Z3210,Z3210⟩⟩,⟨⟨Z349,Z4684,Z349,Z349⟩,⟨Z1371,(R Z5408 u86 86),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6667 u54 54) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3399,(R (R (R Z7821 u54 54) u104 104) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4942 u36 36) u86 86),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1520,(R Z5738 u96 96),Z1520,Z1520⟩,⟨(R (R Z2672 u36 36) u60 60),(R Z6868 u104 104),(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,Z3686⟩,⟨⟨(R u79 Z757 79),(R Z5105 u36 36),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1911,Z6026,Z1911,Z1911⟩,⟨(R Z2990 u42 42),(R (R (R Z7168 u54 54) u74 74) u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z4062⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4422,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5304 u84 84),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R (R Z2266 u36 36) u42 42) u60 60),Z6490,(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R (R Z2266 u36 36) u42 42) u60 60)⟩,⟨(R u63 Z3239 63),(R (R Z7665 u54 54) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z406,(R (R Z4774 u36 36) u84 84),Z406,Z406⟩,⟨Z1405,(R Z5536 u96 96),Z1405,Z1405⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6713 u74 74),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3488⟩,⟨⟨(R u79 Z659 79),(R Z4980 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5782 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2745 113),Z6943,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3756⟩,⟨⟨(R u79 Z791 79),(R Z5152 u36 36),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1939 38),(R (R Z6095 u54 54) u118 118),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u106 Z3010 106),(R Z7346 u104 104),(R u106 Z3010 106),(R u106 Z3010 106)⟩,(R Z4126 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29824 ok29824)
