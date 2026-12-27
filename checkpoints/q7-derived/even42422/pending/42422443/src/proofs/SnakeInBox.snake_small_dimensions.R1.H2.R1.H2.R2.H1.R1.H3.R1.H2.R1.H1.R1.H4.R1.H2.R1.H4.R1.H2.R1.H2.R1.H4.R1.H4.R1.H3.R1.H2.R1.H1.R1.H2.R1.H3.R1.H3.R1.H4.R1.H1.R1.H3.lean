import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s33411 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3318163) (lf 127556906434634) (lf 155653)) (node (lf 8486285992611741450374) (lf 1008892084881031196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8191291231262545068174) (lf 105012756471820) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852679219) (lf 846777894142705720) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887797112474035109892) (lf 954870333855924252) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 62126769446953) (lf 7896161319033439420456) (lf 62126769446953) (lf 62126769446953)) (node (lf 999917328870719638) (lf 860285395295158292) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303956283577) (lf 1044946173620207628) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1237127) (lf 837755296490422288) (lf 1237127) (lf 1237127)) (node (lf 12953526455) (lf 9298167915131978907694) (lf 12953526455) (lf 12953526455)) (node (lf 139103053717661) (lf 105014769844266) (lf 139103053717661) (lf 139103053717661)) (node (lf 1958079) (lf 114360349671460) (lf 1958079) (lf 1958079))) (node (node (lf 8117414155484147122316) (lf 963883575726948368) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564855) (lf 8855401031261475225664) (lf 1564855) (lf 1564855)) (node (lf 136904835915945) (lf 127556906377290) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375401) (lf 101162317971504) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1335443) (lf 3285391) (lf 1098989367538319434) (lf 1335443)) (node (lf 127554691580040) (lf 9150593952646429409308) (lf 127554691580040) (lf 127554691580040)) (node (lf 12470512453668838203410) (lf 13288669279) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 68727597867093) (lf 120960238813276) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10035244966473436872716) (lf 878307492667850806) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 16308920467) (lf 9150666016837537234984) (lf 16308920467) (lf 16308920467)) (node (lf 104576584825608357357961290) (lf 81371108990996) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980598971) (lf 1098959680723779604) (lf 16980598971) (lf 16980598971))) (node (node (lf 87970997764232) (lf 1008898681950502928) (lf 87970997764232) (lf 87970997764232)) (node (lf 32439015923739) (lf 7896161326730020814902) (lf 32439015923739) (lf 32439015923739)) (node (lf 12987084341976450695200) (lf 7248535600) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050817) (lf 101162317971492) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269903) (lf 1135026961187029008) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 1008919572671742028) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 1098993765584724050) (lf 16040943787) (lf 16040943787)) (node (lf 3211577) (lf 13959528496) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10134560903) (lf 3424633) (lf 10134560903) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 7084369471799921393704) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241820755) (lf 860278797688422412) (lf 6241820755) (lf 6241820755)) (node (lf 16712114405) (lf 108861046685708) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161191059) (lf 1116998268757737507) (lf 14161191059) (lf 14161191059)) (node (lf 134153036513428) (lf 7600923345159537033262) (lf 134153036513428) (lf 134153036513428)) (node (lf 9224371956933029609626) (lf 120952655151140) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245789) (lf 7748434233061047418900) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111115) (lf 837769590141796368) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 963872580610654266) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876163) (lf 108863999959096) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 13959528484) (lf 3293453) (lf 3293453))) (node (node (lf 15100813469) (lf 9150341751067296202780) (lf 15100813469) (lf 15100813469)) (node (lf 12175256455500821782538) (lf 1117012562409111628) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 7584211047) (lf 76974941634572) (lf 7584211047) (lf 7584211047)) (node (lf 3522881) (lf 1044946176170344498) (lf 3522881) (lf 3522881)))) (node (node (node (lf 5033517067) (lf 3506559) (lf 5033517067) (lf 5033517067)) (node (lf 91277957943850287122137102) (lf 7896071247040891846696) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704470319253) (lf 945832893937762316) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130743) (lf 7748434228663000907788) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295408787) (lf 963886881576763476) (lf 14295408787) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 7822347324439237607470) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 114362028441638) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007727) (lf 1044946174157078548) (lf 1007727) (lf 1007727))) (node (node (lf 103914386186381) (lf 927847081589604368) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581245) (lf 963875879145537600) (lf 1581245) (lf 1581245)) (node (lf 16376463589) (lf 13960265823) (lf 16376463589) (lf 16376463589)) (node (lf 3473693) (lf 127557308825638) (lf 3473693) (lf 3473693))) (node (node (lf 30239724216359) (lf 837755297698627612) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551710733) (lf 9150548947436481200212) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200723052) (lf 114360350474278) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3539279) (lf 127557308973112) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 134154378854516) (lf 1106053)) (node (lf 26940786663461) (lf 7896134290838605381660) (lf 26940786663461) (lf 26940786663461)) (node (lf 132506252353743) (lf 76974941528076) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577896691) (lf 990893082218823736) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 954870334661230632) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 9298113868637915480104) (lf 1466419) (lf 1466419)) (node (lf 6510272597) (lf 108861584039956) (lf 6510272597) (lf 6510272597)) (node (lf 9445854497302812360888) (lf 127557308612620) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429642899) (lf 1080949679992307728) (lf 14429642899) (lf 14429642899)) (node (lf 12953526441) (lf 7084387493895012302902) (lf 12953526441) (lf 12953526441)) (node (lf 1135030266232520860) (lf 105015708942384) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067569) (lf 103358119936036) (lf 8658067569) (lf 8658067569))) (node (node (lf 270351) (lf 1135020364117164048) (lf 270351) (lf 270351)) (node (lf 70922862534705) (lf 8855419045659984740416) (lf 70922862534705) (lf 70922862534705)) (node (lf 136905372803241) (lf 1098989372571549770) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309867) (lf 127555965780016) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 120960238583900) (lf 1409392645)) (node (lf 1400875) (lf 6715398561528040243240) (lf 1400875) (lf 1400875)) (node (lf 118211795902611) (lf 115461539823698) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724936101522781798484) (lf 1098993766927073362) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1225005489071464462) (lf 878307492936286266) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 12416606357) (lf 7822239238048180518958) (lf 12416606357) (lf 12416606357)) (node (lf 138003542139091) (lf 12818186276) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250171) (lf 9002758786880050085908) (lf 16846250171) (lf 16846250171))) (node (node (lf 101165808386184) (lf 819750793317302288) (lf 101165808386184) (lf 101165808386184)) (node (lf 94905178124558541550665754) (lf 9298113876334496874550) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564941984) (lf 860290894866645042) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248952545) (lf 13960265764) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564823) (lf 1117024657037197328) (lf 1564823) (lf 1564823)) (node (lf 1459221260487196676) (lf 981901273039798348) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 1126030764498567338) (lf 1098999268176199772) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3440955) (lf 127558113525808) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (node (lf 1392780) (lf 8855256902879259574312) (lf 1392780) (lf 1392780)) (node (lf 761941) (lf 105012756086796) (lf 761941) (lf 761941)) (node (lf 16980549845) (lf 76973061996556) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161240211) (lf 116553870311459) (lf 14161240211) (lf 14161240211)) (node (lf 65424767508531) (lf 8265006131814288850990) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725987057755) (lf 7248535588) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224522429) (lf 8117396136133673811988) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 33537319477269) (lf 1080963973643681808) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860061) (lf 1135009369000869946) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892515) (lf 990896933730746424) (lf 1892515) (lf 1892515)) (node (lf 3440913) (lf 15570141220) (lf 3440913) (lf 3440913))) (node (node (lf 303139) (lf 783712102170083356) (lf 303139) (lf 303139)) (node (lf 129207314800843) (lf 1135030259721961548) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 114359142514708) (lf 7449731119) (lf 7449731119)) (node (lf 3260741) (lf 990889781804892210) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13624254603) (lf 13086851088) (lf 13624254603) (lf 13624254603)) (node (lf 855780147877691534) (lf 9150449844055423057960) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134154714497172) (lf 127552744841228) (lf 134154714497172) (lf 134154714497172)) (node (lf 16577781943) (lf 8117396131735627300876) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295474325) (lf 1117009268907638868) (lf 14295474325) (lf 14295474325)) (node (lf 1515577) (lf 8043735274921919152174) (lf 1515577) (lf 1515577)) (node (lf 68725718491165) (lf 105014501408806) (lf 68725718491165) (lf 68725718491165)) (node (lf 909375) (lf 990906277163663380) (lf 909375) (lf 909375))) (node (node (lf 103914654638229) (lf 1008911876090232848) (lf 103914654638229) (lf 103914654638229)) (node (lf 139101174472861) (lf 1116998268757835840) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040927463) (lf 120959567388764) (lf 16040927463) (lf 16040927463)) (node (lf 3408159) (lf 1098969576329019430) (lf 3408159) (lf 3408159))) (node (node (lf 88859811084653856798556166) (lf 9297996768450533867548) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59929625468941) (lf 8855446078252865290324) (lf 59929625468941) (lf 59929625468941)) (node (lf 1657395039200722992) (lf 114360618909738) (lf 1657395039200722992) (lf 1657395039200722992)) (node (lf 3342675) (lf 9002956965054864048184) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 127557309120586) (lf 1597573)) (node (lf 1333096279248805926) (lf 8043735265026314502172) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 131956429430990) (lf 9127583780) (lf 131956429430990) (lf 131956429430990)) (node (lf 16577880275) (lf 108864268730428) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 95662612267043) (lf 5301739535) (lf 5301739535)) (node (lf 11289920815357227327522) (lf 9298122875837170237480) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 991319) (lf 114359142178836) (lf 991319) (lf 991319)) (node (lf 1153058410180968632) (lf 1044956069225005068) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10134659209) (lf 819747494782369808) (lf 10134659209) (lf 10134659209)) (node (lf 16711622825) (lf 7822284278442500816950) (lf 16711622825) (lf 16711622825)) (node (lf 778331) (lf 111057050353712) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 15569649700) (lf 8658034785) (lf 8658034785))) (node (node (lf 778255) (lf 1117009263874179088) (lf 778255) (lf 778255)) (node (lf 96718788228421268288176160) (lf 9150593972437638709312) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1117020816129425576) (lf 15570960575) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3244337) (lf 13288439856) (lf 3244337) (lf 3244337)))) (node (node (node (lf 172037) (lf 3228021) (lf 134154378182764) (lf 172037)) (node (lf 10994736874783047434250) (lf 7600842277067709333544) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8929206034056162730178) (lf 15570370655) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712114419) (lf 134149546344556) (lf 16712114419) (lf 16712114419))) (node (node (lf 3422724115) (lf 107215269232704) (lf 3422724115) (lf 3422724115)) (node (lf 16443138197) (lf 837765193303277614) (lf 16443138197) (lf 16443138197)) (node (lf 138003542139035) (lf 13289119780) (lf 138003542139035) (lf 138003542139035)) (node (lf 70926889558125) (lf 909808493555744788) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6107389979) (lf 927837185984806928) (lf 6107389979) (lf 6107389979)) (node (lf 103916399583387) (lf 7600923351756606799930) (lf 103916399583387) (lf 103916399583387)) (node (lf 876645) (lf 945860937054306354) (lf 876645) (lf 876645)) (node (lf 3227907) (lf 134153707094052) (lf 3227907) (lf 3227907))) (node (node (lf 2214830097) (lf 6715371533333206204444) (lf 2214830097) (lf 2214830097)) (node (lf 1035945575865442498) (lf 1135023662652096588) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68726792429645) (lf 134155989409908) (lf 68726792429645) (lf 68726792429645)) (node (lf 3244349) (lf 134155988795440) (lf 3244349) (lf 3244349)))) (node (node (node (lf 7305658333200028598407) (lf 3441021) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 837761894768394280) (lf 1433647) (lf 1433647)) (node (lf 696341) (lf 828739303625916428) (lf 696341) (lf 696341)) (node (lf 8121147479) (lf 909804095509233676) (lf 8121147479) (lf 8121147479))) (node (node (lf 46731190509587) (lf 119859854393420) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407855638) (lf 927837185985052718) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605901) (lf 105014500917286) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445872513900345000124) (lf 1044938477575569428) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127537679366701088780) (lf 102259682131984) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12953559227) (lf 9298113878533520130106) (lf 12953559227) (lf 12953559227)) (node (lf 1876069) (lf 1098983324787834936) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 127554489286694) (lf 3178773) (lf 3178773))) (node (node (lf 1368227) (lf 8855220867485170778140) (lf 1368227) (lf 1368227)) (node (lf 981897982089117834) (lf 7896161339924160348238) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194287) (lf 9127198756) (lf 16175194287) (lf 16175194287)) (node (lf 3244363) (lf 1044938479991488568) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13624369291) (lf 131954482479120) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 981877083783921704) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839151127) (lf 1098955282677751820) (lf 5839151127) (lf 5839151127)) (node (lf 8121147509) (lf 1044938477038698508) (lf 8121147509) (lf 8121147509))) (node (node (lf 10537312389) (lf 1080981571400237142) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023593) (lf 9298113871936450363438) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103322218715) (lf 860285396771553322) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105583) (lf 945837292856688660) (lf 2105583) (lf 2105583))) (node (node (lf 121508719763613) (lf 113254932774928) (lf 121508719763613) (lf 121508719763613)) (node (lf 16980091037) (lf 8855365002464456196160) (lf 16980091037) (lf 16980091037)) (node (lf 16040911047) (lf 13289119852) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 114361155076144) (lf 3178789) (lf 3178789))) (node (node (lf 100616656707719) (lf 8265006121918684200988) (lf 100616656707719) (lf 100616656707719)) (node (lf 1504262754990153742) (lf 9298239993616737894484) (lf 1504262754990153742) (lf 1504262754990153742)) (node (lf 140753663541480) (lf 13959757872) (lf 140753663541480) (lf 140753663541480)) (node (lf 3391835) (lf 1098979471933669432) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597575) (lf 3244397) (lf 945866979670638666) (lf 1597575)) (node (lf 128104447402121) (lf 9298113862040845713436) (lf 128104447402121) (lf 128104447402121)) (node (lf 50033483997203) (lf 9127583792) (lf 50033483997203) (lf 50033483997203)) (node (lf 16309182643) (lf 13288669292) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222791) (lf 1080959575597105187) (lf 11745222791) (lf 11745222791)) (node (lf 12282388627) (lf 9298140890235679752232) (lf 12282388627) (lf 12282388627)) (node (lf 991329) (lf 990873288258060308) (lf 991329) (lf 991329)) (node (lf 8255135803) (lf 801722100888141844) (lf 8255135803) (lf 8255135803))) (node (node (lf 12416458901) (lf 927833887449874448) (lf 12416458901) (lf 12416458901)) (node (lf 16711688377) (lf 1008906378532192310) (lf 16711688377) (lf 16711688377)) (node (lf 1827035) (lf 120959097602096) (lf 1827035) (lf 1827035)) (node (lf 8657838145) (lf 1098976173398310948) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319055) (lf 1080981565829988368) (lf 1319055) (lf 1319055)) (node (lf 9445602264933595545760) (lf 9298276011418640646208) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742795) (lf 990907379560972370) (lf 7315742795) (lf 7315742795)) (node (lf 3309875) (lf 111057922768944) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 1099005867192123484) (lf 10000375941)) (node (lf 15772016811) (lf 8855220874082240544808) (lf 15772016811) (lf 15772016811)) (node (lf 8929206034056095482002) (lf 860268902083624972) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 936830095748923404) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570453523) (lf 981891934036115520) (lf 5570453523) (lf 5570453523)) (node (lf 16443220117) (lf 8855274920576303972398) (lf 16443220117) (lf 16443220117)) (node (lf 138003407790235) (lf 13960208420) (lf 138003407790235) (lf 138003407790235)) (node (lf 68726792364093) (lf 127553281327124) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698127515) (lf 1008901980485435408) (lf 14698127515) (lf 14698127515)) (node (lf 138001260044443) (lf 8855301948771138011194) (lf 138001260044443) (lf 138001260044443)) (node (lf 13060808272824844976162) (lf 105015306715186) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3482023) (lf 111057922768932) (lf 3482023) (lf 3482023))) (node (node (lf 6509830161) (lf 7895963154052764991516) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489704943750) (lf 1117010363385823308) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788191944845590604) (lf 828739306377379852) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3408193) (lf 108863597412402) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (node (lf 25841409253391) (lf 9150422822457658785832) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672045589) (lf 909832137485139980) (lf 64327672045589) (lf 64327672045589)) (node (lf 113038991888536552793096246) (lf 127552744456204) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10182981046450943836164) (lf 136347495530531) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107957911) (lf 1008901980485681198) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057749) (lf 108864470302758) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056891) (lf 108861584146452) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736230924) (lf 1080966172666970128) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091067) (lf 9298239979323086733370) (lf 16980091067) (lf 16980091067)) (node (lf 958565) (lf 105015977803836) (lf 958565) (lf 958565)) (node (lf 3326229) (lf 1044936279760240678) (lf 3326229) (lf 3326229))) (node (node (lf 1315106069458231330) (lf 819740899189112860) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 6241755211) (lf 8265105228598277226574) (lf 6241755211) (lf 6241755211)) (node (lf 16040911023) (lf 120955406614564) (lf 16040911023) (lf 16040911023)) (node (lf 3359055) (lf 8117477220718175928376) (lf 3359055) (lf 3359055)))) (node (node (node (lf 15944059559947) (lf 878307490923020316) (lf 15944059559947) (lf 15944059559947)) (node (lf 35737416622097) (lf 1134999473396219944) (lf 35737416622097) (lf 35737416622097)) (node (lf 118211661586583) (lf 747678908379611156) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554793) (lf 108861047275532) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3691175955) (lf 1117024662070427760) (lf 3691175955) (lf 3691175955)) (node (lf 12953526455) (lf 9298122879135705120814) (lf 12953526455) (lf 12953526455)) (node (lf 139103053766813) (lf 909820589593149482) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056383) (lf 9003001981259928535060) (lf 2056383) (lf 2056383))) (node (node (lf 121508719730829) (lf 123151745384464) (lf 121508719730829) (lf 121508719730829)) (node (lf 516151) (lf 8855392024062220468288) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 114362766057546) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 108863999639600) (lf 3309861) (lf 3309861))) (node (node (lf 127005338427527) (lf 927827290380402716) (lf 127005338427527) (lf 127005338427527)) (node (lf 131405666967751) (lf 9298276023513268551766) (lf 131405666967751) (lf 131405666967751)) (node (lf 140753663492304) (lf 134149546344496) (lf 140753663492304) (lf 140753663492304)) (node (lf 3539291) (lf 114361826639932) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 90119) (lf 3375457) (lf 111063962845258) (lf 90119)) (node (lf 8486322021408760414342) (lf 1080949679992700956) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092566125297806) (lf 105013293342740) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986896947) (lf 108864000294968) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537246859) (lf 963877533110681628) (lf 10537246859) (lf 10537246859)) (node (lf 62125695639569) (lf 8265096200508301541416) (lf 62125695639569) (lf 62125695639569)) (node (lf 1108007568553951382) (lf 860288693830090772) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641238713) (lf 909804097791148044) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1499287) (lf 864776894657298448) (lf 1499287) (lf 1499287)) (node (lf 12416639145) (lf 9150666020136072118318) (lf 12416639145) (lf 12416639145)) (node (lf 1135030266232520916) (lf 93465736896554) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445859000902036996286) (lf 127554489204772) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117414157133615890572) (lf 981897974504865808) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564847) (lf 9150548936441364922432) (lf 1564847) (lf 1564847)) (node (lf 136905372803301) (lf 127556905590858) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424553) (lf 1098979471933243440) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597587) (lf 3375473) (lf 990907380701823058) (lf 1597587)) (node (lf 1044936279962468488) (lf 9298167905236374257692) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12470512453668972421138) (lf 14966898824) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 112434676557187077582389332) (lf 15570960520) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1224996691971784716) (lf 107214598144054) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 133603213598867) (lf 9298239969427482083368) (lf 133603213598867) (lf 133603213598867)) (node (lf 104576584825608357357961242) (lf 1098983322371915796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 6936723450620822208532) (lf 16846315739) (lf 16846315739))) (node (node (lf 101165808402580) (lf 1080956277062172688) (lf 101165808402580) (lf 101165808402580)) (node (lf 67623924949035) (lf 8265096208204882935862) (lf 67623924949035) (lf 67623924949035)) (node (lf 141302345474257) (lf 134153237332016) (lf 141302345474257) (lf 141302345474257)) (node (lf 17249018097) (lf 114361826246692) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564827) (lf 1080987063388209168) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 1080977167783411788) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 127558114336860) (lf 16846250187) (lf 16846250187)) (node (lf 3277113) (lf 134154378182704) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (node (lf 12684976269) (lf 819747496258879528) (lf 12684976269) (lf 12684976269)) (node (lf 7852433491) (lf 747674510333100044) (lf 7852433491) (lf 7852433491)) (node (lf 16712114389) (lf 909804095509135372) (lf 16712114389) (lf 16712114389))) (node (node (lf 12013723795) (lf 1116999922857476160) (lf 12013723795) (lf 12013723795)) (node (lf 134153036562580) (lf 7822284274044454305838) (lf 134153036562580) (lf 134153036562580)) (node (lf 9224371956382669815962) (lf 15570821156) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245757) (lf 7453313349478921994260) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698373275) (lf 864791188308672528) (lf 14698373275) (lf 14698373275)) (node (lf 1548349) (lf 1008908577555447866) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 909832140437930040) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 134154378182692) (lf 3326221) (lf 3326221))) (node (node (lf 1581217) (lf 9297915703657241051164) (lf 1581217) (lf 1581217)) (node (lf 12175328513094859710474) (lf 1135026961187029068) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 7584211023) (lf 828743704423890964) (lf 7584211023) (lf 7584211023)) (node (lf 3547567) (lf 9002920932959310135346) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 8043645199630836695080) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134705007206549) (lf 990896930777956364) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880279) (lf 9002812825677532119052) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537312403) (lf 981901280086278228) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 8265069182209072152622) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718556749) (lf 945860936248999974) (lf 68725718556749) (lf 68725718556749)) (node (lf 1007711) (lf 909808495837659156) (lf 1007711) (lf 1007711))) (node (node (lf 121506572230797) (lf 954868679756480528) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953559197) (lf 981890277923455040) (lf 12953559197) (lf 12953559197)) (node (lf 1892455) (lf 14966980806) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 114360350244902) (lf 3490077) (lf 3490077))) (node (node (lf 56628540203047) (lf 7822257242551085383708) (lf 56628540203047) (lf 56628540203047)) (node (lf 7315628109) (lf 8265123246295321624660) (lf 7315628109) (lf 7315628109)) (node (lf 13577380161132323242032) (lf 945847190340386854) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3162451) (lf 114361558204472) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 15570878572) (lf 1138821)) (node (lf 31338833174565) (lf 8043708243428550230044) (lf 31338833174565) (lf 31338833174565)) (node (lf 15034097870) (lf 105013293678612) (lf 15034097870) (lf 15034097870)) (node (lf 16846332147) (lf 127555697967160) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973579) (lf 1080956277062172707) (lf 1140973579) (lf 1140973579)) (node (lf 32439284424723) (lf 8265105207707556298792) (lf 32439284424723) (lf 32439284424723)) (node (lf 712789) (lf 909832138022010900) (lf 712789) (lf 712789)) (node (lf 1153058410315284664) (lf 114358605414412) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282159239) (lf 1116978477548142608) (lf 12282159239) (lf 12282159239)) (node (lf 1581241) (lf 837769591349788726) (lf 1581241) (lf 1581241)) (node (lf 1135028616763703452) (lf 105015977410608) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067553) (lf 13287948324) (lf 8658067553) (lf 8658067553))) (node (node (lf 778273) (lf 963886874261880848) (lf 778273) (lf 778273)) (node (lf 96716463925156082222497824) (lf 9150566950839874437184) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1117024664621465828) (lf 1098989367538212938) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359023) (lf 103361341259824) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483134469) (lf 3506545) (lf 1098999269317050460) (lf 2483134469)) (node (lf 32438747488267) (lf 6862972514117985091624) (lf 32438747488267) (lf 32438747488267)) (node (lf 120410819158163) (lf 115457848500306) (lf 120410819158163) (lf 120410819158163)) (node (lf 13724936103172250566740) (lf 127558113886300) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1225005489071464460) (lf 954870335869190202) (lf 1225005489071464460) (lf 1225005489071464460)) (node (lf 16443187379) (lf 8264961095818015064110) (lf 16443187379) (lf 16443187379)) (node (lf 121510733439131) (lf 105015306240036) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846119099) (lf 891806194640175124) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 837765192095219728) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 9150548930943806783542) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9445746397716005126304) (lf 108864470401074) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17248952513) (lf 115462009143332) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564815) (lf 1135039055815114768) (lf 1564815) (lf 1564815)) (node (lf 127008023109831) (lf 1008922871206674508) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930667) (lf 1098999263142862940) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473723) (lf 120953527566384) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11208417415) (lf 3375485) (lf 11208417415) (lf 11208417415)) (node (lf 12617859212) (lf 9150404808059149271080) (lf 12617859212) (lf 12617859212)) (node (lf 7852499029) (lf 76972189679628) (lf 7852499029) (lf 7852499029)) (node (lf 16443547861) (lf 936839991353720844) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161436819) (lf 116559171977292) (lf 14161436819) (lf 14161436819)) (node (lf 30239992635415) (lf 8855301942174068244526) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555816989) (lf 134153237332004) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664395965) (lf 828743702544842772) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 33537050976269) (lf 1116992771199516688) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311901) (lf 7896134307331279798330) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990891) (lf 127556168122424) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 134155988795428) (lf 3457297) (lf 3457297))) (node (node (lf 319523) (lf 7822203199355556839452) (lf 319523) (lf 319523)) (node (lf 120410416439435) (lf 1117024657037197388) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194347) (lf 945837294735736852) (lf 16175194347) (lf 16175194347)) (node (lf 3293509) (lf 9003001997752602951730) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11476787339) (lf 116561319460880) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260774) (lf 9298023796645367906344) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134155184283796) (lf 105012756578316) (lf 134155184283796) (lf 134155184283796)) (node (lf 16577650871) (lf 1044936278015410188) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220741) (lf 1135023667417153620) (lf 1220741) (lf 1220741)) (node (lf 35737953558569) (lf 8265096203806836424750) (lf 35737953558569) (lf 35737953558569)) (node (lf 105181121531399715726983244) (lf 91266713640998) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 115457138689183988937637950) (lf 114359142285332) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506840682645) (lf 1080969471201902608) (lf 121506840682645) (lf 121506840682645)) (node (lf 1548445) (lf 1135012667535753280) (lf 1548445) (lf 1548445)) (node (lf 16577798375) (lf 15570878655) (lf 16577798375) (lf 16577798375)) (node (lf 3473695) (lf 9002812842170206535722) (lf 3473695) (lf 3473695))) (node (node (lf 100617059377319) (lf 864776895462899740) (lf 100617059377319) (lf 100617059377319)) (node (lf 1695823) (lf 9150593983432754987092) (lf 1695823) (lf 1695823)) (node (lf 1657395039200706608) (lf 101164197019696) (lf 1657395039200706608) (lf 1657395039200706608)) (node (lf 3539287) (lf 990893080339775544) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 114362766164042) (lf 1138823)) (node (lf 1333096279248805924) (lf 8265096193911231774748) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 16107962577) (lf 105014501638182) (lf 16107962577) (lf 16107962577)) (node (lf 16577880243) (lf 127555966402620) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 107214061273134) (lf 5301985295) (lf 5301985295)) (node (lf 11289920813158002606098) (lf 8265123222106065813544) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 794709) (lf 945860935041040404) (lf 794709) (lf 794709)) (node (lf 2056315) (lf 990868891083964428) (lf 2056315) (lf 2056315))) (node (node (lf 12416376981) (lf 837761893560287248) (lf 12416376981) (lf 12416376981)) (node (lf 2039993) (lf 8265006136212335362102) (lf 2039993) (lf 2039993)) (node (lf 778327) (lf 13959422000) (lf 778327) (lf 778327)) (node (lf 8658034753) (lf 7248150564) (lf 8658034753) (lf 8658034753))) (node (node (lf 86441664369572614215221262) (lf 1135023662652096528) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268019740704) (lf 9298167925027583557696) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1117024664621465768) (lf 15570960479) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3162419) (lf 114362765885488) (lf 3162419) (lf 3162419)))) (node (node (node (lf 303109) (lf 3277173) (lf 9003002015344788996178) (lf 303109)) (node (lf 10994736881380117200906) (lf 7822203205952626606120) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8043744303020015894674) (lf 15571083400) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664576213) (lf 666609713080860684) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5570207763) (lf 927848738507571264) (lf 5570207763) (lf 5570207763)) (node (lf 12685090965) (lf 7600896323561772761134) (lf 12685090965) (lf 12685090965)) (node (lf 138003407855819) (lf 13288333348) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366109) (lf 114359141793812) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361555) (lf 954858784151683088) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393259) (lf 7822284280641524072506) (lf 138001394393259) (lf 138001394393259)) (node (lf 942181) (lf 990896933328093234) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 114362765885476) (lf 3285391) (lf 3285391))) (node (node (lf 4362346525) (lf 7084306414808068325404) (lf 4362346525) (lf 4362346525)) (node (lf 963883583311200390) (lf 981902372551442508) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788193594314408036) (lf 134153237332076) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277117) (lf 134148204101680) (lf 3277117) (lf 3277117)))) (node (node (node (lf 11342520455) (lf 3473789) (lf 11342520455) (lf 11342520455)) (node (lf 26941189349415) (lf 7822257249148155150376) (lf 26941189349415) (lf 26941189349415)) (node (lf 7852433429) (lf 860290892316508172) (lf 7852433429) (lf 7852433429)) (node (lf 8121147447) (lf 114358604922892) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243008891726479364) (lf 123156241842252) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 93696104730989123407757334) (lf 954858784151928878) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398229021) (lf 860285396503117862) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153060609606779068) (lf 846758101054357524) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 85837127663781805736280084) (lf 927843783054671888) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559227) (lf 9150548933142830039098) (lf 12953559227) (lf 12953559227)) (node (lf 7852630117) (lf 108864470483004) (lf 7852630117) (lf 7852630117)) (node (lf 3227925) (lf 9002812839971183280166) (lf 3227925) (lf 3227925))) (node (node (lf 1400995) (lf 9150368772665060474908) (lf 1400995) (lf 1400995)) (node (lf 1053955576127045770) (lf 8265096221399022469198) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943823) (lf 101164197019684) (lf 16040943823) (lf 16040943823)) (node (lf 3260747) (lf 127556637884472) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13624500363) (lf 136350381572112) (lf 13624500363) (lf 13624500363)) (node (lf 35737416622121) (lf 1008898681950797864) (lf 35737416622121) (lf 35737416622121)) (node (lf 7986667543) (lf 105013292859412) (lf 7986667543) (lf 7986667543)) (node (lf 66528440393785) (lf 909835985775837196) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14295474325) (lf 1117010368419266646) (lf 14295474325) (lf 14295474325)) (node (lf 1405158271937331240) (lf 8265105211006091182126) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 123709890977949) (lf 860288695306485802) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105535) (lf 9002956945263654748180) (lf 2105535) (lf 2105535))) (node (node (lf 103914386137229) (lf 116553870311440) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 9150512907644345892928) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 13288439903) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 990889780730806320) (lf 3195173) (lf 3195173))) (node (node (lf 127005875314855) (lf 8855301932278463594524) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912858300615) (lf 9298276022413756923988) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507124957392) (lf 120955406614576) (lf 132507124957392) (lf 132507124957392)) (node (lf 3440987) (lf 114362498383932) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204363) (lf 3260781) (lf 1044956073385754698) (lf 1204363)) (node (lf 128105521160329) (lf 8043744272225569259548) (lf 128105521160329) (lf 128105521160329)) (node (lf 12470512453668972429395) (lf 105015306944562) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 9224480056519836713138) (lf 114362766393418) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706439) (lf 1080971124630487086) (lf 13892706439) (lf 13892706439)) (node (lf 16308953267) (lf 8855446054063609479208) (lf 16308953267) (lf 16308953267)) (node (lf 1549304248956272724) (lf 127556167827476) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16980599027) (lf 846758097832935444) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416360585) (lf 954855485616750608) (lf 12416360585) (lf 12416360585)) (node (lf 16711622825) (lf 1080963973643862070) (lf 16711622825) (lf 16711622825)) (node (lf 1827031) (lf 120952655151152) (lf 1827031) (lf 1827031)) (node (lf 17249050873) (lf 909828284765110308) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564833) (lf 1117010363385823248) (lf 1564833) (lf 1564833)) (node (lf 1153027620231151776) (lf 954876376337989708) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315742763) (lf 127557443248210) (lf 7315742763) (lf 7315742763)) (node (lf 3326259) (lf 115462680231984) (lf 3326259) (lf 3326259)))) (node (node (node (lf 81373256810629) (lf 3309943) (lf 134155988795500) (lf 81373256810629)) (node (lf 12550758539) (lf 9150368779262130241576) (lf 12550758539) (lf 12550758539)) (node (lf 1744981) (lf 666609717040283660) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 666609717912698892) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10134659219) (lf 1008913531800387648) (lf 10134659219) (lf 10134659219)) (node (lf 103366442500244) (lf 9150422825756193669166) (lf 103366442500244) (lf 103366442500244)) (node (lf 9224371956933029675210) (lf 13959421988) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 81371108605972) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627475) (lf 1080959575597105168) (lf 12550627475) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 9150449853951027707962) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892581) (lf 1098983324385181746) (lf 1892581) (lf 1892581)) (node (lf 3383707) (lf 115462680231972) (lf 3383707) (lf 3383707))) (node (node (lf 6510092321) (lf 8043537106642709839900) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 1135024762163740748) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314358860) (lf 909804099670196236) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3440961) (lf 1098987172675878962) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2885787659) (lf 3383707) (lf 2885787659) (lf 2885787659)) (node (lf 61026049810471) (lf 864783492532666408) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852433429) (lf 909804096918732812) (lf 7852433429) (lf 7852433429)) (node (lf 16712130803) (lf 76973062094860) (lf 16712130803) (lf 16712130803))) (node (node (lf 1243039678521843716) (lf 136352529055820) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 101717107859607) (lf 1080959575597350958) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555767837) (lf 108862791999526) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056879) (lf 1098987170662613012) (lf 1056879) (lf 1056879))) (node (node (lf 86322065875085) (lf 1116994970222805008) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107357) (lf 9298276008120105762874) (lf 12685107357) (lf 12685107357)) (node (lf 7852564517) (lf 1098983325056270396) (lf 7852564517) (lf 7852564517)) (node (lf 3293463) (lf 1044938478783528998) (lf 3293463) (lf 3293463))) (node (node (lf 10773348921001831055364) (lf 7822239228152575868956) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7315497035) (lf 9298122896727891165262) (lf 7315497035) (lf 7315497035)) (node (lf 16040714415) (lf 15570370596) (lf 16040714415) (lf 16040714415)) (node (lf 3408207) (lf 1044946176572997688) (lf 3408207) (lf 3408207)))) (node (node (node (lf 15944059559941) (lf 89620667269148) (lf 15944059559941) (lf 15944059559941)) (node (lf 62126769446959) (lf 7822347321140702724136) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804116164759) (lf 860280997248581652) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775554745) (lf 936859782563315724) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838921751) (lf 1135043458626453624) (lf 5838921751) (lf 5838921751)) (node (lf 12416639145) (lf 8265123225404600696878) (lf 12416639145) (lf 12416639145)) (node (lf 139103322218709) (lf 945860936517435434) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023663) (lf 1099005862360285204) (lf 2023663) (lf 2023663))) (node (node (lf 6936696433977169445004) (lf 131948912148496) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516143) (lf 9150539929242110165056) (lf 516143) (lf 516143)) (node (lf 9076870068535266164902) (lf 945866985240674378) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326245) (lf 909828284765110320) (lf 3326245) (lf 3326245))) (node (node (lf 127005875298439) (lf 954848888547278876) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912858267791) (lf 9150593986731289870426) (lf 114912858267791) (lf 114912858267791)) (node (lf 1990771) (lf 108863597641778) (lf 1990771) (lf 1990771)) (node (lf 3178845) (lf 1044956072446230588) (lf 3178845) (lf 3178845)))))) (node (node (node (node (node (lf 155659) (lf 3408225) (lf 15570960582) (lf 155659)) (node (lf 8486322024707295297670) (lf 1116978477548535836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092566125265038) (lf 12818571300) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8255332403) (lf 909828288926007352) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537246853) (lf 981891931620196380) (lf 10537246853) (lf 10537246853)) (node (lf 62126769446929) (lf 8855392010868080934952) (lf 62126769446929) (lf 62126769446929)) (node (lf 1108007568553853078) (lf 860290892853379092) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956185273) (lf 9002920912068589207564) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1761431) (lf 85767007469584) (lf 1761431) (lf 1761431)) (node (lf 136901614297257) (lf 9298239972726016966702) (lf 136901614297257) (lf 136901614297257)) (node (lf 1008927827197329564) (lf 1098983323848310826) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105473) (lf 114360618139684) (lf 2105473) (lf 2105473))) (node (node (lf 270363) (lf 1008919572671741968) (lf 270363) (lf 270363)) (node (lf 1581121) (lf 9298122889031309770816) (lf 1581121) (lf 1581121)) (node (lf 132506789388457) (lf 111063493083210) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162411) (lf 114361826246704) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 115462680445010) (lf 7158066364012550996100)) (node (lf 1044936279962468488) (lf 9298239962830412316700) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 120410953392339) (lf 111059801989194) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724936103172250681428) (lf 13959757932) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1225005488064806924) (lf 954870335600754742) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 8929061901273685835922) (lf 9298275998224501112872) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357895706) (lf 105014500835364) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 891803995616886804) (lf 16846315707) (lf 16846315707))) (node (node (lf 101165137297544) (lf 1116985074618007568) (lf 101165137297544) (lf 101165137297544)) (node (lf 94902964506261946789871642) (lf 8855392018564662329398) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 123709890896033) (lf 134148203995184) (lf 123709890896033) (lf 123709890896033)) (node (lf 17249018081) (lf 127555965780004) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826971) (lf 1117015860944044048) (lf 1826971) (lf 1826971)) (node (lf 696397) (lf 1117005965339246668) (lf 696397) (lf 696397)) (node (lf 16846250155) (lf 120959097733212) (lf 16846250155) (lf 16846250155)) (node (lf 3359035) (lf 990907372917112880) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355786375) (lf 3539321) (lf 13355786375) (lf 13355786375)) (node (lf 12617859212) (lf 7822239234749645635624) (lf 12617859212) (lf 12617859212)) (node (lf 5704933397) (lf 860280996711710732) (lf 5704933397) (lf 5704933397)) (node (lf 139104664461525) (lf 114358604824588) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161207443) (lf 1135014321366990912) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 7896071250339426730030) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 15570034724) (lf 1810525) (lf 1810525)) (node (lf 139105067049149) (lf 936849887495389204) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8043618171440365453450) (lf 100060658843664) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222026781) (lf 1080966172667117626) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990887) (lf 114362028589112) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 127558113525796) (lf 3375377) (lf 3375377))) (node (node (lf 1843361) (lf 6862972507520915324956) (lf 1843361) (lf 1843361)) (node (lf 12175328519691929477130) (lf 1080987063388209228) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 7584210991) (lf 846758102933405716) (lf 7584210991) (lf 7584210991)) (node (lf 3178821) (lf 1098992670234017842) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10403029131) (lf 107214061027344) (lf 10403029131) (lf 10403029131)) (node (lf 96218744414351) (lf 8265006128515753967656) (lf 96218744414351) (lf 96218744414351)) (node (lf 134155184283858) (lf 990868890211549196) (lf 134155184283858) (lf 134155184283858)) (node (lf 16577880247) (lf 7453313345080875483148) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312389) (lf 1008922877850550356) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 9150512897748741242926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51132995575837) (lf 990896932522786854) (lf 51132995575837) (lf 51132995575837)) (node (lf 974959) (lf 9002920916466635718676) (lf 974959) (lf 974959))) (node (node (lf 121508719730843) (lf 963875879145439248) (lf 121508719730843) (lf 121508719730843)) (node (lf 16980123837) (lf 1008911876090331200) (lf 16980123837) (lf 16980123837)) (node (lf 7449927719) (lf 115462009249874) (lf 7449927719) (lf 7449927719)) (node (lf 3522845) (lf 1044956070969835558) (lf 3522845) (lf 3522845))) (node (node (lf 88858040197222780681601030) (lf 8264979100320919928860) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6241755149) (lf 8855419056655101018196) (lf 6241755149) (lf 6241755149)) (node (lf 1657386792662171696) (lf 990883186614173734) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 3277139) (lf 1098992670636671032) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 134153707094124) (lf 1204357)) (node (lf 31339370061863) (lf 8265069172313467502620) (lf 31339370061863) (lf 31339370061863)) (node (lf 16107839694) (lf 81372988039188) (lf 16107839694) (lf 16107839694)) (node (lf 16443662547) (lf 101164197445688) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973575) (lf 1116985077504344104) (lf 1140973575) (lf 1140973575)) (node (lf 63225878470707) (lf 8855401018067335692328) (lf 63225878470707) (lf 63225878470707)) (node (lf 794711) (lf 909808494965243924) (lf 794711) (lf 794711)) (node (lf 1121531563521933496) (lf 1098992667683880972) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14429642887) (lf 1134992876326060048) (lf 14429642887) (lf 14429642887)) (node (lf 16711688377) (lf 7822257256844736544822) (lf 16711688377) (lf 16711688377)) (node (lf 1135030266232471708) (lf 13288333360) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658067521) (lf 111055640854564) (lf 8658067521) (lf 8658067521))) (node (node (lf 221199) (lf 1008922871206674448) (lf 221199) (lf 221199)) (node (lf 96718788228421268288241712) (lf 9298140903429819285568) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9150666052579048063144) (lf 115462680338514) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408175) (lf 13960265776) (lf 3408175) (lf 3408175)))) (node (node (node (lf 106501) (lf 3539313) (lf 15570960492) (lf 106501)) (node (lf 10994520702000933650442) (lf 7084333443002902364200) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 133605361377491) (lf 120955406639196) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028083) (lf 15570370668) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1204243) (lf 105558217064483) (lf 1204243) (lf 1204243)) (node (lf 12685041813) (lf 8855256906177794457646) (lf 12685041813) (lf 12685041813)) (node (lf 138003542139083) (lf 105015708942372) (lf 138003542139083) (lf 138003542139083)) (node (lf 9298289549712696230074) (lf 828743699055116308) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959660571) (lf 864786790262095888) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124557991190806554) (lf 9150593966940080570422) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1153045214564843680) (lf 909832140035276850) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 17248821441) (lf 15570878500) (lf 17248821441) (lf 17248821441))) (node (node (lf 8191210140627507527822) (lf 1135043453861691408) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118211393151111) (lf 1080980466318344268) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930661) (lf 15570821228) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506491) (lf 1098999263142838320) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355901063) (lf 3391869) (lf 13355901063) (lf 13355901063)) (node (lf 12617859212) (lf 9297978760649094119464) (lf 12617859212) (lf 12617859212)) (node (lf 6241820693) (lf 860285394758287372) (lf 6241820693) (lf 6241820693)) (node (lf 9298276040563618513108) (lf 1044926382410612748) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7748434236364146507923) (lf 116561319460940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 9150449847353957941294) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398294605) (lf 134148203995172) (lf 51133398294605) (lf 51133398294605)) (node (lf 1153060609606975708) (lf 891816090244972564) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51129237020685) (lf 1135007169977434128) (lf 51129237020685) (lf 51129237020685)) (node (lf 1423205656265465914) (lf 8855392020763685584954) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1990851) (lf 105015709368376) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 134148204101668) (lf 3490065) (lf 3490065))) (node (node (lf 352291) (lf 7895990175650529263644) (lf 352291) (lf 352291)) (node (lf 129207314768011) (lf 1135039055815114828) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194343) (lf 1098959682066612244) (lf 16175194343) (lf 16175194343)) (node (lf 3342661) (lf 1099005864373551154) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13624270987) (lf 117660831105040) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260750) (lf 954855485617045544) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 76973062479884) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 828739304498331660) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14295408773) (lf 981902379597906006) (lf 14295408773) (lf 14295408773)) (node (lf 66524816023607) (lf 8855392014166615818286) (lf 66524816023607) (lf 66524816023607)) (node (lf 105180088500219139439820828) (lf 1098983323579875366) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2105595) (lf 1098992668220751892) (lf 2105595) (lf 2105595))) (node (node (lf 103914654638221) (lf 1116998268757737488) (lf 103914654638221) (lf 103914654638221)) (node (lf 2072765) (lf 7822347334334842257472) (lf 2072765) (lf 2072765)) (node (lf 15638257863) (lf 15570878559) (lf 15638257863) (lf 15638257863)) (node (lf 3490079) (lf 1044946175633473578) (lf 3490079) (lf 3490079))) (node (node (lf 96218610196615) (lf 7822284264148849655836) (lf 96218610196615) (lf 96218610196615)) (node (lf 1504253957890457614) (lf 9298167936022699835476) (lf 1504253957890457614) (lf 1504253957890457614)) (node (lf 132507192074449) (lf 13288669232) (lf 132507192074449) (lf 132507192074449)) (node (lf 3293529) (lf 9003002001051137835064) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 1098992671844630602) (lf 1204359)) (node (lf 101716168335497) (lf 8855392004271011168284) (lf 101716168335497) (lf 101716168335497)) (node (lf 1728595) (lf 93467615944746) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 13960265864) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222795) (lf 954870335063883822) (lf 11745222795) (lf 11745222795)) (node (lf 11289920815357025861650) (lf 8855419032465845207080) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120967253) (lf 945837291984273428) (lf 8120967253) (lf 8120967253)) (node (lf 8389615707) (lf 127552744947724) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416376969) (lf 864783491727163408) (lf 12416376969) (lf 12416376969)) (node (lf 12953526441) (lf 8855301946572114755638) (lf 12953526441) (lf 12953526441)) (node (lf 778319) (lf 115461539381296) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 108863596937252) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319067) (lf 981902372551442448) (lf 1319067) (lf 1319067)) (node (lf 869299194305118368) (lf 9150666030031676768320) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1117024664621449384) (lf 13959528543) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3195187) (lf 990902974870536240) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9463472261) (lf 3309941) (lf 1098993765584830546) (lf 9463472261)) (node (lf 12550791339) (lf 8043564134837543878696) (lf 12550791339) (lf 12550791339)) (node (lf 8929188018558074372242) (lf 9127690335) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549875) (lf 6789068428839538032652) (lf 16980549875) (lf 16980549875))) (node (node (lf 3422740499) (lf 954870336271843392) (lf 3422740499) (lf 3422740499)) (node (lf 16443220153) (lf 7822257252446690033710) (lf 16443220153) (lf 16443220153)) (node (lf 120410684874907) (lf 111063492804644) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366077) (lf 945837291111579668) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361547) (lf 963865983540641808) (lf 10537361547) (lf 10537361547)) (node (lf 102816351084699) (lf 8043645209526441345082) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 990889780932476978) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 990902974870536228) (lf 3293443) (lf 3293443))) (node (node (lf 6509830173) (lf 756690504405811228) (lf 6509830173) (lf 6509830173)) (node (lf 1035941177349128326) (lf 1008923970718318668) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429734148749317144652) (lf 134148204101727) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3350935) (lf 909835988325974066) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11342520453) (lf 3506557) (lf 11342520453) (lf 11342520453)) (node (lf 61026184060971) (lf 8264979106917989695528) (lf 61026184060971) (lf 61026184060971)) (node (lf 7852499029) (lf 108864470089740) (lf 7852499029) (lf 7852499029)) (node (lf 7986798647) (lf 945832893065068556) (lf 7986798647) (lf 7986798647))) (node (node (lf 1243039678521843730) (lf 131948912148515) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 93696104730988573316399126) (lf 963865983540887598) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718605853) (lf 860288695038050342) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548161054572732) (lf 909835986312708116) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 85837127663781805736280076) (lf 954865381221548048) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548475) (lf 9150593969139103825978) (lf 1548475) (lf 1548475)) (node (lf 893029) (lf 945860937725395004) (lf 893029) (lf 893029)) (node (lf 3277077) (lf 936849888703348774) (lf 3277077) (lf 3277077))) (node (node (lf 1466531) (lf 9297942725255005323292) (lf 1466531) (lf 1466531)) (node (lf 1053962173196812426) (lf 8855392031758801862734) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943791) (lf 13288669220) (lf 16040943791) (lf 16040943791)) (node (lf 3293515) (lf 1098987173078532152) (lf 3293515) (lf 3293515)))) (node (node (node (lf 7453250302387237781643) (lf 136352529055760) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189333009) (lf 1080956277062467624) (lf 26941189333009) (lf 26941189333009)) (node (lf 12618104422856248672278) (lf 81370236092436) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121131065) (lf 114362497990668) (lf 8121131065) (lf 8121131065))) (node (node (lf 14295408773) (lf 1135024766928781398) (lf 14295408773) (lf 14295408773)) (node (lf 1405189058262908968) (lf 8855401021365870575662) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 139103053766869) (lf 108863060434986) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056439) (lf 1044956069761875988) (lf 2056439) (lf 2056439))) (node (node (lf 121506572181645) (lf 117653516156944) (lf 121506572181645) (lf 121506572181645)) (node (lf 532543) (lf 7896161332227578953792) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 134153707708532) (lf 16577781959) (lf 16577781959)) (node (lf 3227941) (lf 1098976173398310960) (lf 3227941) (lf 3227941))) (node (node (lf 100617059360903) (lf 9150449837458353291292) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405666967755) (lf 8265123247394833252438) (lf 131405666967755) (lf 131405666967755)) (node (lf 140753663541456) (lf 15570370608) (lf 140753663541456) (lf 140753663541456)) (node (lf 3473755) (lf 936859785784541244) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335435) (lf 3309933) (lf 990902975944425546) (lf 1335435)) (node (lf 101166412513416) (lf 8265123215508996046876) (lf 101166412513416) (lf 101166412513416)) (node (lf 12470404365078758055954) (lf 97865662455858) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 2007157) (lf 127556905926730) (lf 2007157) (lf 2007157))) (node (node (lf 13892968591) (lf 1116988373152940067) (lf 13892968591) (lf 13892968591)) (node (lf 12550824083) (lf 9150593959243499175976) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 127553281712148) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 108861583556628) (lf 16980599019) (lf 16980599019))) (node (node (lf 12416458889) (lf 963862685005709328) (lf 12416458889) (lf 12416458889)) (node (lf 1531963) (lf 1116992771199696950) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 15570821168) (lf 1827023) (lf 1827023)) (node (lf 17249050865) (lf 114361557778468) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826977) (lf 1135024762163740688) (lf 1826977) (lf 1826977)) (node (lf 1153027620231119008) (lf 963883575726948428) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181262891) (lf 115461539594322) (lf 7181262891) (lf 7181262891)) (node (lf 3359031) (lf 120960238452784) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617434119) (lf 3375481) (lf 2617434119) (lf 2617434119)) (node (lf 15772115115) (lf 9297942731852075089960) (lf 15772115115) (lf 15772115115)) (node (lf 696403) (lf 105012755988492) (lf 696403) (lf 696403)) (node (lf 16980582645) (lf 76969035464716) (lf 16980582645) (lf 16980582645))) (node (node (lf 10403094675) (lf 1080969471201902627) (lf 10403094675) (lf 10403094675)) (node (lf 134153036562610) (lf 9297996778346138517550) (lf 134153036562610) (lf 134153036562610)) (node (lf 8191345281055680184474) (lf 115461539381284) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 1098959680723877908) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111123) (lf 1116988373152940048) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 9298023806540972556346) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925349) (lf 860290895269298232) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 120960238452772) (lf 3244301) (lf 3244301))) (node (node (lf 1319069) (lf 8264898035527627112476) (lf 1319069) (lf 1319069)) (node (lf 50033081294923) (lf 1008926169741606988) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 114358605643788) (lf 1957999) (lf 1957999)) (node (lf 3473729) (lf 7748542335944778924082) (lf 3473729) (lf 3473729)))) (node (node (node (lf 5033271307) (lf 3408255) (lf 5033271307) (lf 5033271307)) (node (lf 91276186993368266130636814) (lf 7600923341861002149928) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 134705007206611) (lf 114358605307916) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130791) (lf 891810592149880844) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312403) (lf 138551552344140) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 1116988373153185838) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057741) (lf 909832139229970470) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056863) (lf 936859783100186644) (lf 1056863) (lf 1056863))) (node (node (lf 103914386186389) (lf 1135009369000722448) (lf 103914386186389) (lf 103914386186389)) (node (lf 16980091067) (lf 927847081589702720) (lf 16980091067) (lf 16980091067)) (node (lf 827429) (lf 111063963525194) (lf 827429) (lf 827429)) (node (lf 3375389) (lf 127556637736998) (lf 3375389) (lf 3375389))) (node (node (lf 1315106069256880132) (lf 9150404801462079504412) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5167996941) (lf 8265105231896812109908) (lf 5167996941) (lf 5167996941)) (node (lf 8855513644349823500462) (lf 91268592304166) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3457359) (lf 909828287046959160) (lf 3457359) (lf 3457359)))) (node (node (node (lf 42333143965709) (lf 107212853313564) (lf 42333143965709) (lf 42333143965709)) (node (lf 62125695688721) (lf 8855364989270316662824) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804116066455) (lf 105013292957716) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775456441) (lf 7748542315054057996300) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10256777044238822162438) (lf 756690501989793808) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1515703) (lf 8855446057362144362542) (lf 1515703) (lf 1515703)) (node (lf 123709890928797) (lf 990896932791222314) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023615) (lf 1098959680724369428) (lf 2023615) (lf 2023615))) (node (node (lf 8117288054694580748428) (lf 136347495530512) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1581247) (lf 9298113881832055013440) (lf 1581247) (lf 1581247)) (node (lf 136905372803303) (lf 990902981514461258) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162407) (lf 114361557778480) (lf 3162407) (lf 3162407))) (node (node (lf 6715398561535624495238) (lf 963856087936237596) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405666967695) (lf 9298167939321234718810) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986913395) (lf 114361155780658) (lf 7986913395) (lf 7986913395)) (node (lf 3244381) (lf 127555966173244) (lf 3244381) (lf 3244381)))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3440993) (lf 13960265836) (lf 9518673074317735018500)) (node (lf 1384489) (lf 1134992876326453276) (lf 1384489) (lf 1384489)) (node (lf 8781650092016033906830) (lf 15570821215) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 114361558433848) (lf 7718199347) (lf 7718199347))) (node (node (lf 85771370446980) (lf 878307491728326696) (lf 85771370446980) (lf 85771370446980)) (node (lf 11216124835161333678120) (lf 9150539916047970631720) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 9076798001593970114710) (lf 108864470155284) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284712) (lf 990906276626792460) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12282159251) (lf 1008892084880637968) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 9298276001523035996206) (lf 16711622839) (lf 16711622839)) (node (lf 9298167940976811344028) (lf 105015306240048) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658067577) (lf 101158828245028) (lf 8658067577) (lf 8658067577))) (node (node (lf 270359) (lf 1117005965339246608) (lf 270359) (lf 270359)) (node (lf 35738222010417) (lf 8265123235300205346880) (lf 35738222010417) (lf 35738222010417)) (node (lf 136904835899561) (lf 111057922941002) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244331) (lf 990895278289027120) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3457393) (lf 1098993771758911570) (lf 1089541)) (node (lf 127555698237576) (lf 9298275991627431346204) (lf 127555698237576) (lf 127555698237576)) (node (lf 133605092925651) (lf 13959757919) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724918087124272316500) (lf 134154378346612) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10035244966473436872716) (lf 864793393975787578) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 12685090995) (lf 7084369475098456277038) (lf 12685090995) (lf 12685090995)) (node (lf 121510733439179) (lf 105014769303588) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 936839991890591764) (lf 16846250203) (lf 16846250203))) (node (node (lf 101165808402568) (lf 1134999473395925008) (lf 101165808402568) (lf 101165808402568)) (node (lf 94905178124558541550665770) (lf 9150539923744552026166) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1013431976714698912) (lf 860288695843356722) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17249018049) (lf 111063962566692) (lf 17249018049) (lf 17249018049))) (node (node (lf 1237135) (lf 1135030259721961488) (lf 1237135) (lf 1237135)) (node (lf 630789) (lf 963886874261880908) (lf 630789) (lf 630789)) (node (lf 15772246187) (lf 120953527591004) (lf 15772246187) (lf 15772246187)) (node (lf 3391803) (lf 1098993765584617520) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 1540266) (lf 8264961092519480180776) (lf 1540266) (lf 1540266)) (node (lf 64327135158293) (lf 765688908842614796) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549861) (lf 127552744357900) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013756563) (lf 113262784528460) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796967) (lf 8043645202929371578414) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555817037) (lf 12818677796) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304224719069) (lf 7748461254658811691028) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1286173) (lf 954863182198259728) (lf 1286173) (lf 1286173)) (node (lf 68723839311931) (lf 1116994970222952506) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892547) (lf 945860937456959544) (lf 1892547) (lf 1892547)) (node (lf 3408145) (lf 120953527566372) (lf 3408145) (lf 3408145))) (node (node (lf 15101075617) (lf 7084333436405832597532) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519692063694858) (lf 1117015860944044108) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7449927727) (lf 108861584375828) (lf 7449927727) (lf 7449927727)) (node (lf 3227973) (lf 9002956961756329164850) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11476770955) (lf 107215269134352) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971431) (lf 8855301938875533361192) (lf 131403384971431) (lf 131403384971431)) (node (lf 120960574963860) (lf 127556167761932) (lf 120960574963860) (lf 120960574963860)) (node (lf 16577781975) (lf 936849886958518284) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286293) (lf 1080980471888609364) (lf 1286293) (lf 1286293)) (node (lf 9076653869361651826838) (lf 7896161322331974303790) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718556701) (lf 127556167974950) (lf 68725718556701) (lf 68725718556701)) (node (lf 909407) (lf 945870280889876500) (lf 909407) (lf 909407))) (node (node (lf 88521223348365) (lf 981890277923356688) (lf 88521223348365) (lf 88521223348365)) (node (lf 16980123837) (lf 1080969471202000960) (lf 16980123837) (lf 16980123837)) (node (lf 7986798631) (lf 120959568175196) (lf 7986798631) (lf 7986798631)) (node (lf 3359007) (lf 127554489778214) (lf 3359007) (lf 3359007))) (node (node (lf 88859811120685952419553314) (lf 9150422815860589019164) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7315496973) (lf 9298140914424935563348) (lf 7315496973) (lf 7315496973)) (node (lf 13577380161132323242032) (lf 127554490007590) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3293523) (lf 945857084065988664) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 990906280787542090) (lf 1335429)) (node (lf 31339370061861) (lf 7896161312436369653788) (lf 31339370061861) (lf 31339370061861)) (node (lf 131956429430990) (lf 12818907172) (lf 131956429430990) (lf 131956429430990)) (node (lf 16443662515) (lf 1098979473275912248) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154255887) (lf 878307492130979886) (lf 3154255887) (lf 3154255887)) (node (lf 11289668611578869858322) (lf 9150548923247225389096) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8120967255) (lf 114362028294164) (lf 8120967255) (lf 8120967255)) (node (lf 1153058410315186360) (lf 945832894810177548) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429905047) (lf 783718697226534928) (lf 14429905047) (lf 14429905047)) (node (lf 1515689) (lf 864791189114060854) (lf 1515689) (lf 1515689)) (node (lf 794719) (lf 111063492804656) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 13959036964) (lf 8658034801) (lf 8658034801))) (node (node (lf 778267) (lf 1080980466318344208) (lf 778267) (lf 778267)) (node (lf 96718788228421268288241696) (lf 8855446067257749012544) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1080992019110461608) (lf 120960238477404) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3457327) (lf 15570878512) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483200005) (lf 3178869) (lf 134155989549172) (lf 2483200005)) (node (lf 10994736881380318601250) (lf 783718699239850024) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 133605361344659) (lf 15570821256) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905641320661) (lf 134155988959348) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1543675923) (lf 105564055633984) (lf 1543675923) (lf 1543675923)) (node (lf 16443220147) (lf 7084387489496965791790) (lf 16443220147) (lf 16443220147)) (node (lf 121510733373595) (lf 105015977410596) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 846758097833033748) (lf 2072701) (lf 2072701))) (node (node (lf 6107144219) (lf 95662612267024) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648939) (lf 864793388137316410) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 114362028539954) (lf 843877) (lf 843877)) (node (lf 9482761497348356702400) (lf 13288439844) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1318945) (lf 6420223628153316507676) (lf 1318945) (lf 1318945)) (node (lf 127007486173319) (lf 1117009263874179148) (lf 127007486173319) (lf 127007486173319)) (node (lf 68727060930637) (lf 15570141279) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522875) (lf 15570141232) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (node (lf 1540236) (lf 7084387486198430908456) (lf 1540236) (lf 1540236)) (node (lf 958549) (lf 860288693293219852) (lf 958549) (lf 958549)) (node (lf 2023543) (lf 828739301008605196) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 117660831105100) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 9298023799943902789678) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398294557) (lf 860280998456541222) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606975676) (lf 7453331363877431509012) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 51131384569877) (lf 864793387331960848) (lf 51131384569877) (lf 51131384569877)) (node (lf 1423205656064114716) (lf 9150539925943575281722) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 8929278100447367282850) (lf 101162318291000) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522833) (lf 114360349753382) (lf 3522833) (lf 3522833))) (node (node (lf 417827) (lf 8264925057125391384604) (lf 417827) (lf 417827)) (node (lf 1053962173398212802) (lf 1135043453861691468) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194319) (lf 91268592222244) (lf 16175194319) (lf 16175194319)) (node (lf 3162443) (lf 1098976173398786098) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11476885643) (lf 123158389325840) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664227982) (lf 963862685006004264) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7986667603) (lf 1098983321835044876) (lf 7986667603) (lf 7986667603)) (node (lf 2039929) (lf 936852085981806604) (lf 2039929) (lf 2039929))) (node (node (lf 1745045) (lf 1008923977362178134) (lf 1745045) (lf 1745045)) (node (lf 66524279136297) (lf 9150539919346505515054) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709890978005) (lf 105014769352746) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105591) (lf 8117513229723985657876) (lf 2105591) (lf 2105591))) (node (node (lf 121506840682637) (lf 1135012667535654928) (lf 121506840682637) (lf 121506840682637)) (node (lf 16980091037) (lf 8265069192104676802624) (lf 16980091037) (lf 16980091037)) (node (lf 15638257831) (lf 15571083462) (lf 15638257831) (lf 15638257831)) (node (lf 3522847) (lf 1098971775352274986) (lf 3522847) (lf 3522847))) (node (node (lf 127005338443943) (lf 8043645193033766928412) (lf 127005338443943) (lf 127005338443943)) (node (lf 12322920488879339945998) (lf 9150666041026793046100) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 141303419314385) (lf 111059801817136) (lf 141303419314385) (lf 141303419314385)) (node (lf 3359067) (lf 127555697737784) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335431) (lf 3178861) (lf 1044950575827533898) (lf 1335431)) (node (lf 128105521160359) (lf 9150539909450900865052) (lf 128105521160359) (lf 128105521160359)) (node (lf 50033618231379) (lf 12818907184) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315699) (lf 15570878600) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706443) (lf 1008913530592428078) (lf 13892706443) (lf 13892706443)) (node (lf 12550856883) (lf 9150566937645734903848) (lf 12550856883) (lf 12550856883)) (node (lf 991317) (lf 990896931314827284) (lf 991317) (lf 991317)) (node (lf 8389615675) (lf 1098955282677858316) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805747849) (lf 92364077334544) (lf 10805747849) (lf 10805747849)) (node (lf 136902151184553) (lf 954863182198439990) (lf 136902151184553) (lf 136902151184553)) (node (lf 1843423) (lf 115455096930352) (lf 1843423) (lf 1843423)) (node (lf 8657969217) (lf 114361155076132) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319063) (lf 1008923970718318608) (lf 1319063) (lf 1319063)) (node (lf 1153027620231151800) (lf 9298239982621621616704) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925227) (lf 134154378182751) (lf 1925227) (lf 1925227)) (node (lf 3227955) (lf 127556905418800) (lf 3227955) (lf 3227955)))) (node (node (node (lf 10000343173) (lf 3342709) (lf 127558113656924) (lf 10000343173)) (node (lf 11745452171) (lf 8264925063722461151272) (lf 11745452171) (lf 11745452171)) (node (lf 8929206032956583854226) (lf 134149546344543) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662549) (lf 7453151215494289850380) (lf 16443662549) (lf 16443662549))) (node (node (lf 3422773267) (lf 963877535526600768) (lf 3422773267) (lf 3422773267)) (node (lf 16443187349) (lf 8264979110216524578862) (lf 16443187349) (lf 16443187349)) (node (lf 138003407855771) (lf 111057050353700) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329235005) (lf 990873288056373268) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550643867) (lf 981880382318559248) (lf 12550643867) (lf 12550643867)) (node (lf 138001260109995) (lf 8265006138411358617658) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 127556168073266) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 127556905418788) (lf 3318163) (lf 3318163))) (node (node (lf 4362346513) (lf 7822176177757792567324) (lf 4362346513) (lf 4362346513)) (node (lf 1035945575395639430) (lf 1080981565829988428) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788193594314408012) (lf 76974941143052) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3375425) (lf 945864785345003570) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92368171745412) (lf 3539325) (lf 92368171745412) (lf 92368171745412)) (node (lf 61026184060967) (lf 8855274917277769089064) (lf 61026184060967) (lf 61026184060967)) (node (lf 6241820693) (lf 108861047169036) (lf 6241820693) (lf 6241820693)) (node (lf 7986667575) (lf 990868890009862156) (lf 7986667575) (lf 7986667575))) (node (node (lf 1243039678052057092) (lf 131954482479180) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 101717107957927) (lf 981880382318805038) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555767885) (lf 860290894061338662) (lf 53332555767885) (lf 53332555767885)) (node (lf 1153060609204125884) (lf 127556637589524) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 85837127663780156267462668) (lf 1008908577555300368) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685107357) (lf 9298167921729048674362) (lf 12685107357) (lf 12685107357)) (node (lf 7315693605) (lf 990896933999181884) (lf 7315693605) (lf 7315693605)) (node (lf 3293461) (lf 8117396146029278461990) (lf 3293461) (lf 3293461))) (node (node (lf 1315073083908046852) (lf 7084369465202851627036) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8634058124478159274122) (lf 8043744299713359953998) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 13959757860) (lf 16040911055) (lf 16040911055)) (node (lf 3342667) (lf 936859785516105784) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1155085) (lf 138546786885648) (lf 1155085) (lf 1155085)) (node (lf 62125695688745) (lf 1116985074618302504) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804116164807) (lf 860278798225293332) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259515448) (lf 127556637523980) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1237015) (lf 1117015865977405536) (lf 1237015) (lf 1237015)) (node (lf 1405189058732695592) (lf 9150548926545760272430) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 121510733455517) (lf 909832139498405930) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056431) (lf 990873289130475540) (lf 2056431) (lf 2056431))) (node (node (lf 121508719730837) (lf 119852807847952) (lf 121508719730837) (lf 121508719730837)) (node (lf 516155) (lf 8265096213702441074752) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 134153707094111) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 846777889042399280) (lf 3260709) (lf 3260709))) (node (node (lf 127005875364007) (lf 9298023790048298139676) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912858300559) (lf 9150593984532266614870) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011731804368) (lf 9127690288) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3490139) (lf 127557309005884) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597579) (lf 3342701) (lf 127556905697354) (lf 1597579)) (node (lf 127555698237606) (lf 9298140883638609985564) (lf 127555698237606) (lf 127555698237606)) (node (lf 12470512451469814947858) (lf 101164197339192) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 68727329415253) (lf 111059802095690) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 927837190347636870) (lf 1116999921649516590) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 16308986035) (lf 9298167911833444024360) (lf 16308986035) (lf 16308986035)) (node (lf 51133398278219) (lf 105013293449236) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 114359141695508) (lf 16980599003) (lf 16980599003))) (node (node (lf 828750302433935496) (lf 981877083783626768) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 33539064487979) (lf 1135007169977614390) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843297) (lf 12818677808) (lf 1843297) (lf 1843297)) (node (lf 17249050849) (lf 127555697311780) (lf 17249050849) (lf 17249050849))) (node (node (lf 1269911) (lf 1008926169741606928) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 981897974504865868) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 1098993770618060882) (lf 16040943819) (lf 16040943819)) (node (lf 3424567) (lf 15570960432) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597689991) (lf 3408249) (lf 9597689991) (lf 9597689991)) (node (lf 15771984011) (lf 6863008542915004121128) (lf 15771984011) (lf 15771984011)) (node (lf 5704933397) (lf 76972189581324) (lf 5704933397) (lf 5704933397)) (node (lf 136905641205973) (lf 828739301008506892) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12013707411) (lf 1080971125838446656) (lf 12013707411) (lf 12013707411)) (node (lf 134152768077972) (lf 864786791067549742) (lf 134152768077972) (lf 134152768077972)) (node (lf 9224371956933029675162) (lf 120959097602084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 891810592686751764) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627467) (lf 1135002771930857488) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 954865381221695546) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990885) (lf 108864470450232) (lf 1990885) (lf 1990885)) (node (lf 3260685) (lf 15570960420) (lf 3260685) (lf 3260685))) (node (node (lf 12953329821) (lf 8855193845887406506012) (lf 12953329821) (lf 12953329821)) (node (lf 12175328519692063703115) (lf 1080983764853276748) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 7584211051) (lf 127552745177100) (lf 7584211051) (lf 7584211051)) (node (lf 3506497) (lf 8117477217419641045042) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2885902347) (lf 3473791) (lf 2885902347) (lf 2885902347)) (node (lf 91277957943850287122169870) (lf 7822284270745919422504) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510330785941) (lf 945860934504169484) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130775) (lf 936846588423585804) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220755) (lf 954876383787122766) (lf 1220755) (lf 1220755)) (node (lf 135801968418983) (lf 1135002771931103278) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555702301) (lf 909818390569893926) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007735) (lf 8117477200926966628372) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230805) (lf 105558217064464) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100906021021) (lf 954868679756578880) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443580645) (lf 111063962738762) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 1044946175365038118) (lf 3391773) (lf 3391773))) (node (node (lf 1368103) (lf 7084387479601361141788) (lf 1368103) (lf 1368103)) (node (lf 51132458688525) (lf 8855401042256591503444) (lf 51132458688525) (lf 51132458688525)) (node (lf 1974385) (lf 828753600028540966) (lf 1974385) (lf 1974385)) (node (lf 3490127) (lf 945870283305795640) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9887797105876965343236) (lf 927848736091652124) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737416572945) (lf 9150512894450206359592) (lf 35737416572945) (lf 35737416572945)) (node (lf 1108007568553951430) (lf 81370236190740) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956283625) (lf 8117477196528920117260) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1237139) (lf 783712100156669968) (lf 1237139) (lf 1237139)) (node (lf 16711622839) (lf 9150593962542034059310) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218653) (lf 127556168007722) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958111) (lf 108862791532580) (lf 1958111) (lf 1958111))) (node (node (lf 8117414157133615939732) (lf 138546787221520) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564859) (lf 8265105220901695832128) (lf 1564859) (lf 1564859)) (node (lf 132506789404841) (lf 990902975072010314) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211559) (lf 127555697311792) (lf 3211559) (lf 3211559))) (node (node (lf 8486322024707362447522) (lf 981870486714155036) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092566125297862) (lf 9298276029010826690656) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852679251) (lf 1098976174741028914) (lf 7852679251) (lf 7852679251)) (node (lf 3277149) (lf 1099005865044639804) (lf 3277149) (lf 3277149)))))))
set_option maxRecDepth 524288 in
private def p33411 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1012171c38105c50b9e1c082e688630e8c218433d86fe0cf219dc37f0675080e0e8820283ff07440ff420583a2081221cc3a3087110ce1d1843283fb07440fe43b7873e0eda243c51b090d121628d84848907146c24142e187020b82172c38105c9412604a9048854b0754152424183a609021dcc39f07710ed61cf83b487630e7c1d843b3873e0eca1e9c3a107a50f561d083d4886f0e8c21b447f8a3611fa240c51b09010e5e1be8396872b0df41ca45298a2e14a2261c519098512fe28c84be897b146425e44c18a32130244dc3a11135149e28b85268a57145c2955081860e45821b4c1bf06d141c628d907090870e0484042db83a20b6a136c1fd040615cc13647698ed2064a3c1c8430f05451e082914702411e7e421879ea2df011c0d6516da2ce189a8b5c5d10be145a609b817aa2cf1f2c41a51658eae20d28b1c099012a00928b0c3810cc2040c172515f89f614a221ac3a3086945760d9834522b704b40a95159836a203c0a987658f861d9220bc1310d32105c25151578d420cf28aac56f0b21454e2e685cb0a9d45461c0810305c1210642188409d0b0f6c1f38e84a29f1bbc37a86cc886b186421a514d874611a28a5c135010605ea8a4c71d0d9d451e28d873b2262199c24251459d7a11147d35143838a048a21ac0cb086945061d085a70a9d44fe28b81c50e3e14a219fc37f067d44f60ca819f023d44ee0e28528a27344ac89bc1bd033e05fa89ac0c1086d44ce89791318086080a897c5770ae61c0a896c23506790a4e0e78292a25706f408f512984fa2b32893ca17169e0d145bd51258746030421a51238d420cfa890cb69140a0d145a350a18e3a428288fc3a3086941760e8856f03fd0e661be81c306ca0e623c5d05d0f154476047826086830dfc1a0511b86fe1a841a0426f870609ba88cc37d037e0e5288bc26b222b17642ea854e9d27073402d8232873b1cb41ce4e839d0644541ed8e92a22b0f64741ce8307c639fa889c6f50dda1a3a888c7090d79443e0828482a21b00b4883510b832a067c0905109839a018411951078aaa0ea23e5c8010f9544160ca819f024d440e059802f088e440683990ffa0da035a3abc8010ead43f63e687598f6a1d6287dc5430a8a1ab239dc5790e7543e61be872d038e0e6287bc7210da543d60dc808f0e972024414874b015143ce39681c7073543c62e2837b04fa023c12f50ef909a213c412436986d243b6390839aa1d71c341c750e98a1e1c5429046d781061b5c0238024a1cf154c35a85b8a1cb1e143b850e38f261d42296c72d0a591a1633e86850e0543860308230a1bf08dc11c83d48f27211c3c950dd84ee0a04496452d8a2e071c29641298aaa15648184125824a065c09450db81de11aa86cc0cb08710b461bc82d0a1af0b5c39d50d580d20f42869c51b20a6009409981aca1a31edc867c85b0f154336287852102a2432e402875f909e1d7a864c105024d431e38a850f0b860fc4862c5e920ba1f62861c69d0d36153a100c1d10401430603483d28e77074439d50bf9f420f6c7c950bda17a0f741ed8e8aa17b404c1f38e7a9c3738941ed8e1aa1770df41ce50b9831a029a85bc69f09f21b4a85ac12f0949100e28e809d080542ce03483d4a1630dc436a50af9c4a0f9c6de50ad87c60f9474550ab9d0e0f9c81450a78a1e06ec853852121531efc405c80d1015429e0dd8392a14b1a640988328a1470dfc35490a18b961c0a84fc51709fa14a284ec51906fe1aac38141838c761b420c0c181032a060a84ac539212a16e2348c5d10be91a3634886ef0d19426e298909990321dd284bc5410a760ed284ac817108e204222cc6b308b218a2849c1c900560772848c5990b69423e0a380d8a11b07240ee508b8b3616d2844c1c30245421e0de8122a10b1f1c40cc8391031420e35a86288e671ccc4198628a10319ac08782e48f9f1f3c42387c4a0ff177c206507d8f9e211c3b8507b80c641e608b8111035941de2ac803108b60ea283ac44701660362839c55b03b941c6335810f090541be06c906d8eee1d564108754a0d719e433f8702a0d3173c2fa50678332065c13786fb05cd17e62e8826e833b06740cb84830e06109c2d2854e8b77145c29645b78742419a16dc56f042e0b6c02582028a6316ec29885b68be717cc37885f8a0cf169c03983d2817702f405d81ac8807176c2015065870609b2820c51d0bb6101a36bc15b02ce020c0d680bb20811b5636a86ed0dad41060e88087004a056c0b39040a0c7040c17e811ea0c31474201505f8dd617a442c905d90b6208a82dc8470f9d1e1642387848fcb04140d647958e661f923bfc77f10921e5239bc7370f111f563e78847102d09a61c182688e6f1cdc3ea477d908e1df23c3c8390f0d4166055905790124156414874aa0a704240868024a0a3042c0838024a09f040407f802487370df41cd504d8d3e04e425f504b811e09e4054473b809e080a1c8c37507211ce62e287150a22023c0dc85211006202439d87390fde1d2c41384a5014e0f842f350498de61bc411b826c9c430f8c7105047837a040c093489b826a04e41ea487187ba0f9c7ee41db8392076a432c865117e219c13e888e90cb219444d827910e1411613d82851255219613d828510c9410e0239041809606b281fc27b050a24f2777c43d08923bba81ec1bb071d) (ReplayFast.packedGroup 6 0x1be4369522986fe48a292dc037223a009292cc575076d495e3da812f0d2a064c23884a2a4ab1d7c0aa51a183764682929c7f1100949461c8924f82aa49363b187bea1d716bc87551c58e3e4712925c7290b75492638e8690a417483c11a839b032a066490552478dee4752922c0dd02f546a638f91a8a48708d488d52418452481e0969206a47f04cc09a8024a47b041424252078692481a3b3d0550ecd48ee3f887daa47304dc88d52378dde1bd4369523584820932919c71f0d421b4a918c70d068e475a917c6630e0548b61de922b8b920fba914c6a5067e184e3098702837f06fc913c72b0735489644d8406a41b04dc90652238b4a0902910c6a90681487e0de8126a43b109425f86f50905486e34f84f10da543ae04785c521d54866096834502a9485e1a5870d072148560d892110b8f0d242e35213811e09e4053521189c21c2c290520f846a1bb437883410342475287ac27d21e9483611a920ba3aa1bdc1a05209825a481e34b832a8fcb146c3f252058e1a480e1c892018d7e47fe41987b8a3fb039406e8024a3f71f7c40851f98e5a478a8fbc425221d47d60c691d6a3e71dec3e651f1a19e1d128f7c1a7023d47b62788528a3d71a641de84a4a3d3414417351e781260fc28f2c6ab0985478e0e183152175195626184c1084a14322e3c697025a0ddc270870b036a143c40188050f4a1d7c419832b0652054c0aa86bf0d7a42b402d859b0c0202c403e85b5102e1e143c9853904620a4c32a85c70edd478614291a0a3bf040c17251dd84f2023c8eb51db8492476601c8086a3af0e448d580a6a3ab08d483251d38d7e215e3b28856a3a304c425251cf848209228e6c199034e04828e5c10305cd47260218200a28f451c29050b9a17205528e3c56f040147160e084ff0a55470e09c84c0a383170c1f751bf8af20eda8dec12f09aa46ee34a84a4a373155c84991b7a13216e28d1c1b5234546d60a186ab098146ce37d84848bd70cac11490648bcb17ac36d85e4a36306d429051af836646b638b8390a3571d343df51a989fe46528d3c719072146960a68eb8a34745848658154a3431c641c890a9a15214828cfc1030245467641385e8a33705548658520a3331a7c26051978f8220b28cac1c10a51464e88e8056a323170c2f4518f8a424636405882aa317438405451898fb21d128c3c5d120c946162ed9064a30715bc8985181845245fe03b8248a28b113c8a2517d815245ee87085e8a2f305540559177a0aa1d828bac7950f9145ce34a84a2a2bf069c09351478d7e20cc402474b8e9645821cec37d073944ce0708122a25b06fc85d511d807e01040d65117800e1daa886c1c32175416682c9160a207064c40850eb814e179c870c74f1059437e34a8838a1bb024405450cd812a09a285ac5d104d542b635e85530d7d06760e9819c8daf00e436b4739898e1ce2136c1d104d942ae0e89146a14f0e0c88b50a183a244ca83dc1b5219941ce032907a88b3154c22c50678ab6420a825c375214d40f685690aa90c7145c8af44178a22105a430c3e72219217e34e90a090bb0dec88e485b870644b242cc28321b9213e1ba90ea909b072488148498b3a4382423c72b0be920ee1d090de9073144485a48298336419a406c02f20e520062ad908c851f00d402b41838e36060a0e7c1cf051d075e0e481d687270dd41c9425f86f6097a117c1cd045d08ce0e682328463073411847f7836e412a290c50f0a410b4e1bc82d283cf072c0f341e9839607a20f2c1cb03c909861bd826084bb0dec12e42d586f20b52167c379059d0c9e1bb832684c70dec13141d983920762116c1cd04590a560e782948523073c14847c386ea40f21c7c375071d0e361ba838c87170dd41c544a58a2212921f7c51507dd128628884a08eb71f0c3ad47c18f861f023d7c7c30f5d1d3e3e1874e832720340c94763901a1d8a3efc80d0fbd1ed640687f68e9b20343a6477b8f6a1dea3a1c7b50e851e6e3da879a81fb200407e40079002001a3f6c8010fd91d0640087408fcf20043f348279052209a3eec8290fb91e3e414878e9067213c42647f1909e1fc23d3c84f0f4d1dbe42d876e8e6b216c39a47ef90b61fba3ecc85b0fb11e9642d87a48f3b216c3ce4821904220ca3ffc8210ffd1ece41087b28f4720843d147fd90721ff23e8c8390fa11ec641c87b08f2320e43c8473d90721cf23d0c8490f4114e642385388fc7211c3f146eb90be1baa40ac8630dd5204e42e86ea90232184375476f90b21baa32cc83b0cb114e640885388edb205429c476b902614e20c9c76d03251d9e3b581928eb71dbc0c947358ece064a07ec75b01f9001e39a80068e631cc400341dd8392154c0ee432d86ee0cb2192c37706490ca61bb832886570ddc19544a38a22128a23ac51308e90fb628a83ec87e314541f84eef88a23bba8abc37f22ad0e760e3839ca277145c89d513183a244c2887c51b221d45060e99140a2470dfc8915135874644d28b8c30b0731435e2bc90d6a2c306e487451098b3a442286ac3a121a9436630c90d8a1670e8485950938aae424a84fc1c1213d425e0229096a14b0ddc85250c1874243022fcc3830bf1413627c904c84d70e0c1354271870609c2203c51d080d12ee28c84ba87af0e841eb43d187420f421e7c3a1079d100628e840087ff14741ff44058a3a)) (q (ReplayFast.packedGroup 6 0x5d46adc069010d337633a8d088f231ae41c1837d070e094c0778ac2850f00cc35c8db119ba356c682820b03b61dd43c8858b0bbe348c1c38253050d4d161bf8383263d4cfe66882b1268600cc15682a9265a152c2fd86b90df2068c99f820b03b61de43e583a90c4e356c9a284bf1b5242cc1ec8d88a68b05d4077837f0de61bf41be868b224d4d0e227843d1b3d4cfe154932d0bf60a2466e933f0c4d4d0635c81df04394cfe1548cd1051233742218d46a67b42642da4c45988a4c5462c533b84fa16d2999c60d223d349e05980d699bb35441588d268d731ae49998cdca673152c120533781660dfc1c08cd1054a183c6cf5335816202cc6558cd119794cce1c0838320ba085c10c93318352066c093532f9b6611546d24cdd99ba1ae2996c37f07024cae05f82a4a6530a1413e8ac2964f0bac593532788a231ca992c60d0182118488f53238482091a990d315048d4c7e0338240a63b05e41234cdd99ba35aa98dc05b00fd4c661ed9090a62f150c102531586fe0e0c989c5a700e60902988c75701b14c3e2ce83c2a61b0a1413e8abea617257c497827b12f54be62a183d2a0ff02c406b473982621a6439c4ced8ab6076a674c5150126064a673c3eb20fd338615282be99bb0e041c18cd98af2013c1024cd58026021a669c0330aba32961d487cd18ef1dec84646b98d723382609d24d02a51ae666c86b9008a304a35cccd318ee1ae4652844f19da0adc15c92f919a93296673856d076a0fcc66e8ca50066157484687790f960ea41ed8ce8a61301743bc874101014c1e1f985b6a60b129c8595301808a0eda669c45119a6329401790ff26014c0e3ab80d6a6033294017855d21194bfe87f908c99c706a40cd811e8d73329435c855719d11ae667184510d714bf6306864c99c7329435c802f211a1de43ab80d719a702cc0588ce319a2334a978c02f01ad33461bf8381199f032c30c82a498831d740ab46b9994a31dc35c82b919da156c15992f1188200e41b58ce9199e021c03483db19b9333e6528cd519a2083c0ec87751032333c1c1837d0b6a2afc13e895ea5e331dc35c8ce9194a0ae467682b319aa424c3bb87a319a2083c33a82f699cb19d43134ccf8b364bc466746b99826046c35c4cd7903216ca35cccd1194a33a42ab8cd7182600dc1bf838319aa083c0ec87751032093c123806725e209042d38cdd07b616e435c8ce502ea021a97dc30f04394be666b838719a14bd617692f4a5ef459406b52f581ae459431352f380b60202978c37f0706165c2cc824100e63372749c59b1d254bbe18f82948e7b1cf43ba52ed805e4bae06b906d03b54ba637986fd0d1d4b9e2b683b6a5cb1bcc37e868aa5c74234970c62710421dda96fc60d22694b7618992db81de048a96cc38107064b5e02181fca50b1714942524b8812492a96ac3770d2e1dba969c717036e0a148eb52d1a3e6076a967c1d303a209aa964c72b23c5185e39185890be1184e30b8612a58f1a5c35f5269804a458c93441d7805e075a39cc27d0e712cd603e81b102a9229e832826f047207bc2a74853838a041429486ef090921462e2827d0bd1178630e92c913be190c59d92c7166e18dc325894f09f62cf42778b350d2a2cbc26288a71152178459c915310a620e442887f490a71ca41dd83bd166210242dd819920c121463ee885116620ef404883ec90a31ca445488a722a610242fa45e189f62cf42778b350d2a1c1c59784c5114e22a42d786bb10a2215442988410f6a209c41c83bb077a2cc42f086e50b8a2abc20185250bca19dc14182e9230a293c11b9132a457024c91552cd820a0482965c6ef0df617c2964c4fd166e4b1e321849916750e560e18394a58b050c35584bea5871c6c31d868aa5831c9434552bf89fa1c948ca52bda3560e4a95dc12d06531a5c19452b98e16132429052b7898e0ef480752b58e4a10342dd52b38cae03ec16952af862e4aba958c4e102a9474e27491d2a55f1c9c85d51d38692474a956d051004a0a6417252aba0a612123b0c8270ec14aa629e858aa54f117426152a59fde19d481d52a3821e121a950ce8307ba0f9c80e529f819203140d6520994ae2a8c90489bea53b137426f84c7143d4a6e2128468a53329e4528920913694a5e26e84df09ae286294ac13706ae05ea949c37f026e06b2939c5db013a101291cc0fb24e547463d387b886bf0d7c91c51a78376469a875c69923a116560d8870900fa43aa2c9c5930a76165285cc1b10e9a1d8c85c529180fa06c4908928fa0ae029a921c137248520ee2ed9185013a09bc41d81ed03de0edc203528d813207d413740e181c203b401247678ece029a945c425090549de2ed9276a5131cb429452878d2a1afa942c27d0bcd4a0e9358152a5034a0451084e9178d4a0627084dd140949fe3ee8808a4fb043c24251478e16451a93dd16304dd49e61d183a1097949de04e826ea4eb04dc0bf52738cae0b42899d133024e0494076904ea267014c02a904f22660092938c13d035949be054917702a5498e37786f124c549b642b8154a4d71d8c3d6478d8f4e1e328e9c12d0d2e474c0aa5269846e4192932c32b24ca1292933c3770f4a1cd419480f705120b92932c7b50f5949860f5826b04d21bec930526383d609bc930c1a705cd482e1a9920aa4bf08d48c2c09d23091d0e3a187cca4bb) (ReplayFast.packedGroup 6 0xdfc1c1837d156a2ccc4f1825304b206cc18987908ea30dfc1be86b7197e05d422f89e306962cca2f0c31f0c020a543c9882f0c521ad466341e3995e32b4655819b0346033c05880310582078c0a3817f0626034c3a887530f261e643cb843b08ba178465e8ca70c0e4bba3ccc8190f621abc6638ce5194e0c7c1a747979a7a0c7c3cb864d0abe330a3cbc031016217ec3068295197a1e64222931083c711440f147918d720dcc16581e103261efc187837f06fa293c52c87878e260e4a0f1c0b1195e1ae41bf83830bc2329c18f81e30c0e32f46548253156a271422e814f197d078e65780b10bc2329c18f80310d72072c1bf838107060a543cc87970f361d5c3c3879101b2442465e814f196a32fc253845d21662c3455a8cc70b2e078c2aa876c8bc34c549a28cb5198e165c1ed85550bc11e463e687e908421274663910707b632e465a90d507e632c222cc287016a32b461e8cab0d72072c3c88459197a181c05c82b3056a31cc66580310ab2090c6638ca70b3635ec3e687e90eda441c20f856307b611b46588cb9196a36661f983b09a8f0f8c88344598f220acc15a8c73199618042ac8031187a331c6a38459197e35ec3e683a907b632c465c8cb507e601a425383d09af702c44184d47806202c497b479185660ad43c4cc7308b6332a05acc3d016a4c9c65586b9058e1e443c4843d197934f665393450a7a152c3264ce58aaa4c549a28cb50b2e0f6c2dc478988761e2430680c1086e331c0ba84a7196a0ae41ed8caf19bb0dfc1c0837d19a32764587834516151e462278cca8f13112465f40b58f2202d23acc0b10062035c8718292816b32ac3ac8c730d720b1c6028789016e02d4077837307020e0c1be8aa91622251c0478279036e1d9a3c4cc730d720b1c1bf838107060df46688cbd0c0e0a4c3c9882f01de2aa44a38b11161a1e240478279036e332c91886288f130dfc1c0837d0f11334635c82c719a2332c30082930f2620bc6724cd186fe0e041be84610f132c4458682b901ce32bc1a289da8eb3033c9a1462383ce14d41494287850e188c66582b105564cfa2f0c03106fe0df41d487cd0f8e1d6440c80d90b72053c1a58349197e17845994623850e34f461e8cd1197a188c9968c730f12329c98a8243196a32bc6638cdd07b620d43e590768f130a1c3c48cc69a871fa4418c75901ad1e261438cd1197a17fc69e8c3d0c464cb4639837f07020a9400680ad003600543c48cdd08b232bc65f881d82f2021a3c4c4430bfe1ae40e5882f0f0a1f8c20f842108da12743c490b3196a350c42447898a860edc6584623998e152c9a28ca719a232f422185ff0d72166c3118005266a31cc1568caf0d6a18a441787851a8608c2311c54b268a329c2cd853f0a8a334465e84430bfe1e2463982ad195e1ad4314862310621f9c40c84211a8e439a3c4c54b19a232f422185ff103a20d43c48628903b17fc6bd4789819e152c9a28ca719a232f435c81a903361ad43598caf197e0a9c0bc8ca904a61e240438035023d1e269a28ca70b3617fc02c82311af61e22311c81d106a16cc31185df0cde162c6614d7b888a1f9c3e5842120ee351e24e83db216632d26a1c253195107a63be81e89a7b0a1c3c8c555198d0a1e2ae8286887f10fc06b428799a21ae414380330f22317c61c80b3088a34f463782ab266e313a69ec2870f2230e46688c5f0066350c35c8c29841231223c8ccd10d724d1c3c88d9b185234f41048d1c9a7b00cc6a14c2999a2366c22280b300661ae46d882ab266e352a3c8c6b9185219bc69e8d4704121e441558d229a8f11448414d3d806633441bf838108b634f40ed87790eee1d5c41086270bf60a94056908f1aa934f601986b90396082469e880c99f700cc3c881da985300cc66886b9185210ec222845708b6367c6cc855f0c1e0aac3268d470d5e1b2c10581db1b3a1dd440c8d7b0b72165c2cd934519f535ee6ce83db264235ea614c03318521e44975861d03b61de43e5907726924d2e1b582c2a693334435c81df06fe0e046aa82a50a8a14fc2c8821d006a021c034884d1af60f6c6ce52eb8f22420e019908325d53556006801b010d1e463c886b89a2b0ea484285b4985300cc614908325fd30a60198cd106fe0e0468a85fb0bfe0a9400680ad002a30a410392ea9853015c6144d158066334435c9349054e3554104884d1a2935561bf837d03b6350c3bc87771aaa1d5c41080db0c520d241a58a4ea69300cc668820703b6350c3bb88211b3a419c1538d54a68f00cc668837f0702326c649934319060aac65184430bfe4d1c152800d002a0a9c6429349040e076c3bb882120ce327a9a4c1a90336015c090534799a2324c9a18c830556328c22186b907060df42a5934518f64d1c2348c7d0412094c5198ac3126616241428aeca68f14fc2a28c830b22086c605534385d24cfe0d4819b0245079600181e4a66f082c9755083815a4cda6a1ccf303b534f668a8cf3888e02cc87f4cdd888e17fc8414801855e091a143c2a90d7200cc14388370ef6076c3c8c20904163422143c2a9265a17ec1588cd1050e317c6378c4f08863392143c2ad05524cb429f854b0a8a0ac4668828926864cfc3379345050e1e4433a8cf28f231e4433a8d3c8f2317ec314803900661ae40e588010d6e1dc43c28cdd04a61e444248d491a86))) (q (q (ReplayFast.packedGroup 6 0x320e0d8926e8fa317fc64190748e631cc43e88538992f146c28e8c388e671ccc3e44c33986635ba649c3dd0751323e1878122906320c43e64c338a3614741d980451865321e1b786ce98f70a1463d4c8580664b441d44c83a2ca18a2640c0f302fd314e629852098f71c5c2e181b718bf31141c94c53a31a17a2627c717071931168ce87bc988347fc35e4c3d8746436261cc045076530a6274807d03621c241a5828523ea494260dc6ab02860d02605c70d0d2a480a602c5991807155468a4c0183860c6485d4b5783a2087a4f4c04f237d27961ac9122906b1c8c347482f86060b9a40dc1c922011ece2c785910b9e1a123d8c56f0ac51e662b683b48e7f1d5439f47978d3e12ea3c8c49f17511dfe0a5906f21191df62d383d48edb0dc412747518b320f8429c8ce70b691ac6124824f06aa0902311c05d07c201fa281c50302721432302c5030a1a178609c84c28a7301742cc85388b6716641e1456385ae080a29cc3e1078514be082848086e71bd4377834f8c8e1b3a190c66b25450a5600983d284b708ec09f833a83cf02e414a81e7211908ae10481da8397129c89a40d9858e313a003c0b5050e001c21d80330aba072c160822b189a30e462980b1211a1dc43bc87750f261d5c40c80d9029e096c631829508ba181c62f422b8066157484687790eae08ac15d83211936302c643821b064701141474321887641fa115c55d006610ec0d486fd06fa3204694908d0ef21ddc3ab87cb0f660ea4321864904560c840a78349068a34cc5cc845d090612445c24321990210ec06d422b9a52320421d837f0de6066c0d1822b01b20d3c0598d3108ba05fc699852909ba2792115c43b029e34cc22e8d271a610796090821b0245072e00380b5050e072c15f855d006608ac12183211902079463d432180660c8c3bc87570ee21e14190824319e210ec35c8d391a0e166c1298231000a035a191c55d19f50c860588033064108ae21d86b9189a30e462780b1266d072e05a800708760a1c0e58c4d045630e20e5c0b5000e0a1c121855d006610ec35c81cb03521bf415a8323190231ec64f8ca30b36180484687710ef214e43e585630752321c1ed8c8f191601a41f983d125160ec2191c2b50aba00cc21d87910aba00cc21d86b9039634e469d880d19e61de469887cb07520f8c1ed8d331a5e34b425390d507e634aa190c43b21fd0a462ad860103b6096614981e78f261dc20f1c1e30ee2076c299852f05261dfc0f341e38efa1e4c311405f856a048a003c05f016a0a1c0f18c3908a20a1c6268007188a157401986b904b230a40ed42598ef21f2c1d4822d87b631aa003c0b1180215740198451000e313c115c2b5064631ba003c6b903960dfc1b9838107060df4163820b161a2aa458881db0642094c12c822b06d60db43bc800713b62ca401e81b3242e1cd43db41e3845a078c116829108a207942278ca283cb157401986b9056a42346418c9f18fa1dc4163820b0b36094c3c2877d03ca08c22b2c1b324a10a46121845118f508b6121822d18f6090c3a88cf0845b0a441168d371836341c35c83830412094c519821b057d0a46116875105210c8e01986b903961d4c40642918aba00cc1a186b903960dfc1b983831806328c300908d193e31f43bc87770ef6166c12987cb10421db455a836b075218a42b3856506420c8c4e583e30d621dbc620422d845a16cc2ae8033052108b6116855d006634b43c88c8a845b08b42d9cd390d720e041c18d1f04a62aa415a831f858e3532116c55d00660c7c64084590ee21de43f187cb07520f8c64b81790d96142c24e84a7192602e411644598aba0d36019908c863f157401981a90de6066c37e82b5211a1de43ab87cb07520f8c18f81790d96142c28684a70b76120c83f8d371a5615b46cc431f8d720e041c18d331a920b1c55482531a3108b6303842080bf02d4143805f190a00cc2ae8d2901620c7c1168778863f1ae40ed82091a1508b6228930280bf02d4143822d189a30e4019855d211a1dc43bc87770eea1d5c3e58819057631ac3c987851802017c62283db08a20ea212dc31f188a0d24635822f87b616642dc422d816a0a1c1164149858e0bd202fc7b301621ae418f859b00be073c11781e10f2d017e05886b906e60c7c2cd822f04660a541a6834f039e16cc12d825900be180c302871702920b2c881422d85760b041168c8108b208a412344598066157484687790f9633c42289315075234b41ed8d38845b00cc2ae908d0eea20643b887930f0a1164228822d18f64c549a28c8b193e165c29e854b07b616e43578c9b0d061932116c31f0bc208bc1168537000a0a522f0c5e10d711e5e1bf837d01a60d2c1878a4e88b3157401984590f2342343a9c0b121fd1d46058855d00664bfa22cc6b906fe0e0c22c8c7b063e2ad42f0c25318f911662ae8033262a322c64f8291a11a0f6c3bc87cb0751078e2288c80816f1f0442240b5850e30f405a8459195e32b465581e318e60adc66585590c02113c05b8ca7262a4d1465a8cc70b2e0f6c35a90e70c52208440d40b7995a0adc665844f0c02156465786f906fe1bcc18f85e1000202dc05c8cbd0ea218a441788350f261f2c14883a90ea605d407986d116a11d4e657831f195a0adc60286f906fe1bcc0cd875308be32fc368852913d2137c5ab47538d72) (ReplayFast.packedGroup 6 0x39aaa0bc717071d50560379400a8271c4c1c75411868e2782a05d40b0985451e2d79146a81f1c443898b8ea81b132c5c5540b898210ac28654098dee090c19f9400a80f012c9ef54058b5e2da2a01d04b255950062d08240a7ff157c9d253fd8ae20ec29fdcedd07b63baa9fcc36d0c6a4522955d38925554f4630793d0a7ef074c12453f5a7e64fd447b53f389324fca9f0c30f044d2dd65ba849127c14fd624688f2a7e712444775335836a4cd22eec7010dee1bfc37890e5274a14f42ee53f189d213545de53ed8e021bdc37f86f127d94f7e38086f70dfe1bc49ef53ef8b3e0f4a9f6c22704420c0c9ef53eb8e021bfc9f4c06500c606b29f3c04907694f9626f8a6ca7c72a742468a8ea7c3122c5bd4b759706125c5ba53dfa25e08129e1d04f278600929eec49115894f6e2e685cf0df60c3c9cc4af795ee4f1c57753d9837a039c187913902fe01540298133026a00940ea82baa7af0a5c4f293d5833e0b929e9c59f21814f469c38468a79f0d44879478d83be0a24131878d06494f3626a8b62a4df0d5c14f926ea7970c341ce53c98ad2163a9e3c5cd0b9e1bec9be8105271212148a9801707694f16185839ca787037c08f53c185fa4dfa9dfc2e505c6042c1004427884e120a958c4e725614ef61878124a7770c3c9c753b981ce04929dbc3110c864b029dac63d0d1518ce31986cca7670fe424253b189de14a29d7c13706ae4eb614b833ea75707440ea82e2990f1bdc3788c86a7534b5434b834910961af29d3c4e723ea0d240969282a74b15a42c553a38c861a2a6bdc5d71af54e4637886fb27214e8614f833ea73f4e242a74ef1887a3bc29cec3110c624b029cdc357067d4e6691e923110194e5e09b89e4a72b0c3c406539383da01429c8c31b0c5e1a2a9c7c0ef02494e3637886fb062218c4344538b890611fc08683b4a7130e8c1cf847ea70f07541d186190a9d0e661848398a70b0bf48ef538385360b929c0c3130d154dfe14d91dea6fb109c887537b892e2dda9bcc31b10694dde09c817ca6eb188435e5373813e06b29b8c1b512054dbe8f5923ba47648329b6c4c3033e121a9b5c695025e4ac635e885790ae054a6f3c2091bcd3d8679f82091ec1191632292b0a5a30c4496851c389f2470a9b4c40b0be546268c480a2a6cf006c9b2c015013d4d8e14b8842a6c30d8c0df535f89be01f4743535d861644328acd1590a414d6e3888aa0a6b30a5c1605357832a12fa9aac2fb043d4d4e24c8a64a1531c6485487c2a6a313c4260534f80660ea29a6c64b0ac14d2606381ac90e321c473683db1cc94d1e1ed9106a68b050c09d843685cf043c17341e983d21dc29a1c6470ac1335e66b8774a0af415c051533f8abe0b0a99bd01f07ba3a5298dc1b30696213a943c7f10f711cf6015931b0e7a076a83ec12f24da4a1a0c2d07d078905663f791ea82af055c0c28158869f1bdc378834ea66b138442490cb02b14cb622d8cd2a64f0ed404c8268a6430cbc15f531197de2de41768b249e8f0bbc58a4a4994ce0bb45244f03841a3c0a79cc04b0405373e1068dce9c9339241ee8f389e6b3cd479c83d91e8d4c0e0278200a577025495d52b18dee1bc495852ff9dea3bea97bc2af0ac14bbe37886fb0d1d4ace3dd879f25654bae0e285baa5bf0f6c79352d98cea3d2a968c6f10df619042c38688830f20f4422879d0f820b4c0c3838ea577019c13450cd87ea16dc86652b189f61b32951c5db081d4a3e94f8438a5131bc437d8686a4ff03bc161527d83d620ba79ac3db07c63cd2938c0450f3149be09b833ea4d3099c2ee4e4387ce0f6c7215251a0420f7474b50cd8bba43341e9524387ea4302918c045076933ce0588cf28ac714fc29d82d70ac6005415247d18266033236bc1d10dad111e22387d083cf181c0f3522da59e49a2453d115114d475e0db91d6995f00c4657477f80561dfa602c3db180948660da92b0a3bb06dc8ee50a1a5b242826b7c1b91add485e01581daa42700bc0ed4c93805a324a117c555045d33a61bd8ce8a41b024c916520386b648328f5c13123d547fe0db9212a3c306e48f0504b8216412a417c103105d47d61a492baa37f0d74921519d8366485a424c1b5242120360e290c8839b073442441c9839220323e1c7190f8545c623092dea2cb1c848b8504d8a324132884c091036e213c8d580a2994b157422b8ca499f7111c67d51039c16083c6ed405b80b644062cd8230a1ff129c1ea50e78cd649f2872c5690ad61c0a0a4c20b02910b4632982d0a1c708d460d50d980ce018c83246718ce21af2847c52124fe0fc2841c01b001a05bc043507f827212fa2a0c5470a82162a83ac19f032e05f2837c5710769416602481aca09707c41734ef588aa116c77a4d9f8d72082c6a54c178d72082460b4d9d8122366e3df8d998e9a02a26bdc5d30a9d35be13e808f251e45826a6c7192095071e0e392889a7b183c3264d3180e212bc1ea4ca580663292696c51924e130063938c009a57190c34645eb825606842f54d298626048a693c1b502a534560d9921899f700bc3e84cf38c020a4a678c3010245339e306843899cb072440690e5109132f683692f0997300d4658c067010d10fe059843e995f11146494ca7839a094c424479188820f643c84ca3837241623b2c76510291d0e59c827d155d02061d487430101)) (q (ReplayFast.packedGroup 6 0x16841209415003601ac01e81c5035a040ca03942d043a41e42dd85ed27fe4e9415f853f054900f62ee8249049e0d54a0a931304520d0ca0f830f28361bc48f185bd0df600f416580af08e6177c2e783250e0e159c1bb8697064e27c4a2d8ac916de481c28a87ab0f4e1e3c40982630ca6077c4178aaa864f1c1c37891e30dee143c19388030b8e131427084c9098227ba2e3c1b90a410c9e34b87070b7a1bec3d292d5240e0c9c329828923be275a2b3c7070b9e1bc48f185bd1662277c59b8091036213848474473933650dc3a182cda40e1eb44058848815f1bc48f186f70b7a0dd413c81b7050a1c3416685cf064a02bc4e78ab715c6481c34b85150f4a1e9c3db884b1026504c33986bd098a135457d40af8b7a11cc0db80af09c250c2057c6970a1e1c3405744738b9e06dc2de89c515661384048942e864b2bdc2e39448859b0a1413c899b1132274490a8ab885971bc48f1916f16ae1c4416589f7167a04b40498b6a85971c4413c89d5157a04b407ecadf012706e45b9403d8bba0924114824f06aa0d0ca0f830f28361bc48f185bd2526173c165803d120625a4496896d129e481c270850f0e160dec34b87a50f4e212c3388812807b1774a0d830f283e093c1a18355049208a494985cf05961bc48f185bd007a173c37891e30b7a024c07e82cd28a6241a166c4e109ba241207ec70d01fa241c49c8985240e1eb43d287630fbe212c68a922b258e0f844bc40fd8d2e1c342879427015f14844018805101e4b5441987c10d7a19cc3e140938b7a1bec480895712a624ac42480931006203c86787c104c61f0c0ef82ed105e250201ec70d06ea2bdc4858987127a508c4ad850f284e481c09680930d2e1eb43d587a50f4e1d8c674878f1096204c69380af04c61af42b382cd08e600f42fe80fd0cb10b2e37891e30b7a1bec486916f134e25bc49f898912ba06d4096850f06ea024c16587b70f860bb44a6882f0f1a477a165c5bd0df6433c3d2873504c60c940ef82cb105e2532949c6f123c644a2920c48f132d3a0e74183e52541466e279919496e701f426f919a95cb0ef473d4987930e2b9413c8b72a2df511c4d64b57972609e4580489da62609222e3c84916ae09e444e85c715752d5e46085c7167524a63d2924090eb51644818349129d21be0cb85288c8b50a449445dd8dfe1beca0185cb0b9e21bc04181bd0bba0c0c081904b013e19149498161263e091a2eec86f280617745ab887528592d5ea0185dd10de020c0de942d048e45bc09b940090eb06f4041816122dd21be2ee8b57038a500c43a86f123c621ba5abc5dd27da007c5ab486f90de4dfa44bc4d126dd21be437889704f222eaa0ec7132839516e048808f15c52aae589827915552bde57b89a4a7d700d40434afb89822bea9e6d3cd16d52f9e27484d309ca2f9a322c7010dfe4fac9b9463389f619143199152a8b30d1c1a58900a7db33549f68086a807177437891e310ca21d44cd81c516ad4fb602a93ec96af1bec18793e116ae50b401a810327d6500aa2ad32928aa2de2a2bd43304f22c12a2ac27915d9514e2748978a8a3258c4c7827b1265513e1aa8340a2df0c0c2e785cd0e021bfc8b7822100a604549b9543189ba272243ac49910e94e6e09b939aa81350244b7542d844e087c02193dea85350c41429428a6934d240125421844e087c029820490eb177428f86f123c640fc43a937f8df60c3c9f0821f16ae014c9ef937f284121d6a168874a843173c8a9840b284145be38086ff280e45bc102544d96d2512e13c8adca89327d413c89d2a0af415c2905447960e09e45cc54458dee4fe44a49152a2ef45dc0515443a09e049aa20c27b11fd50fe10c8126a87b032c21b5431a8622c522eec6f123c61772a1dccb1048d21ce06782be8bbb17742f686f125d621ca2eec30f0df617742e9943b105e477c9ea8219263e091c1568124a8770c3c9ff85690b161774a1c853f0e021bfc66a8d55040a087401a8087012e019c032824720f233861aa8ce0a8730dac07382c2a86f27cca1ac27d138d4f5637b86fb06aa0a5c9ea833ea8672e5c13e8ace92930db41a74929928624a44a4543184fa2a9aa17c70b211d43de1b390f6a85b230c13c889ea857004400f80868a570654295542984f22ab2494c27b1251509656d827916cd502649f827b135533961298ce4a78f48f41fc85ba95e72afc2d78ace932f2bcc4cb893493374f1c4cd4af395e609f413c8b80a78f50ac142942895e72b141428af4933750944d1499792ca09ec4cc4873a252161443989970932125c248899b04f22ddc9e38b7e93372bcc9e38aea932f126424b8491131a4f1c4cb4873a25221cc4cd8af795fe09e45c8499b8926123457b827916f64f1c5c148738df621cc4d28875091a454c249899b26fa2642894d03f2252502424c942b971e09e457e5409850a09f424c8ac8a25344a424c89a2a2531264a12503fa81240fc5ca8279160540fe81f9128a81350244d4542984fa2b22a13c1bb26e1509649c827b12d1502681f896c8737091c1cd8067032a502200ec00f003a021a66ac00919a918ce37b86f10c65508e4d289ad09c2242a922c36b24894db637b86fb26d950862c285f2a83f0db4127541d8e0e2e4a12dc355052e096a14dc63505360af29a4c7010dfe030c9a4541b86d6093aa0ccfef07ce) (q (ReplayFast.packedGroup 6 0x53be0e2924a827b04f4012538b862604929c0c71b270110b62168663271553b639185890e0651fca735201a4020e3a926d24d071d53ae38f92eaa9d3069c24353518342130a8f2c14323c914ae38f84f10a564d42a73c6a30d4e153a2cec56b0cc6153a030c5150a2201842ce83c6a93f1c94a4f43c18a2a14441e054e588b6000289ac45f2269072e22f81ca89d7144428784ea8837144428985ff0835538e3bd81c8a9c301a401254df80ce00928bac5110a26110c2ff9175220d13ae35984eaa2eb45d420d54dd80c601a483054db8a2a14442cc83be878301741e054d9829a13b220ec5110a2602cc20e54d78782416c3fd54d581820092a69c65f221d53463908396886712ac21b84330cc648f2115c55d04554786270834b23c1533e392913aa15306ec85454cd8702198438154cb8c9e1bec16994c983be09baa63c27f0e2e522a3bec0730ef9530602794c0a98b071429354c38b0615f42a75043a0860812a60c579076952fe3338484a97b150c29e8590a4d704b4903926b16694b8e2ad92e2a50704b494192069def3bdc1ec8ee2a96f16dca5b83d2a97718543088702a973198c3818615090d52de04a9064a7cf1e642b693e7009e17e2a5ac56f040552ce30586090e0552c610b9154a95f42cc35485a7068152b613f81b7015103c607180f122c552ae3918690a953197432d854ea25b1c5c3fb90e110a10c36393830d22594af60db92bca94f040c0e2866121020c1c09182b125815296335923d26060bf417354a386260c3c2c954a1860e472aa4fc65f0d0d4af695e80a8a93b0c6c10f549b8cc249f2a4cc28512ad17de20485cf0e5217daa4bc3cb080d1b3638d86cca92b05f4a49c077000d524623c804d076d523e32f8484a9171714047917c9473522c51c892304f2299aa28d45528a1434e1cf804500aa434a7a8cf511efd4ff61d893fd291b15d43815471a8e2164aa45d48b050a09ec487548b945a09f448a548993d209bc2ed93fca90f1c94294548581ca03741c19163035a04d48fe5483a59e00948b1804304dd52065348925050a2a827acc209041e3d62a3fc00f002e015a9c9c0532725339e2358ce708cd51f60db8390a8f7039c0c054798c9e20ba6cec1b70e2e36741c8478b8b8a09843c594778e1e17a2a3ac103023d034e83680d2a8e718342185471843a15bc2c5546f8a8a162aa36c48b11d151ae0db80a323560e3aa34c54527cd4c3e9878fad08b63adaa33c60f0549519602b803f008a1012a31c04500ad0f3e2d183cea8c31bdc37685f0a8bf1bb437a8686a8bb18f4a2dc36d0da951660099322a8af1bdc37685f4a8a7160c2be90c2a89b15fc2c290c2a893071406dc7250b7503562ae844501664bb2000c0db00020352629c715036a314a8d2d1a51cb150a61cf9428a88f122c547543d87ba3e5aa0ec64924fd33ee2ad8cfa8b2b09f42ca537d84764df2915c5a12455423e2ae908ea81f1c44a0e44278cc6109a9fcc70f281d4d4634f93508d371a6c9fc43998e420e629c1c6652705218e0e28862a3cf17248f354338aae485a9e0c665278149be352926ea3871a7c8e142e78cd60b9a981c5792605490e2cf9242833b066c0ce52578a22495a3d9c51d0f6533a637b86f10ad233a43674a43948650f4a198b68a87b0bac1788b1ca86f0bac58b543385de2c3a674c64719d13d467a8820b1e2150c61fc906ea85b3e041f38e4ea85315c42a751f3a3e6424aa13cfe307ce399a7d8c6751f61508e22784511d795056108940b8f061eea528ca511369501e5b38b45068a280a528ca51068a296aa01cf611f3d4fb60378335018e05129f1c04520dd4f1e08a81ac9de7113c228843d1de54e960218f32a73f067c25f47fd8ffa1f1a9bfcab515860d144e5537d827e513a9a4c03100663a7a987c45708aa3af296ac36d229129161768a44a543125c2488bde941f125c2488a0ea31b4634596c2eb05e22cb2949c345168515ce2b981fea31f08d4a2745e78e2a463c2f34de79bce37d251fca3f068a26c2934c29722ad2dce5b98a66a45715cc9344a4394ee296c1768a42928325048d6518d97220bbc5894a4794ca291c1768a9c9283465c4a0516f80c24c3a6f3cde71bb53d2e2ac8f4aa16f0b0c16b82c0a11f15547a44f338ae60802714cf4107b63cca6e5ce291b96110c6e64e2988b611147144eb58c0218a23c8ceb11d6e1e4475a4d278bfe18a2674c63d0b213386248849711c1311615b812096e7295c1a289be96b7032c160434f8dee1bc4367834f0c6a454a4f3c34513cd2d5e53289bd068a2952598d3e3092212645454afb8de21bec9da4af783aa4d22571c61928792ace15d86cb057d2aae38b8c45235d279e096856493bf4a7c21949878df615c49c593fc92af1c5c1c949538c7a0b0a4a0c7170bcd240632b879f05a9215e8c685e48dbf465c8d6432b8dbe0caa409c2ad00751eae11a81370f4f0d6c1a047438d2e04b43a1478f846a0d74123478d8d2a04bc26a84a28e87215c35f46ff846a0d54123467386da1bdc37886cf129218d488a4671a516142232cc13d281517f62fe83470696279a2feca27068a2d6a2eecce10585171e0e286f10df64f1a2b3c055044d11cea26897c864f0dc485b4325a6fa4e7a165c4dd0a41098ea2b8285286502be27a86cc807b177438086ff0de20c3c127824906aa) (ReplayFast.packedGroup 6 0x16d440b83c313d21cec08795ef09060674a6091850af2074402280572b56002c01a823925160c942b0845d07aa3a0cadf959c8b6b0f0c4f4873b021e57bc241819d298246142bc950f03a20e0c64b8045073e16d408e91df04724e1c42c849729012166320868c902f0a041418859102e0714249896890b30a0c14083c313d21cec08795ef033a53048c28817090610540e281bd12d2240c4b182352516253c4b3812d21dd205e1e189e90e76043caf78483033a53048c2950f03a20e0c64b8045073e16d60d6806f01560bf409143c3833a49dc2069402833b51fc0ce95952b2d06760ce83c32bba54421e1d303008a015c01a947f033a21642ef8355006a391c7a4908f0492473c1f393130b2e150c7af85b5246201741e1881690b3391c1228f61260e3d7c1ee87b3ab362afc13a895e833b011402b8035033a52f4aed419d90b21ecc2b69301020a57740228057006e00d40068c97073e3c0c2c194d30e4653b4a5d84370246067412447b390b2011402b856d24e200d4005824f04920ccc3d9853d2bc12166a3f804500ae00dc01a802706fa1ae442c820918e611441248cc7262a32d66028cb4a8ff011402b8037006a002c64b947f1e06300451c87232bba093c12483330e06066c0d48d28a8ff51fc51d892504f2565453455f78e564d72af9d4bb086d5756aea8916a8ff5654a3f84992be62482a3fd595147251fc1cf81c50e5257c429d85450ada548aafac729232957ce51b827914c957c69259230abdf15d43359300abdb2d94af5c49916d136b66d683e718cd57a624c8a76abcf0d1c96355e580de092296dc10525b5578e24c8aeaabc30d548e7558d8caa14227acc3e707ba3612781c5750cbe4c02199c5a506660902726cf591e0656321e1d05b07d60f0a723ce4d0412391aaefc4dd09ae2a22aeec5cf27c5576e8e795d986aa093aaebc2a50575575652d8279145d4dce9f49372aba7177cace8285122d57465348a59068e2a92ae7c9ab04fe2e5aaa8c2352aa157361408962ab97268cae4c27f171d571e1b58180ab1f563c4be55c58e361a3aae1c6410ac156de93b93ef2b6d570614095bf84fe25eaacec95f2b3a296aadec90904f22742addc36b058156e61ed8fd6ab6f16dc13555b58472091a084c1092b0118e630684368c5b18b431c854eab670d8412755b181be048aa40d5b1290152160de9485024556c6ad88283050225b2ad8c9a904fe2e52ad7c199024556ae4c795ab150956b693b85b6ab5709fc5bc55a985060a1452f55a7947609f449255a58212120aa9ec451089e3bf2a12d42512f5537e0e98045073e00d4a6f4f67aa7a3a227a4cf4904123d9aad1c4a70a1156561859594ab43568413a827312c55686561827f1265567e28685092b33129c234407f80ba01fa7afcf3704123d7aabcc54b2af1565e42c95992b2d56761418b66ab3709fc139892eab3309d4139896aab2f24ec13f8acaab2b0d841ca55938532210a69ecd3d057556461b19118ab1f25e424a8972a7070e7c0e8857927061ceaac6cf591e3d562e2e8803cab1324541768910ab0f093cac2c067048d4e0e9c1854e8e6f45bc39b81ccab071c9432f868eab03197c2415253825e494aabfc1b509961482abec56f2af543be34c92528bc71aec87785e2aaf7040c79c55798472429aab2c45d2ac955de0d6811d05c955d62d184ad07a955ce1f994c0aae3160ca54556f80da0fdc1e8556d8b6e0922ab5c5450a7e162a1e7c4ad079d55a62d38248aacf080c82e804720c94b8e2ff92e29a870fcc1da44219a861082ab2c60d2ac7129c21b54a18cc25282ab0c4db1a99557e8d580a4aabb0c541ca492989d2556c3ae8929048d46be1a291aeaab704b41a48154a0fb135483e5253836a132c87492530945473e0058035239d5566aac8927050a29aaaacc281050625ba917c4a722e1146e28d922eaaaf151429f8590aaab184c1525553877a1a6409891eb094a1fd40c487dd07dd55461aa8244aa9f11ac87f8468a9ab0d5487140ab806e5352052c0a5031202aaaa6c19f067d552e386812f09aa1592aa4c4c7077a1296290925309494436393831722190c663938318aa8f1cac1cb53a18d4a4e82a68c36729a1215e42b9160a3e30a0c0f0808f0b8a21748f880a8aa8b082c6f555438c7a1a32aa0c6610d1d54fe74683e7206154f61f3902caa7716042c3854eaa731bd419f553787ce3d02a9ac0c1090554ce3be824aaa632e9c2488baea553150c954552f892e2ee2a96d0e726060b9aa95c3830e52174438155298cc20b92a93c29905c1549691f817aaa47454c2f8552187e649c2a8fc349165d3bc62288ef0aa3b0bf48e553818c7a4e02a8dc59b0b7154664fd8bb109c22eaa39fc73f01ad545e28d851d2a11545628b851d0815349e2218c9322ce349a210c5ff08413a6601980311d3107a60f481daaa2712dc2588466a1130c5484455118e5617c2a87d303013a530231fc08f0ecd18be31f862f0a9d54361c185d90e05017e15c805ea1f30c2487c550b855e210aa84c56d0761541e03e8b9e827b050409e54e1806a5382a82c06d07a5540e0de8120a4db49b435e55018432164aa7fc07d0ac953f61b5817e8ea7075c0178752a9f7144c4fe54f982861aac19f431986320e5aa7bc56d260102de05b8676a9eb205c84554f38abe1932a78c60d221d))))) (q (q (q (ReplayFast.packedGroup 6 0x3a0a2f5c72911620e9443188b482b3056400c88bb10ce225445988b10a56007c00883a10d2e57d443c8087036201f42748349238a39fc3ae83bd0f4a17ac93c88b882b3006445d8867116222244628159036221e4924c4fd0f55222645884fb0f570e9445a4159898a2254459809102b221e403e91772389146682a80a282b3131444a88b3012243bc45c83bd23d61fd43ee83ec8033219c45883a1074606e43d584c502b222e48f288a911121464462870b0d2e1484402875f1066006446191c510f213dc45a862107b61aea8e2c07d2ab5006644a851f0a560064008839f238a162420580571c2947162958e7d8e4645aa28cc3a302b222e428c87ab098a219c0dc8895116622c4295809107061c74826869f09ea21e438188b500fa39f4461871120ad39f632f8489116d22260ac88b90f56007c00883a1074622248e2870b1cf94716433889511661eac26280910372222482b4e7d918a413427a8087116a10f473e4889912a22c428f83a100ee22220acc8951162147c1d081591113102c85e415990ce06e428f8895116214ac00f8011010e056420586908f57147c44a88b3081622220acc4c7112a22cc38286ed0a421eac40181591151222643388b1003e00441d092b71172222443c808726bd46fe14b82bca00f08d4122452b917e219c44a88b30b860244458852b117606e438a9007237e231426e942ea37f225445983a3209a46fc45c88a9098e554a803c71510ce06e4458809110f22b9626f807d20ad14ae45888b3117e0e7c206852b118a16bc803452b9162219c00f8011074247142958879010e22e403e8ae4a1df13cc44450bb917623de47b8499118523de24688f7116d4106415874d014933c61a492c6992f01f465148958bb60e7c1d0809d080d06fe44a88a5037d23de32f938891d30e7c1d1852e914b0e8c2498497091623dca6988ee912b06fcafa83a510f9222609c9278837f2204a3d8e490272238c09b88ab034204ac44488e5037e22d4435871903761a6444a88df2a92233244ac39f0742101c2ed85cf112a239c39c88cc837f06fc72481a11112239409c88e3073e0e84452840111be4adc46648a591ce39240d0886b1112239409b88ab0272238c1cf83a1119a103c39c8c969113392403b8137115606840ca839f10d643cc45a904110a6521c47088e901f61c4c4528889068e46a4475488999e247748eb92d3112a09fc47385f903d62222820c12b036e04dc4558377034233c409c88e30a2201dc3b382852bea239a678c39f0742023c0488cf09fdb02748204e49837a039c0bf4d278ab2349a678c8df192f410444a498d8a7615142be9522917b04cc071817e8bcf16bc2f3488b8e7649da423c499124119c699082c28787390c724419d96ee09fc4c6410f8ce2043c97b819d21de1cec45e83c32982222c0228057060200d44238e8307e640f2423c84707e649245b5827f12fd211e2018409108d19c608792f707860674877873b298222f444580450ce255cc2048057006a3a0c180884794f6211c24c897c908f09fcaf5430183861cac18090ba8ce3043c97b819d078643bca87918704721cec45e95dd0ce2530444580450bea418442385f30e5245542af8057006a00dc1ea8c9705fa553c678903d1e7a083c7f6932d1d9133c69408cf1284e137427182f116ed33c63578a7b09b2546264bc1bd26ed29ee4bc827f16c90f5e2738a00821f06741e190ef2a1e1cecaf794c12bba475445e8383008a015c01a824f07ae17d483092490e52043c3f284af19e1043e08781bd0b690f5e0228057006a093ca879187047222f439d810f2bde57748ea94c111160e0c64b840914f645ac38e934d035a55dc08e83d6a69b05942da4a7baaae17bc53d8702a5ef06741e190ef2a1e461c11c873b2bde22f4aee810f23aa53044458383192e011497b85f50e0655cc2048057006a45ac1279557269a3a0c53dc6c514f61ab29a6d5e914e54bde022819d0786577496790ef2a1e22f439d95ef230e015c2bc92f704720c9433894c1269a00dc2f7855f2a9e418297bc19d078622f4394888b239f460c54e84971505460e24c8493150d43be1e1819d24ee49c48b5872926d141be24c849316f53d869bd8b909ebf481c8e8931a94f712a424148bd93d249dc61c488b808a015c01b95dd0706325c39194d32976222c0cc8f4891174b3c1cf85f9230e15e439d8239060e530c42c854e8ce3002ca3143c3833a0f0c938918524ee460c2b693010b260bfc421829929be4d8c114824f2836507c1b094a70ce2222caac88bd122623f41668920917b0a1452789b3059a2992445c88b1246295c54d89bf242a2a8a338d185045219c4ae795cb230a08a445e827f12120b344ac48bd92d622f459c921513e519c614082832ab2253c48182cd12d10f0e0ce8045078649dc8c285790e7655ecaf782fd23be015c01a83d784724e0c97b824e878706741e18c97008a30e41da94c120de15d4338826b0342066404a95950706464c01b8035046a3d242a1810502460ba453d928b07ae5434a0f90fa87af0f5ca0f872f049e017c86d85231ebd29eea408f61092e29ec52f8c7b12353d8624b95aa9ebf42f440b4f49820a34a2678c00d001605940a24817aba629d2338d27720de09ba2dac6710a190f0e1e189e90e76043c02280570b6a00dc0e18cf08b6b) (ReplayFast.packedGroup 6 0x173c2f843ed8e3e218a1d1d58b0be10e861aa829705750e7e141917c86af07ac9aa4159861e50e2011c35724e9007e1a4915a80330d2409680cf02a500464748023111e007c0088023299e2394245801880470064434801110c9007e246801980220e8c43687ab11c100464748023091a004447487e080230e84008801902b1004600f80110a99056647488e30045006647480230916006496983a100ee007c0088087028e05e40b784fd21de489c442887f10d605641de8091036e46241f6401991d2008c1cf85470032150443484fb092223e447d85af201521a6248946c80330e8400f80110032153627e808680330e8400f8011010e23a4011848b0a8e46a4337839f11ce23ac2d7886b00323e422a3c54711d2008c245888f1199151e46d88e90922008e011942b0741008e2a383a102f2008c0ac88c327e9151e1d081791176008e1d08077098a21a401180ef111e13ec277914d09fa23cc47a88ed0c3a220c389812f0d2a06cc1a5926c804733844708869038a145c1d080770a9a008c2a380110626529ca15817902ea058c467800727160aec09182a5034e464c2c492ef23aa5082440c36d0d9d21f6227843d1fd121a69f988f3111e32ba3f5c1bd02f61d6e0cf812288df1c3495e43a18eb60e84237846d0fc34fd4452888f11c91d6e24683a088eb1c5c13d85e880330a1413e801902b2300444f446f8742220446f848b08de13ec466446f8512124426288e309fa13bc43e88db11a2237484088a310d203ec1bc8695025e06c423a88c7112a4b4c44988d70b8a023c384846e88eb06c432b80fb06f21a54097848b0a26024492b875b0e6a1efc42a87eb0fc21d7423a91e707e202e430388930db600641a5931b115622c4856815500524bd2471c48b1199237e46f83e707b639fa46fc39f1ade0f7473c487f91be13f443f4885910a13f447143a191d20e82467d1a911ea233c1d18e4d11e10e861d088e110db0e9446743a1849e23bc44788f327ea23d43838343098a0e841d184fd09de220c46788ed0d2a04bc43681b100fa49b430e867508d20acc43848ef868613141d186cb0a0213ec27a8469110623bc47680cf036a04bc8ac871906ca0562461c3850cde230a670cce111e5238e24588e29c9b16bc7784d6f873e0e84801488f8746190c44748819102093a657c8a511c1321638d86a10d9d23de609947c918b0dd492b87bf2339230e0ac831911e522fe03e8d6e88df14440c9876910221fc423748bba1e60562459c3bd21bd22c60d9812f02a522ae34a870d0d79220645888b3110203bc45548b980564b8a45ac67510e122ae15688e911c20e7c1d083a309223ed478a8fb71cba3eec2ae85ff22da324a440c8b311620d0c8a688b5057e0ba41b5836d06aa0d8444088eb115605640d9884f116f47448fa48b5a29a22c41b682a70a9a008c1d083a3116a0e7c1d183210206238409181c5091a239245ac2a523ca0d5c28548b385720abc459839f07423ed478a8ebf1cba3a642ae8caf21fa10fa459c39f07463eda458c3a3087a114445882b9055e3b02458c44f087a0e8c77982ad1f8d06960d28702915315740ec48a18f9e14e2447c0ef08d122260e683db0f0a53d243cc5130a22108a0abc157036245da433c55d190921961d187ab81de119a3b3c727072d0b8e14b82e305c21bd4aa647398dea1bb434544ff8e364ed224fc3612a8d0d7e37a86ce837f39347a841598f56231447b88bb02b2007c00891a9010d056643387ab118a0d7c45d8159223213fc44441598f5623141af88bb02b222e400c81bf10ca0e841d187391ca2127c72a473986be22ec39c8019037e219472b47398f5623140ac88b90a2200640df8865117e223c433808f06f6131427f84fb10f222d40d8812f014e1d9c3a28747200e433c3f7875f116e43c40aa841701f608a41a188a924d222821afc1bf117e219c00c888f223213146b788670f5623141d1835f11724134444435f90ce22cc24e8019111e06fc45f8867098a458440190cf21e208a428f87ab118a22c4282873906be22a2459c7ab118a1404444c8b100fa21e20dfd0bb037e1eac44488c4837f44643d588c510ce007c008808706e206fc45a8501110f192436a41bf8f5623141b88147110e10ec0df4887910e230c3d588c509fe125445d48878f56231400c888f0746517431e8175190e185c4438275228911be23784a28f5742ec3d58879116613f493c88b49de3039c77848b391621eac43c95f5117e16bc88c80770f5621e487788b909a2006444783a1203a0ef445992d3117e219c432870920824a12803c0f7200d1eae3d588bb036a1c2c45884e9028e1abc00f801107420e8c43380871d061484284880523ca1d7c8e288a88f5722c495b88bf25a622cc4588147003e00441d08867010e01f47418e7f077a22e427787aaa5a70e7c1d085cf08120ffa95bc019111e16544335279874a22c20acc4f102b144661d08e8311610d8e1b1830b22310066aca8018a49301dcaad5007873e0e8c24045eb87b6403a295c6ed097505661d083a30f2d006600c85d10a55006644a88b310ce0e841d188b102b222a48f288b9077a006473f807d10f20d6c80340198a56006445d85eb1162007c0089249010d39fe1cf83a11ce517ae4588e7f003e0044afa808682b3006445d852b02b217ac4624e7f8742)) (q (ReplayFast.packedGroup 6 0x549e2e2827d28ed217617581e110b947be0cc91eeaa4b0e0408181acaa471c8c2c4916aa87f0c6c39281c50cc2040ca50943f0d1d545e06f80eb1b3954562ce92aaa6a30f243539351080d543e17e921eaa1b00749f48039209a021aa85c4ef25161bbc29451ed8e3e47b2622cc45024d53d623b84a909564dd6381851d28613d1e2739374949329241788f46a9db0714a73c10502454d3e2ae934ea9c3367413854cd8096011c0d654c788ba51ca21ad15105ce10d2a61c06f035952ee188868ca97302442e1839ea8df0c6c092505984ce5002305c64d20b2182430585ed0bde1c0a82cd46f0c99147628e9058a2db14748b651638a3a458a9c9c51d272547a628e91e8a6e714749b954b38a3a57ca008c51d002152b628e9554a9531474a8649df8a3a277aa4cc51d29714fa628e93e8a92b1474a5d548d8a3a52ca9fec51d27f9410e28e9042a32714748c954858a3a533283cc51d20f1439628e90e48c271474309529f8a3a4a7a80ec51d203948a628e9228a23b147488e485f8a3a217a897c51d225d428628e90a08daf147436b46858a3a1a12835c51d20d5428e28e90a2a0e7147483940bb8a3a02ea381c51d0e0506b628e81aca907440c6fa53758e0e4dd2a3fc12d0d2e49b2926c1b3068a49348ae53f7837a41d4091529d84e609d44b2528f8a3a52ec9474d63a1be1a2a619c51d20b20ed2611d29d27ed14766198c230a3a49c4a8a8d62a8f7010c10c91c6a8db0bc45bf5453869642a284cd099212151362a2853f0b1d2f862468be0984730cca8b8c228f63010c10bc2170f6151162b7858e9d6b156c75a54438c021cca418d077006220c2593c2f1164d50be2488bdca85729e42648a70a807004c02b53f7a7ea281c26489fea7eb132c2708bc2a7e71bec30b451786fe145c38f86a122c54f6626e8d4ca7a302442e4827904bd4f1e38e85f4a7871bec37885d70ba64ed69bd868a9b3f367c66153ad856a542a9ced04122b54e4e037811d278d4e26077938aa7071374854537b8c8218c42a753778e3a429c2fa536b84f209fc51b535f812e026c07047338ab211541f186b30e66441a9aac5892a854d3626e91a0a50b1c242d79284a643197c34552f78372029a91fc4d5247d47160d884e9238922fe26f88bea5eb1094240523ba47622ca979c1a303365252971cf91024141660269058a3631c548d852d380fa42e295bc1430d560d549d652ad82861aac9628435067d1c8626e90e886cb1c8432483650da14a1e1ea85a30da549ee0de913d02f549e633084fea4eb026c012519f85fa467a934c36d110d496e0de80e70241495e1769412a4a30d6411e83730a9d23be27b88eea48b02140418f50a2474d14891523f825e45cc943931a894b04bc0da84a48e9706e43a5522d8a9215bc2b680510049489e2c1889f2266051290dc69f0d9d47f622f9124a3d3153c42f858aa3a313bc29481972515179e26e85e6a317462ca3b518986e206028b6c56f03a2157c33f906b296616942a751638ae25232008c011290918b6008862c931b00444c6515b802249ea339c0110ce545660089570a2af0044abc40ab802202aa8a9c0112a7518be008862ea29b0044a7051338022539a2cec0110b3944c60089522827b004409e51198022549288ac011290543f6008923ea1e30044a2650ef8022514a86fc011295103c600880f0a1a300448f450c38022530a85dc01128852bde0088af6869f00441a74633802218ca853c0112889415e00893c2a0a700449ec4d7b802235ea828c0112459229e00888a6a09f0044956504d802247f2070c01101c141060089114a03b004492d5007802244ca801c01122a53fa600890a68daf004436b4fb58022430a7cac01120a13e46008904e9ea300448294025802200922a7c0110a9d3d2e30a84a908713bc6359853084b302c430082589d8f069c0738122834b068c0d24caf8a7e32ba47dc1b711f522ce26888b29d831c34af344758b8a11d240ec03510393a661a5954a9d0b0824aa2442d8a8a10b2057c69f015d08ae019822a9cff06dca634e79812252b260bc0992725303e60b8c0e9cbb15747a54e55836e5262728c5172a55393608395269bbb0d649344d9d802200748b1474386921d0a6b7c1b522b133860dc9056995f15149e84c8189aa4daa62fc1332489310632d939c95cb16249bc4a398f42374242ec1b70e8a415486787bd10ba1b6c47dc279072523e638f921a91eb469c868826091e71ca497548f181ce4762477c139037a32023b3c02d25e50c5e18b876691db0414a4748eb850a3672474c0912579239e27091a091cb0bc4432401d91ca00749fb48e586d62382471c4df234123860e9824691bf03bc15f48dd83aa074c1ac915691b710f42288ec691af1c4c95e48d18e4a533c22e8686919f15bc10c913086130c24ac848cd82ea231e03491d8918727a445dd5ef239522ae2ae8f10914b19742bd438d8e1a31041c648a3810e476401a92cc913f004435286a9298522562049448912706d40d981b112d1223e0da8ae4910b565c51c4883898612f434f850c90ff00440d380970136049c055812290db39441f38f9890d756ac434d5a92b9a246a40bd59d2b82205a432c71718bd1e86aa28ddc8ee71e843b948638d420d748a447e19f560f6c7ca47ab8dea1b422a6ce8524a1151e1b682c28a83) (q (ReplayFast.packedGroup 6 0x522a935c3492505413e1a4926a97db4eac827434f91c20d3a509d29717da284a3d9c7b32ba93f8eadc8fe2854704ec15156e981e6476277cc4491df15b9e0de914b210d5b96667823d270d595600e9654964f2c9c58882ef16f55b8e8438086a72701ac9c94ef9889e3be2b70c8cf2dbf17e4b6ed5172b5d5b66ad096d8adb711a423584f708714dde00e9376adb3297c48d827914655b5e01a80872807002ca0156d599a63c3a742c60f1d094dbe5318a2d149e4dbc52e56d396d613844f556d1a81e1c2c5cc56cf91c24134b0156cd8e4617b400b8702ad97394c1f38fa0ad93004c10056c783ee17e28fec4c323fa227a868d3ab21a15b16a4a8482ad872fb451184e3142529165438a4514bd3f661b695fa86830f6c7ec42a391c20a8c1a056c1818e06b29dac57d0e464ed2b5fc6b9041608346544c6bad7e0f8c1f28c6aad7f36941f38c62ad7b347c1f38c48ad771c8c3454d099a121ae2b5cc35526254ed68ac93b493af27d417789d6ad6f0f9c70656b5820a48f437e967ead674b2c3474bed89ca13a45f656b1853a0cea900c70d24015abe36a921b0a095ab624b8bc6a85f50bc5f555e1800e578219fd40100264f7a151c23d05460cfab55c54b0b4a59a43815667acce4c4ab44cf51090559568019654ab1b5a24ac6846a9b8323848778683229136ee70f8dbb07b6370270fc3e707ba387ab54c06f04815a861b59602a52f147c94b96a0ad4f119c94f8ce697c3124c24c8be0ad4b30e4802566bacd611aab51d29f29654a263919288ad43546426c84db140d5a7e26e84df13ed4a2694485f0ad3b43c4381569b851247d2b4cd13320061c0ab37d66f05cd585eb0b8702acf743bc342498d8e46263284cc7a11ba53f5638e86d29d0b18340664ddf87b642623d0c7a11d0a083c6ef4d099a12082465643d180e20f4278ed63d05493c0678e8f012cf53796a6682009bb337941048dd89c03380435a8fd4ad2f1bdc36956959ff20f9c73756398dea58e2b49c0eb01be0092944c5cb0b9a4a2240fc60f20051e6e3cd881ead23335c846568f83be07fc897c6b9225d55360d1954cad1b131c26f89baad031374b40568b85824a54152568988d611a40b284ab0a115a1e14b9384a7cb4f944da84d7136d4f9626d93e4ad0b2a4c26989bcad075234326568189d226f2b3fd499297e153a719c0311c65198e331963cacfb199c2bd53a58ba24e92b3dcf0f1e9e082c7be41078532041a316c8e10c5a1b3ab3cc9c113620bb44d943b9809a04141dc567781764a7c23456758a7615143265651aca242ea7cacf511f2a59a2b39cf91004a02ec09156718e46263496585f10d12172c9bd566fa982439ab36ca4d14d60bb4552447b88f611a2b35cf4b08d159a62b5866ca28b43fc8a25667a7424502b32d4bf0409598e5d7966189322eaaad7c1a72b5d597e309948d2cbb0c3c15f42db834e0b6c137565b821e439c4675659806a0492b25d16d0d1551d689e94752c9520c622d8830acaf11dc38156558b52153ab29d64b0439594601c8124ac9f15642ae85551e993be62288ef8ac9b01a4203564b8ade410a82bc0eb20ad5926a46949508d1591e32f84feac8b099c10e56438df61bc434556418d4a1aa48a9563f8ada52fab1ec37f0e0658668519618ac771bf40d48484ac7316a42ce4da38dea58e26b3cda307b236026aecd6707b23572b1cc5a90cc958de38e85f0ac6b1974102563399b258c642189e8ac5f525488f562d8a3a0eda364c6c50d9158ae0cc951720c558a63328702ac4f0e0c1359065008e5872b12c047040557ce00995f2ac47038409056218a8a447a944d37b2511587e2e8801d07061c8c86f8702ac3b44bc101561b861e5822b0cc6a50a9d57ce00495f2ac2f146c333854e9dc70634447494792c6264417689468d931b243814e3b87ba3b8a71bce3b07b638dab0ad1630769199633486650a9d584e8999611827a1302b07c5a30e0558369bd82be8d03152c336467b8cf61a04381560ba1e21b4ab03c6fb0de2581ab04c199034e545c08f56078baa4ed223ec04d08f95816035809e9fff3f4433a8ffeac0706f40bd56018de61c042f84617a5de185aaffc5b721795716afd86f52b8903c647081a1033203c40bd55fd91c21c741a785f0abf718f4afcc71b0d9d43f610190fd1f2a06b2af9c015222957a60d0819902fd579e0b7816303595786a4686130581576e0de87e485470a8c2a755d3842a4722ae6c11d022a4fa2ae5c11d022a06b2393c2fb19b10e5eaa383970e4e162aae0d12f040956fe87e81acab5702fc01255a9891a2982936c12f0d2a49b2acec1a1034e0332acdc37f053a4fa401250879f22421aac8c053037a43f40bf4cbd997a075aabcc6ef0df617d2abbc0ff01994cee2cc933aaae340fc2488996aaab24e41398968aaa70924198824eaa9b1be4260554b8ab6484aaa4cf51090155162d386b080ff00ac03f4f558c5e358a0c2c599030901b6038806d20f13c7678e8f7d04123d52a9dc5932a5730044424f01841a083c7805227a39652842b58590802f005400b80130afa489a25bc4b703495056a0a8392a4b3217473c489fa266130239fc27504fe2b12311c37f113e1c0a014c0290e7e188a725ce4b0416399a09fc13f0276009223ec47d24b1543601c8111022e4fa4a86808702b64472083c1070199) (ReplayFast.packedGroup 6 0x39a21a0c53f07c60d0229fcfeb07b23f7224fc01d2626198c8a040f5843a03d4a3092cb0a7e077c35c91051bf2127c8af8125220a227c07a92cb106a51842f9853f28da45ac8c3871d046e2cac5474df98e52071472894f09657077c35c801d297e48f4aed804f0e7655cc07091df0caa2b8a547d483166114fe07a92cb106a04948af849f239617e444f80ef1bea14fcb6c4a2984f20bb4514453f8c4a125c245880d151e14fc5c1489f81ea382a40fc46908f25c0a362c2a5199e569229fcb2705d60bc42458b2a879b4fa40434197803a3ed496a40f58d8a15f42c1853f0e5203d40ef86b9103e17b4b87867922da5234ab38247055e54a49df81a72e3903d6362853f299e03d429f86c50afa0074882812522be4cc40e29449024e17b4080972325821ce48ac801d01ce415c96a850b047e5c4c1e6807481eb14fc362857d0b061ca400e8f550a9653bc9d195091bf214a40ca819703320144321816d08ca030407a802508720f3444f4df98a7e1ca436285830afa00747aa91572746172c2fa94ef0a9614942778df925ca03bc9474df98c861b1629f86c5070644148af81c5035a55f42fc46c5a67a14fc1ce8729003a52f4aab880d220a04948af9331038a23cc29481272a4a5b042f681012cd2290c38180ef20ae1e84ac3834306aa0ae436286ad2cda12b45ba870d1bf25b6424b94469bf337e4436867500ee5a6651d91dd12494cf629f933d08125a6429d880d0762380ab4cc5910ada380a99ec8f30a7d473e4fd8b5f068a2cfa84cd63f0a9e1674b624b2d8aae4cf4846453f824a457c99896990ade14fc84c881f03fe17b48c38a8b2e1d14fe09280ef01be03acb4c856f2af6049c0de849f2e4a14f42af853f0c4a5ca41008013010e1ac2312cb2d239d14fe29f8deb2e4e1894b94c5d12b71189608686252db15c9e39d8e02ae4b4554b4c571d803a543c8c35699803a5c744c685832d32049407787a11501513e11e944eae470ae454582468867094c2195721ae26021ab8fc23d0a9d5c7609280ef0f42473a995c2bd26560b0a40fc583003a263439194ab2af217d482e93bf103e1a2ab87c723003a1ce4345948522b25c3c0ff571b81c61b5ab8cc2ad2b0d5c5e1b58246ae2b29a413c8a3aae2701a411f85a8ae23083c6eb570f8472559ab7fc5d122b551b607791cf165a54b45f08b7528da0bc42458beaa8db51b45fb545f85be0aea223c6b5088d335e66b81daa6cf17f4a2f4773802a5bfa17bc2f70ee6076a7ccc3d91f314a3e234948b26ce4a3aa78d12f1bc903ce07982c29f270414b0b8f930df653c4a14570da21e2cc223ec47d080d5c2e5398a6f091229b2545c1d322e64dea540ca811516122c5414a81891a124c54050998e464262b4cc01d0e46049408290c90cbe5604990819b0c1a5a648b857098dea196cb2a515f8332457aac4d58912494266840866105621a2a6e7c56d2c592cb65938493092e2cb45c84a398136471a3d0ca3921321e846e753a38cbe4e8ab83d0e50a9d5c162ed809d04e14886910854eae0711a423584770b69559e2b79566ae031c0c8b1866cadff004c0a294ccabf74efc82e458d8abe16328b9c5a10b4a41aa27fd5fb0dea13fa43ec0c3054918ae0a2851c8c4b449443e45338c5614cc31244c989924ae43a58803031a1fbc8b956c1a99a471aa5fd0710e7611fc24085771e710436a9681fd260607fc08694bea8bf5b0459d834917313f662a684531c6d2d4631e945f1fb12d265a48b6b068a281a4f1cb5113c62df41a48b32a4b349641db4b15962a299c0f08acaadef2d145b3834717992d464f1834b068a2d429acc35526b15b062fe89f4a4b343ec8b14171833e49620b2c17102ca06b2b3fc13d0985583e0b78cd492ab264c1a3895482db190c235416182da05840d64da38df6368a061c0c32d81550632482c29ebb1c94aa046898dfa1bcc3444e3b84123d7271bce3707ce38ea8d2c4b72d453eae8d28fa89cb746cc1ea4e579cae0f8c1f28e5a9caf3eac1f38e5690db5bdc4365537aa6e3912accc4511d594bfeacc846aa367167cb075039a90a587233dc5a50b4219ea7c9d1b32cfd3d6e7298f9307c23e82792cf2504123d6a77ad2ff1dea115c81c52058dc2481297cc3f325f248c2b7ec7250d0d4a6e286929b0a115beeb1d9616ac530e04b1456f9a4e657faad3d5b72b4d5bde1ed83dd1cb55bd6aec93129117222c93956f3a23e3bca61ec50b187a11a2a21c02d28854ce619a933905495bc61668a4eaa1f08e4a8756ef8cc22fb2b76c07304955bae2a1853d0b1d5afe9bd96429f630a0c7d84e33805a38cab2dc1372d51569e3be94f926253ec6140896893c7278c50c834713d909de13b95a693533ec47bf4277935209dc141893c93532c0c13a89a8ab4f569c55055d5a08209baadcd28d20a1543e0fb854ea91711ac23484ef08714a2600e9288a7eb0ad41275259832e05ea311c7230c45132e13f9258894b132c252487f833221fa88cc8e122314eae10c965a90bb09e442e52cf89be4fd28add2cf22b519ce00e8672a2af14f48ab504f89d2413a657c54b195d229e00e88a69fd300747f44d09ad7e34229a8c5d326a14646081950e982f040460b512f83be44ba869c1bd21a523de0d888f6918b135446245e38e12178a444c70f232110ce2aa88888193032421952838506)))) (q (q (ReplayFast.packedGroup 6 0x3ba622a8ee8aecf413409157658de21bdc3675735ae6a3782ad8c0ff2b615d8e3be8246a36f155c8db9432848b0d5411d8244a3fb47f428557618d421c7c36740c990a60324297575fa2c60eda066d4730199594e3be85728973101c03884b903493f7e76284451fbd2fceb29822696532df459482ed17e55d7658b8baf05da2d7a25cc4b907a9446e88d82a4aeb73a1c243525da8d25b3a842c3db10cd41de379925c8b73154c2dc908520ed5d6671192e71c295d5e6f692e71be95ca60fc854eae230f8c43356fb9f3e40de0879004916b22d42a643d1895e0f42748d0371d2a0f8c748503787ce0f9481b4f65987248c4333910e9e8b3ea47a282091ec95036a0689f4addf245c49185af124d5b3611e8246ad13047408a803507993b7e1f183db1dbd10a600d84292d113e9e0f59276888311542208fa684d7461cb12826aad57066cb94565781de039c286563988a23acab02cb6512f209e456c46159d0e1854b7d4bd98a1e144c28a8bd8abe337c4b888e069dc73b8c049528184ea2b32513d281144e2f3a151c01b054609020fdc1fb17d9575613c8ad69f5b5a047d689c2984759d497e8b2694472ff46118a011446134450e4bffadba461a089c1190072044c07383cc944f4a0451384df17fd3eb626f8a9e9f4b3e942218faca9130994b024d3d9a7a0b0a5a0c3491681338ea3d8ce29e4b3c947c443259d0e0c92967ccd529112ff69678bfca67301bc99c55ab85fe5bbaacdc01d2ba951d60e295f083fb011c0fe544f8bae595a4c6c6a9289d15262a4898ca2af00748ab50fd83aa56aa0e8c1d121f947f689991fca50f1becb1c526d8b425aaa928c1a32d99338e6719474a31b13549364fe583aa566a305c55f0c153f5e034928691bb237492848c583662312316c71b0c59291e8c68a4684ef482c13b4d279fbe3f947eb8d271ccd5d560f582e6ad8b4a340fa86fb21a14fc613e894e8daf077c35c86d6a047452c04290869d0f1bbcb6248b99e7a40ac74388b920452fee51084d317f540be8198a129fc340bc7f04c9789be325a817c675205d4dc60dc937082d75a247a8816a93b7276c50b82ed13d921be377886ea32f117c8cb53cd85e20bbc4a14bfda7e22ff25c6d3cd13d527be5c689ef13ed5d4e96987beaea31864065974c99f733ec7cd574f92fe2dac1428bcca86b0a14a1a442b8036033421583d48ae71cec7f6857287ff100c98183feae9b49d46bd9060971b134c2748b8c93df13444f7574b838a0482ba4c1c52599573eaac95cf1545133e2678bc283fb09940fe573183da5cc265fc1ed20a105a6828820482bb05a40ae911c98e732fc0a68c7282af01f40ab46158c2a11faba3d27508095d164338f0eae8704f45935741846e09a2b9fc045286105ae377816aae7b207c2865489803a35548a65409a64e3362131c26328114c9e8c29326a8d3522404c809d07654c9ea3494c10a764c9ab9dc45d25f916762ce923cae7306642945737868a2d325fecbc909a62ff2b9ac2091bad5c6eb8d826ea483266c920903e80a3014401255adab5a4c4ab99c99b207e1254a2842699b3a09a2b98c26720a15cbea349302ae5b26bc03e8a2eadb759dcb6d572b94ee22fc51d572983523112b93c9c100fa2492b11c1c52c45465ea4a9196ae37545c8e656cfa30a1df47f645038a065b3c28656d381060214012507181060214838569f83be1ae4b8d47278e4e4c0a838c1bd209a4b8a799c9e920e23362200d69f2da50ffe20083ff01363ccaa34d18529823fa4a348268ae4b07ac1105723834206640bd430584420c14821571f9b3a4192b45c45f221d15ce98181fd0ae6011c2034c5f98be5a2a93ac09724e95a1606194acacfb5a34b4247ab8dde1eaa4f1c9e3092e4d9a5fbc49709162fdab2bc3ab2cf9415e698905682d75b14241415f82d6057c0d65197a26a12a4b2b9196871b0d1c1c6571d96aa2e441a28a20a32f52548925033a066139c2728a78a067270c27189b4943f112481944cd89c613942668a1e92af465c4ab570f820a120c9a2c6ef2e1d306e60d8ae3268940ce227843d20654d1619e833b0c2a4d12a8cc1390979284e5099518ae1f1bd437d96168c7f0dec31f570980fa02928cbd1970bc95c0e0168e44ad8b1bd437d86fd2c2d50be5f0942ead835c1439d8feca03f0f741f3901eacf3269403e8a20acdb0a5cb4386f506794a4e5b29293140105960b2850ca25744ac93d564da4b217cab17c3a50f65582e2cc8b2c964f44cc26149d793ae59e2522cb27148949662a0840a93bb26cc03e891493af275c17882eb13b918ae92c8013002a18aaad3c96f09c2240a1ebd29707ae2f22ad2c1c50e5214a2591cb7716460bb45f554f181de1432914cbc709222ed2910d2292e3e4882a23d4f1288d55f67da86ceaa5314740d68c33012e00921a7c71d069e17d2a23c36b288d01467c88050a9e3039c89554c38cca472aa36c37f2c5e4792a23c0e724f544ae04280831f2244aa9dfc06b298509c6b048270a44348a491053a39c320f9c6df429587620ecc2a18294a67b188448d4075a36601d2947c01d2c15415e1fb81ac9ff31974b844ff5a36642ca7f5cff507b63fe27eec0632c993d5603995a69bf305d48ec4b2b922a23f41a58926951f5adc6dc489f8b36300a331c3cb00e914fe29f83e507ce3faa29fce6d07c6) (ReplayFast.packedGroup 6 0x1e143f18fbb260e0fcc7b580330b36016c1188e630006001486a81e9093a0a5429a846d08463f1c2538fcb08925c420e6cf1929263d4c115933b1cc63d5400e8d3b0ee21e140e68f6b1f763f346ff8067197253dc938810f07f6434a99dcfcf1e32155ca498f53041250cc3b8877520b620643a84f559e323f3c2ab94931ea608247aa8e6307ce50cc3bc87750e822064a4f8fc3267601faa4fd4931ea6094c7b593071f75377e2ab8ddf04553d56a498f5304a63dac1288f191f9e155c11587751032090c7aa8fc326320f6c2ef827d08264c2c12190f2a9273f346ff8f750432043c7dd542f84324dd6021828ea6b742042c95357adba09ba991c4a70ef941b6228845920da0002984c3eb081948b613c8ad2a3bb0a14aaf8e54a31323849228170a2934104a005077aeca58da78dc265048d0c9e78d832702b13f5e470871b0b02161cabe47d181ba1f42193c63d283e0c9c9ff92a90abe0dc447080771fae05d4003866c9faf0c9c04180850abe162c78d83711fae086c0de82b7226e48b40bf4fd7864e157c2c5856f1e3608741b888e1064e3c6c7eb80852b213f5e2af858b0ade020c8ee821c9e373c6c31e83270b253c6e1b883270eda021436a816302ea05bc47080831f223c6c2c9435f8dde0d7a78dd5f90df2464c090466d8d8e1b04a469706814306dc0504327a3520c9c2058371069d0c9e1b8824f20ee0c9c2e7871d06e2238403b8085010605bc0038fd722924394381906b0abe52347ca81e50b2110c678d83db1e41041e3368431020d3f5e83b832700ee001c0b781630106173c1b888e10d421a74aba8fd7035a101c9228dce9faf027499143278b9e1c74193837111c21b5436991890abe3ed47eb856d2bd2101a83bc71d06e223849ad935720ee1b4c94790ef049e02140b3815b23264c229adc3710daa05d4127535782ea1db2984c55f22aa0adc07a522d834204cc9164ef7a1de518266bc55719ad3b7e76f8ef69767144c2888bb29f4b00d48c94b2196420ea23fec7fd075111062208fa4a42f00ac98492169b6f00ac6db52e18e5645aa23ec1a708f94ad695a8410a5b300dc0915259821e3fb2906c43b24193c7e96c8f1ea41b447c50f51dd80a641328e8c52508d53d962af870321e25a0a739cbe101c24732719d27727cd35d6b9a8df09aa70c4c32187389a87149c2948729081934fe7b2852e98b301546ce4b27964e1c549ad4b2795361c3c54e42338b3608ca590c0331c6522de45b919c84f709ec36f8474845b3d641168c5893c7219c05a491990ce3c1a45ac0730d61211e121932a815f1924057481186d6142a35fc70d0d7d17ae1f185ea8fe355b443647df87ce0f6c739462f8de25a5a190c3210c5e2492190c321108d1f6e1b695fc8c5f0c84250c5f30e464962190c62f123a007439485f10b9a172c190892526f6527a190c7290be216f496594611ca2243c2f9891708122464317891d2c0222d44938321123e474424b891a86431c1c1bd8515077a134490686950fb61f7c40887f10ca646ec45984a1122204ac47e8415064207049ba48b5922e007431983a5123518be45a87230be2172c2a492cb003a122c343862f123522d624889248c1315b46a1445788ae5c420cbc4ef084a474429486f526ad01d618786090b122f8439481c50a5253bc00e85850afe065c45a898b1642161400e857f0a9e16240918125033e069c0d480ff0082040c02a80250cda49b403a498ba23e44940628122916b065c2c48be111e6182439481c50a524b242f694ef2a1216142bf82070bf6152c4c59495270e18346ba844f116a278a4c5c1970b122f8447986090e5207142f692c929de16142bf898b0dfa1be40d481e505720ab430d498b8a9617ec5f081c50a520074103948d0c26262c4f18ef3164305dc12485b701d6507c2858b272e86283e029910493c7593c5d782490b6e0f0c2a692e103b1262e24b88b586862dd4b2e81770e2612445078ba7131601f445a91dd296e2b9a0cbc58917c223cc3048729038a14a496485ed29de542400e85850afe081c03b89e30a9e065c003965e832f00745f081c50e5214a44f1854f0bf653bc860817900ee2dd415c8df9032e4f04156964f00ca142c5939495016a22a43bb88210f462c845fb844f0c4d2fde35c8d51029234ea590c4971a7e12441768b2093c705e46aa8cd5003a152c88f89e3057200e446681972e86142a4f1cd550a96447c03b801d000e048c092819f02064b3c593866d10be142a304c58917c20714394801d0b0a15fc304854f13c6093c123807700ce5db40038123020649b24f1c585003a15fc304854f0b122f843948303049e091c033926d2eda524a304c30f003a16245f087290afe23cc2c286092afa17b4a77950925920b0c15e80e70c260a7c4f146098b122f844798729038a17b4a779509259200742c2857f0c125234b1e81a903ca18d407389e393c6354a5f0d42f17c22fda67fc6b919fe329c6c05773801a005402b409f807e027a44bc96712de253c4b0889712595dc64e4890504f227aabb7d649291558be1d58484971b58bcb6c49ef93de2e32bb6d1d91bf24652b78c1b100fa0542ae0c9b32de229aa80cc42514450b7638182dd2b813a3e74783dd203128462688be714215dae1ec8866adb711acaf38f512db55da697f877c8c2311dc2ba86110cd9)) (q (ReplayFast.packedGroup 6 0x1bf41c1837d119a103466a84d919fe101ca28968b25cd094e129829089b3348c4f18d1f1a1e113c842425389b2037412982b325c9094e12986b703521bf41c1837d2482120c22f973289b30a4403b82870d6e03741c1837d057a0c3c442429181ba348c2278077016a03746918077050e341c12981750066278c676877710423ad435794f084a701dc14380dd016a00cc1298d231a0e346430087331a3d094e03b80b5050e1adc06e86b907020e0c1be84d904a60acc148845500061b466a882c70c890a4626c8077050e1adc06e838306fa0acc46f945084a7090c35c822b0ee21e1401989e300ee0a1c06e8da91a6633f41298da50566166c6a48231058e001414844d981ba136435b8d571b521bcc37c86d107060df413186b51b4913661be83830d6e278c03b80b50de6037437c86d11336098c26c84dd10cd278e607811b1a111ade4f1811b181e1ada4f1c6f313c6037435c81df007203d49729463280658ecbb680ef17c1278e10386b781ba01dc05a964f11521dc43ba87851032278c54084c50d6d2a062ef86b915024c646d28d1f1bf2019c6538d0095031ae46c28d7d1a1e37e402c806719ee28fe129910093c7231c98a8173048d1ade03b80b511521dd440c877710420374b2782870bbe28fc6d98d39265e3ad44f186b707b235646c28173118d28fe98c83e31de2422c6c493151a090376b5580dd1502046c6a540dd950203741c082b107060df41748d9f16924ba4ac482b901de039c51f810f2e2a58ec5148b74947f1ae41bf838106fa341c68582c7147e29025a4c2e926612a065a4868326622d24341803901ba518cb1d8d0916a203bc5404b518de6066c29494031bf12d2606e86f300720adc5a494632c763424a01976d16612d2615b933081bb081c03b80b501ba10ec2318867169236446b58c2f1ace01a497c4b4980ee02d410380dd0876219c230846303521bf424182b70352066c09380e929ee4b3c6ae40dd856e1ae40ef821f2682014c00e820700ee02d445487770f460ac438081ab0de6066c37e8b510a5203745a494dd080a02ac66e4b498d721bf4938923d16922f8206ec19b0de614a402980dd2a9a34bc8b8841124e214bc03a40dd803a231c06e914c9a5f1c040d586fd2a9a101c8b88cdda21e53da5a8d341057205d465c8246969319bc69781491a892bee98b8240956704c493241f383e6530a040c02d0101294600e907093c311442248eb693470dac8a548fb837a039c189812306b706f400e835b252a452c0428f908dab1b5454f84d114e51b56263942a8ccb007480e90ba8c7f51a4939437386e6199223acfb11345105e923885a879b3c645a483cd11f62bec89043cd91f618fc890434f89222d82167d277157d09c6482847513d60d3c1389407050a0b3c78c8b490c7a0d0c7eb8a51082e13fa167cf19169218f41a1945d06be0b3caa142719e322d241a188e104e2201c50242cf898a5bf41748d4d252509c678c8b49068657f478c8b490e3a0d3c1a182cf0da609c412742cf93d61c4c1a78f1916920d0c47090f114a209fc178849911d20b3c500434f9e322d241a1834f06863c645a483cd14a21b5455994eb14011b5631e831108073f5cae243cd93d63c645a4840305d20bc417583cc880727aca0389e11e322d241a1840308eb44845598b511401100e72a8c7b13f21c6c31e87bd104e1efc3da84751392100ca2e921b0776131487589fe882f105c2098b5111f6281220bc9eb04fe06dc1748f1916920d0c6e091210e260e4c3dd87bf05fa210440589d90ca619dc30e84170daa4a4c262852099a30c4c27f4b519e322d2457dc49707da473a559c499224123ee78c8b490c7a0d0c1af9380900f1c6c31e90a725aa43bc2f8463f89324a4a138cf1916920d0c262807713d6241413882e9061e26d413f8d4d1402105c8ee9406882f09fc174840913f2024446b8a051b822d42167c40913f109c64f58f19169201dc48282cf136a09c44e491ff0c7e21741e6ca0524f23342167c2cf100d09c61c18d551e322d241a188e12dae0f346fc82c30576191c36086350d8e19cc15287032c520b7c11c8270879b26d41c18d5519aa3c645a4800b00ce0f34502871b0c7a0e0c39c8afb207253821e6c90513d609fc0db89e11e322d24262871305e235341c98a010f7e149427d84f10f6a0f348e789ff082e04144fe4807900e272410e92bb27d5201e48289eb1e322d2403b91ff0e9a20ac31f8a0526aa11d4a03463f93d601dc48291ff20aa1ef440481b7098a1c4c29088fb14020bb42928cdd19a2040c8cf950d024d0b3e4f58905036e278478c8b4900ee077c35c82cf0a4a13c44ff85110262201cbb889c90c7e03dc9f48df90245201e78c8b4909f6473c1a181eb100e125c89048078c7a310499542cf83be27ac48281b71e322d241a188e1098a01dc94987190a42201c404880f0f3e41543e091ff139207ac4ec82cf140a4d5420942cf920a355466a865305da39541678a030512429c559803920a13c6678c941113d53c661a5951e9cc7444c97790389bff06640d392d89a773e3c9188df48a6b4d1423f442391e62f8217ac3831c6651a4a4a94be852b15fc113414f889a053c00041e9858a0bd20e6c59322aa03d2001cfc51eea524c7a98f1900061dc41154003839a3f0c7aa8f191f9e155ca498f530412) (q (ReplayFast.packedGroup 6 0x3714751831f267e15b41cb8eaf1d3637147698247049e561ca6f82a30b4e3b3c1ed8ddf0bbe06aa151c8e10a9e090435282a2863f49dc9388ecc852703d444240f38c8603ca08fc053023d09a634b870d04d20ba49004269a58e1d0c42580cf0f4a5a6c15f4155850a4672014c4d50d2a04bc0d987bf0f721d8c3da8833116205548dd84a30d7e02cc014425796be2df42d78b78845f264c4c785af12e508b611a833b0342105a0f1c05300aa04fa0e7c1ed04d106a6ac393eb049d068e2ab8fae833706f4694418584fa023c97b41778ba24a8a06cc839082502d679790911e4d016e02e8730800f001c12780770ec1001e0e7805b016a03641c1837d03560e0c1be87b30bbe0e0c1bf800700ee0924989801d005a068c10385850b120db40bb819b0876061461188108337219c65a8cc6830b1ae43c48c9f1bbe322c22d8d8882ef001c35c838306fa4bccbb88c730456157443387750876206477792fd02ee327c27390911af905de35c822b2136327a06ec05300aa009206cc05b000e01dc1bf8383113a08b205ac05b016a001c03b96bc816b016c63e8ca900ff1144669405b839e02d468f81cf016a32a42ae89e301ba312401681db0eea20643bc87cb0e821dc482d80cf06860dfc37e838306fa0f9c430843b00b633bc9898d0f242e0614117805d00fe37342cc83c50a72051c68c86af0e1206c424e8c8111d60ae493585070c420acc9608b3a80b7157401681db0ef21f2c43083e70eea20643a087710f0a1cf402d8766816b037406c84c518d60ae41568257016a332c6559443198d036606e82ad07020e0c1be82b3052605dc32280d907ce0c7a06cc6b901b231320bbc6b903be0acc07a82ad01ba0a4c1c4822b0eee208415c81a903361bf43018c4d18de318c0f18c5502ee3ad42b6927126021abc92585b48c071c0437983e70bea3d64a908d70871302d41f38cc685270acc15c82ad0d721bcc1c086fd04ae332c6558cad058e1a2c33a8b1c84af0acc15c89e3055a1ae411588670eee1e8c227849717ed078e06e844f18dd073e0e782b9198636c40e782ad1a6e347435c81df07020e0c1be82090566087c6a58689058e292c1b680ef14822934514933c839f1ae468e8cc304561dc43c98c9b10a200b403b836b06da073c6d88dad2659073e35c8d1d1986082460381df07020df430e82af056a34dc10f8d4b01620b1c0e781e3052626c45208a4d04ae180c0a68389275121463b08c66863f1ae418f8d388ec30374003405b83620f9c845805b1d261d9ca8d84e70e12007c3b08850993f36cc9968c9e9db71b04363912e9d7b15bcafd4ea9a1ca1a3a750c3f321813a0605883e7106110de0b78069094e4c1421b956f0a965b6a210c0b3084125560ce827f12aa42a270ecacf14d609d44b7478783661e1a314c86b2dfe5b622dcc6290a6e16e26c0d145261d18a62a9862922ce218266bc2912b3131de2a293c10405206e7da86d28fd3208483345558aae31dc3f442f38aae4232119c02f103507a633a81e880b30f6c02c42318a0213e4571405980b2407c740405987c6406c8088ea11dc2114401885551b023cdc75490011c3a00d49f58cb928c601640328f6d040e166c0ed87710ef21ddc3c287570f4608cc118831d00c6572c7ed843f00024bb480b80b11f82333c1628103233e230caf782f3035e14941a2827b0b6a1abc66b48a3820a4fa44514eb78a461b1c2864ea9828e41b2750c2911c3935ae0d18d6a880718f42014ab38d322aca0c2c5570309391e0e991489b9b155498c4429801a10a26d4c0dd20e51f4607f87d088fb1bec23e4da58cce58ba19fc267067d368e04b9496827704ecb584d9f808e5222063c0c7267136460dd9370860b0c14113459f8b3e4332514c2f11451361647092209ad706548d24d679c8e39620eac1d52ea135760e9950e8d9b18ec3664d5985f659ba201c31106da100a6abc65d0d1d3546392868f1eba58d26a4d3f326f1351633a86bc9a6701548a58cfc9a5f1384691c849059a2014114875f24920922685c58506fe0d74431928f2d9a19b2684c2fb0741341e03b8ce09a0b07149d84d01a7e62b9267fc3270e3a593241cc5cf08150fbe1bc87070ca61baa1dec091025e0ef4b78875d0fb21fbc1f786e1107133f60749086844b48ac1124bcd99fa1c5c3868bcc99fb2d9c3848b6a99ef00d4844805699db2d9c5e582ed1635337621d96f2985f00d41878056981f5a4c1614671857e19c46674437a60a129c2a5956f086e420c94f43e187e648c20c2c3e100ba50cc0c2859907c2485c26a91b685cb0b944bf4b5180d2007401a92cf1f22579a5a4c04300ad1cce6e687331df52a06af980568e673bb4399821b15023b6ca7b94ed08251cce3998ebc95033b6c77e8ebd0bbe043ca908ea104323b946ef8ea88e67043c76d45e1a6da178420386f529d10e8e39483a28097077c35c8cd5008e012caf346f9843e44bca1042e595be09e45b54295834e0b94b12426da30e09b414a82048da33364b3246b782160b82300c3e31f31136666a91c685230374a8642879b46477a129c9f3286a240a0d5d30b261a509206ec077016a037412986f32b0e5db206ec077050e1adc06e86b907020e0c1be81ab089e348c00182b30da106ae0cd86f304a614a42dd89e311521dc43c2824302e61adc06e87010356) (ReplayFast.packedGroup 6 0x6ac00e80b500a6015407995230a060864200809d22d616f41e281952ce50f1600381ab003a02d4029805501e6548c281821908020274964916b07461c748c285bd1f2219cc11a85d504521c140d681af071e1edc3d286eb0bbe02d424c83ef07891bae5a18a01240e2f22339c007037a56fa2eac007016a0d0c1e6824f2bce414a2ded0490355140e0d596df01e510061d1936885ab006cba042c9800e049402a9672830f071480340f3ab2a02d40d586fd0dfe03cc0c382c906da1d0caa082bb058633b45d68ccf0c1e191c453809d081a3f7a164c18701e625ecaca8b67036e06ac05a86ff168a1bf400e96f72e9e0b541728a0305922e8c8c292770452481c3d287b7109e33b4321938b043252ea172c1bd288e0dac69942d581e602d40c3801d175a0b543758a0285ab06acaca86ff01e62d14ba786972dee2f344bd8b67036e139c1648ba3230a08a4903926b0f4a212c22986bc859306ac37f80f3168a061c1f582c929da10345db944909222f2a164c97b11aa48545e24187835602d4aca86ff01e62d1437e8b1b16ce033c06f80eb01ce03bc39e8a03175a16f42ed8ba30a2a061c5e682c92e9d061e33981aa81e706ac05a95950dfe1bf4079895f12a2251438b8187019e037c07580e701de1cf41e6890512e616f437886f70bb606cc4b8851505aa0b24440897e859306cc1ba8697274e139c926915d05921d9216ac12d03561874339974f0d2e4ac20c3c1ab016a565437e86ff01e625144af818706da1d0caa082bb12fa25cc66782ed11b5061eaca80b503561bfc079895f0e2e1bf44a289512e9e0d1c34b82d50c3a0b944be865305da19dc41f8845030e20cc3e081df0d7a1f0c93b84c512f21034a6242e5835602d431886410e610b564a88697068e1c5c1ba8945016a06ac0ac965d120a0a24667812d036647d43d487ad0f4a1ebc3cf87b7282e0bb44be94d312ea144c32b80fb102a064c16a85bd01125322079c2852b2a02d40d5840116d21d042ea80f3038a1c049c540f3800e02d4aca828508022da43a087430baa06ac00e8b650e2a0b940de944706d6414c8a5805300aa03cc15d84c5222a140c0618077011233823a1c36d12a51756aca828508022da43a080b5035600742ec85db0baa4dec2068159058651241b682e48e8302d40d580df01d603bc39e8b5f0bb61034249944916c91cf665f915a8e635b7445346fda4fa07ac37d821d04de393462c4401880207141429595016a06ac37e849116c22034380d5b100a6015482846fd8df617642ed9399069d1bce07386eba88e0dac3754401850a565424c8b6485cb2d945b58b2f079a27ac200812d059a46048d140b5816a565440b40b5abee02d417286f3093229ea379c0b505ca126453946b9ad260492008c10300210bd62709452816b53bc0d587290ba2177c172866f05ea17c4a5e93e7296e1ae454095f3051e00dc4678027049e1bcc15a964f092e334c1d487c7103202d2379c1ab0bf2069c8a146b983560b9433782f50e5217442f894bd296e4f1452185df0d7238346e98e050066582a35cc729035617442f882db038a0484239c0070566044c12742f583560bd411b85d1251a0074b498417838a467a17ac1ab0ba24a34124828f035658ac8c342e585ca105c23988170d7206ac39182f50d22529c20542f58b0600742be87230ba25214899918524ee5b3c17a8d5c8d73001c23981ab102e174417284170afa09ac00e823922b22a2c18996ba88e7300420b440188022d9220bca7712fa0a0c13f8bcb2bee2da21f7ca05168e2f3c46c921485cb06ac1728a7712fa0a0c13f8bcb25c22da2172c2e51cfa06aa172cc01102d06aeaca81ab0f660b9420b847307461bf21c0c7291a090b9623983ef0e260e0400e87b3082e00f42bf85850de65dc40d987312c0a1ca468283ed0d720b941a58007038a0c3c077919f2b62539cbb796490c3a153c8c6926d22fd1bce3d98381003a06f4074836b061e408ca0d46eb80aa0e221f7cabf06f60e0423987b30de61c0439896050e5234141f685f716c60b945ae94c10a221c1c34a85c923ce1f741f786eb28f22c3a398c49908e51c0623986fd0f6615fc379838128ea4eea379c38108e61ecc379870116c2041424092cb093258140e2885308be0792380c49108e51bce55f838108e600743d98417007a17ac17287070de61bf624c96048de7001c1bd87291a0a48f4a77870317662d845ae86930ca217248fd91e68d7f0d5412795872d9a153c31b829f24de476416046b9abaa25da352d2cb0bd511ce20b84728703105c1c0869b96d2125c5af4381870248b44b946898e3a17ac34d836d2bfa507c37a8fd52b0e342c1938d551bf24fac15d821d05be0a921c0c417092e0e02301cd0904b65a4a2f5c0070e3a5a742f845b9a302481a283c5890c2d105e3d98d0103550f1624c8d4912f90e06a25897c837f0f8c669407f800e379c1c081bf1f5e01fc1f383e31ace3d14ae6881d082d01fe1c08f1100fe0f1220bcde7078a0e047888f2520da051c0a593eb1acd0f166f381bf02360e0475c439781de450a1c4c01d2dcd0e0e22784510e650e066f38207021e38ec796437f837a44621bec3e70d6a16e219dc5eb20260f64814431f8a964ed4aab42a39da237141518219063e3aba151ced11d5e3714151821b063f043c76642a39d9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b0c28396d911ee2bc40cd882502ae24ccb5d92c128722bb457591e1139520963868933036e141c51981570cc2197c33c8aa915ce0bac1c987bb0f7e1e0c3cf8763042648e41449439057a272c1aa8ab5238a334a0cdc5071466055c889819b0dde20920cdcac302ae1a3c41a872515da066c57548258cc2209247bc15709ff0db427f4527a2a6444a283c1570a4e141c57645279266055c6008ac3036e4ca447b8aeb0e4a533c2628527139623ec8d4919b1a962b4c5788ae90b5e302a293c15718022b0c293840315e123de0ab8c011586066e0ab848d15ce197c082893327022bc48f0819b1395228e0ab82eb1552198484090472d0e4e0414489cb156a22dc5784825ad1e01fa2dcd58b0be9149e4998c2915a50ef61b693c12cda2374b4340f389c203ca0abcaef2bc6055c5778527114657dc20641578a4e2bbc41296d928a200f42dc872902ae272c8d48c4d02b1055e577852715862094b6c893315c202440e2945115a6350c262815709222b9c082803d003a23dc57891ed0d4a2ba40f280cf077923de03e834b2211055e49982ed070e2aa48cf80e7019e055c4e54825958620942488ae6904b1c4c4998ae101224af417882ed1049228e29688f31586228c24882f105da2b9c412ca331ab22aa2293caef1266126457581c529de2bb43878d7128a22b0c0db88f70a4e53ac2628af115a616bc61485e51396209441684f310661f0457483930d2a19d435d48f795de126457594ef1ae251442488ae7020a369447b8a330b2637d48e4807e91ef2bbc2488ae709322bac6b894ef15da1c3c1878ad31ace2b0ca779451020a171c0e28933003a2034091805500a6033c6be83fb035a19cc09581e3027a272c9bf8ae909a623da6bec105090221fc2034d7195de126457594ef09222b9c2968d6723f22b4c57689331466164c14180590bca20ac3a6943d0149359e08281c507e60fdc06481ac9a972b0c55a937f068e46a45784d498c8e18d44534d399d0602d269bc70923a534ce34e86c3246934b691b857b1035228e5618aed15c231ec4994007800e228a694c0071d5110de00384369a3f001cae5487d800e21f2332c0070cc909b6003826c96a3001c5a84d1d800e5732036c00700d90576003815c9a33001c9df466d800e19b2687c0071f4914d600385349a17001c7314cef800e3d92676c0072ebd332e003976e85bb001c16e4113800e044a5f9c00717e5331e0038de49987001c8cb4165800e05920afc00702bd32fe003970e996b001cb424cb1800e415a182c007060932b600390989957001c7fa462b800e18aa654c0072bcd327e00395289937001cb804c8b800e373a3b9c0070ee52a2e0038a8a9903001c8b94c7d800e396a639c0072ced030e00380c28cf7001c33d4161800e0582637c007236531ae003903898cf001cb514c63800e59ea62cc0072d4d31560039616989b001cb414c49800e59ca364c0070d9130ce00396489847001cb164c07800e58525fbc0072c392f2e00395da978b001ca7a4ba3800e53320e8c00703a1182e003860a968f001c619451d800e14725a2c00722d92c7600391629637001c9c94b0b800e47a2553c00726e529ee00394b2949b001ca56451b800e146a4efc00713bd292e00394989483001c9f449e3800e52524d8c007291925ee00393fc92e3001c8214953800e464a4a8c0071a591f9600387e4928b001c83c48db800e4392309c0070c252366003929e91ab001c80e48b1800e447242fc00710bd1a1600386849103001c83540bb800e02ea381c0070e0506b600381ac8e7f4a2c212939e860f1c8c83485f329561624a2483070e7e00742f985830e4617d480194ab0b12515c4588a2d110237c2458c307289217cc39185f50b12515c4588a650b1256a4003801d0b06172c3918f9306264c82458c2751be11cfe938947b11da528439f8a41154e09d47c6473f8e7e2b142468ac88e7f1cfc458848d14c922c613a88b08e7f298439f88b183c23d3a183d4490be61c8c8348969060e49c447688b0860f17cc2c494ab003a160c39185f5200651244b49457060e18c499088b1891a2592183c915060e5a3c6ba488186264f04703968f041a3782428c00702b641340b3851c90732f945f88b791d32285240ec00704ce45b222bd55729e5074e0e9806723b22072151c2a31f0e3c2422b8f8a903b074cb2c8cb083a7019c0e98085102f039c8434811806a59423eec4e1036a2124865955a8f8f001c9df824086ff001c0de93e906fd066e073819a8f67039c3f547af8b2a30a45164793aa3a290a0fdc57703f51e2614882268ecf1bd4b0c4765800e045c80e4761800e5a223a0c0070e4a592cac147018016006c39e42d580160b52195c235048d0b4e3dd87b70f3e1e9419582d28b7316141d140f3900a1d7c40187a50b72556a05ac0b5061e03ca2eac1b10366257a281c635059b191c2a741abad3e506a079c2cd024a03cc05a82cd035608740f68503230e08dc2dec01d2d25140e00e809523de099482691da880308740f683ef803a04948af9187046e5a4a1e2c007277e59ca166c0b500aa014c07992c90bbe06ac00e95230a0607ac10c916b08020e8c38e9185013a08a42de8f91046a19cc1f785d5059a0bb41e242cd965e27ac5b282cd16d5175658589d916320b3458f43ef92fa0fbc5e343c5800e) (ReplayFast.packedGroup 6 0x3264660803309fa35fc03488c702b6059c07188d4875308cc6d383a9006213f46bf806925f235a21ecc39f07520efc1ec80310ab230d401a8daf1ae65484a318d871992081cbb543d9873e0ea420e8ca1186a33246d7942f023633ac6a78d730416548443383d91b0d10761df83a909d615643fd803320b610746628c11196e5484659439f877e08cc1cf8c6508aa1ff40198c3e8ab315643e744eb87c613aa3fec3bf0ab20e7c6368c650f9f0f8c3fe84ea87bf30b41f18c34877330c461083f30ada0f445a34233846630d41dc83db016a30621dcc3bf089e08cc61083df075214542878c25119a0fcc75090d50a864bfc1dc974b17a508ce1df83df075200d41488553089e1f3c6c38c8d1b06357ca1794f724e2518c1fd8cdf196e04141038aa90466552c6888cb9000a1dc467c8785147d1f3e14887cf194213f40198c748f9f00d41d483bf006213f46d78d73285e53dc938946307f633ac66481051552348465c8ce51a05154e9678b5101020fdc20543df87520e7c1df8c6d07be30ec018845b09fa316c20dcc690836302227ec41d0f9e4d1a1efc39f187e0e7c604839f077e113c1ef8c6118da154c08d8c510cea13f43e287c920b6208420e8627186e316a27ec39f077e00cc2278c6918da0ea49a38c5b0837548462b43df80660e7c63683bf0886106a1d4c3bf089e0f7c1df8d950aa60e7c62e8cbb006613f41d487cd0ef6077227ecbc31b1a0f6c6bc84a7260a152c89a8c9103921de43ab84fd028e539227ec4fd184d2f0e019841a89fb0f6c9678d7887bf0efc6ca8d8f07be0f8c27587ff0f924d3c65d439f873e0efc6ca8cbb089e00b42a983e723e60ea21cfc3bf19ba00b41f39175073e319a1f4c50f1a2e2eaa1cfcce9077e33742a983e7189a0e7c1f484fd191a00b42a983e707521f343bd8c4d184a357c01b9463196e198e10388a889fb14442538cab17520fcc22f8c8887d300b42a983e707521f243ff83e90f9a1dec8498cc0873f0efc66e8ce9005a154c1f383a90f921ffc1f487cd0ef6072466083bf19ba33a45e186b50aa60f9c626839f016a34421cfc6e70a22062c0c886dd0a1e129c6558ba9177a148c27e840913fe2efc4bb839f14e202d43738aab23c6198a5e1c02d0aa60f9c1d487cd0ef607243e487ff07d214442878d251982129c5d48bc309f62ef2692c02d0aa60f9c1d487cd0ef607246268cb69a2f14542898ba71ace2e6a5eccbb1084a2eea2aac5150a1e2f642128bd28837155420d4ce9889e0efa633c0b51a2d112e289850f17690f7e22583be80bb017428a851107be535c6334cdd877e15642278c4d1b5e361c666cd732a4230d21f4c3e909d532ae28a85110a262e745cf8425173531c605a8d1298cf144428783df29b131361ee83c10f9e324a61bc5fb0395302e39293208fc70a44a7647d78af248f23ead36b14ca09d456443bf877e36d229cc40b079e148c60344378a721f546e643bf877e333220ec3db29b50efe61b83bf18e20f9c3eb43bf806a365c00e83bf1b1601a496787d707c636ac6fc84370e66368422c84450ee21f8c20e47d7816a34921dfc0350a2a14442cc83db077e1f5c3bd88a9040e518c6bb4bc5a97a555c47094f30abe33a43364aa794822a9c53d936518cd2a9e27984ab19aa2a9a578c7d90fde0fc437084a2915f443c91e81c50e4a533c5e294488cc7143c36e85150dce2d945ae94ef16ce062c0c8895f073e296c28a8b5d0a222d8c2898b610a1e2d944578081038a0414003830f2b62203402a8053004a49d409e83c50cc52bbe1488aed810a0e22575c083210d2ba61f38f208bc304e40de81050fca32c41fd85e095cf01648164681a166150c859868119552b8630982be95a702d47bc49cb837a00748a592e281a700bc069908c82bf00746ce8237139502061b5817b037a02040af824f158700d40b1895282bf0c3c0af4ab5a63a092240bc7290be1057e0de8ec7037a05ec040815f1586048c0cf8817006a5a8240bc08102be05ec0de8ac3024603fc00e89a30049057e00e8009002604040af9086810300740408ab50012004c40b4ab582f606f46a18081156a0074561812327ee03fc01a808300492b0e00e80e5022219ca55ac1bd003a069c01f80972ecd02060de817b023602040d0803f185e05f2040c17b022a046ca6281bd1a86533cafa91a91a3e04cc09c808107e6226c3be88530a7a152c9548c590c9a3374a988a511d212aa600e805500a619ca528c161048d02060bd811502360ba4a6281bd0a521bc43828d43299e57d40e38147080e294402a80350b26043c5548e5d08d63a0c2c98ef516be2eb44b991dd257a022c0404aa982f6046c08a94c5037a350c29486f1080e294401a805f0301294600e83fb008a19ca519c0b51be9272e7c881ac926736ec499417b81ce540c080910b037a0dac528817a926702d46f648f7892e2da2412c0e7024a0dac3f580350711141e5af848b16c1066e4f584fd16c9055e0ab831302ae30040cd85071049228ea26865b2d75141e28396d9158628cc0ab82eb11462aa4a3d94a0904b066c56188f715e21c3449981b70a0e5b645198157003a0e4c3dd87bf0f721e0c3a68833042239e40ef8ae129424f0c412861d0c6222043498ab5139623ec0de80e706d656c4aeb4ab58e1a055c1a586bd098a1384a678aea904b)) (q (ReplayFast.packedGroup 6 0x143c6bf8c8d034a053427687ff0f924d3c65b402d831e0efc27884ef098a0394119818b07ba02d4016845118fd00b611983dd016a063c275802d01c6187437386e30a2a13f45cd8bb10bc610245d6418b831e0efc27884ef01ca070427584c50466038c30e86e30a2a062c0c886dd191a06946c383e7016a27ec5cd8bb10296102435e822f1b3221521e8c47d02450efe1198539073f063c27586e70a2a14440c581910dba02d45cf8409177e45f44bb41a581ca1144646418f831e0e7c22a8232831f1454287818f1742144c5da88d307a20efc262839f09d6038c30e86e30dba0f6421683f9075611348f28b43034a13d45e483490d7a212c3d286eb0452192c31b854f226616a20d2c0e309d60e7c1df85130a1e063c5da842d0a2a2e841fc844d07b22eac2868eb711061a7c22581a4889b117425484771d6e1c0a216c50f031e0efc1cf84eb01c610b422e84a917563adc06c850f0a262ed4381844b8cbe5ab2216c18f08990f66287818f0a2a2e841df84eb094e0fcc226418f873e13ac11983dd07ce063c1ec43d18a1e0e7c500823307ce0f741cf850f0a2a28340c784ea877f0e7c28783d1077e13cc50043d18a1e13cc4bc43bf846601f405a83d1046601f41df43d98a2a143c5068ba100fa26121e8c14d1a350efe05a80e518fd0ea6119814d1ad10e7e07295c707a213ac1df813909ee15641d480b5073e34321d4c4eb075208ca1dfc4eb046614442878bbd07530f741f3818f8ff6361a072c3a907b2038c225860d08c6449421683bf075213ac28a850f17422eac25d80e52332067c0c7860d224a1bec9d9418f834214542878ba1080e11dc25b871b2d5903961df850f085a0ea425d91b51686118c5d580cf01c61874371818f03161b745e4847f01c6112c3068463224a03041df85150a1e2e84469842d0272039225dc0e308961834231912501820efc28a850f1742234c21684ab09761434072cbcb01ca49d225dc0e30d96093a225c463085a0efc1d480cf01c6143c2258bab097612f436084c3033e143cac096ac897b033c1d483bf085a143c2318bab097614545d0844b09d6181428686a70bc112ee8f2850f1686038c30e86e3031e062c36e87972a322f2423fc73f1401118e21683bf0752038c289850f08c611841f284bb097a1bd40cf928b176910b61df83a901c61444287842d08c60f945de40b98f2a02e2216c5110a1e0efc5f183a517790efe11985150a2202041df842d1306541c505442d81c60ea423f83bf003a0714216860d224a0304082887923da59d415c8c45246203243b28d19049910b607183a908fe0efc0e280cf0a5213c4331842d020a21e4297864d212e3112294d1e501021e5c25d85350dea443a23fc46308c214ac68243bf875213ac0718409077e14a4231846107ca11fa294c3bf075214a404081c501c647b43c285c70f9e030443748798cbe22ba437c1051b4a007415b80eb1afa327c1d6813c8f9f0074297910f075a1bd4075967e8f0b033c071861d0dc6063c0c586dd0a264c945d394fb177647945a092b08a530ea41ecc53904650efe04081c5075208cc0719171077e534c88786ef0a52118c1ec853987ba0f9c6c343d98a220f645d4447f8a2646d425d81970dda21e45db43e584660f741f28d7e875313ac3e784f3075211fc3c283f30a26214ca67952f174d14d6071861d0dc614540c7818b0dba144c5e88a0917b61cfc5a5447f8f9e13cc28a850f174213ac1f983f70f9e13cc071847f22e212d41e4850f11a6112c071923d128a3a1c2af8e1688ff13ac1f987cf09e61136297844a87531f3c27984eb01c614442878461075214d4226853907e611fc24086f5033e12fc5de453989d61f3c27980e308c20ea429a8539089b1454288886f07e62e7c0cbc1970dde1132437c47f10de120229ac6e70a26112c0e380b5176e2ecc5b092c510f21bb483f853490f3071c2898b61016a1b9c8ca8535a9f60f3455543a98f9e13cc289850f0a6a2ed439483a88a6b1f3c27984eb0a2a144429a84090e52065c5cf4535803a038c23087cf09e613ac28a85110a1e2e845de83f30792192c29a43a989d608cc28a8513081246541d447fd8a2a1444289850f17ea10245eb47cf89d6038c231922f0f0a0fcc3e787fd04660f9c2758d17087a35923fec4eb0f0a1fee1f98d728f9f038c231855909d61e141f980e3245e14ba3c2c0e30b6e0ae412643d1881613aa1e7c3d1079e1494291851d180d1cfe1a492b08cc714542898bd1074a2e722acc5130a1e2ed41d28bdc8a7314542878ba089e708cc1f383e51b4d13ae1198d9507ce31c202eccc100ba32da22ac5110a1e2ef450e807d133d1136376873e883b157c2f7888111b6164220dd14104910f861f980450a710f6624b8bc0877f14442898a1b176601f44ca43a994122e7403e8980838313cc09c81c102f90e7e1fd8bca846700741198c3b18ba315c6348c09006e548408d8111022e01149389463073e316c1fd82190ee20f146258c430f0a329c623439f98ae518c3318c3e8173181c05c8878846708cc62d841b18b908ce018823308760e7a119cc69006208cc632844d1812315c62e952118b60e7e27e8c6c846711440188c0918ae3174b9f85150a1e31b427e8c5b07c20fcc2ba8bd3079e148c38140e3877e113c1cf801d04660f646d38c2d0752) (q (ReplayFast.packedGroup 6 0xc9c1b88369049e0214066862f026658dc44288bd22b503361b8824f010a011c0ba8388808f011c08386c10d8e140427c8023064e0dc400e8369049e561c042817502c6042c071816f0a761514898888529524e747c882ab0cce03320b7c10706e2093c0b18175010a091cac38047003a3e44654816f047207046ce416f86e20da40718023064e57f444240e386e2091c02381070d821404011832706d246a40bf80e302de00f4b1b973282df19ec31640e382fe0dc4ac3801d049e0214083816302de0c9c085822111620094123854301c609020bfc327021608840838371049e05d40428247008e1b04363850109f2007411c817f0a7615142ec8c55055651cc0c8417f820e042c0238371048e08e4ac3801d049e02140b1816f116200940ba817f034e070674282cc82ff0074458802504de2bdc46c95768217041c1b8824f02de058c04282472b0e011c36086c700460c9c76d804b02fe09946a4810a82ff0804ae982dd060a00f2099c371049e02140118133003a5a7c7c895e9038219ca099c0832dda34e2083c32706e218bcb1b8023008e0da48d486350c7a191c32482b72bd2041cacd9732820f0dc41278085008e0adc89b95e9048e191c31a83270c5e58dc011801d06d2414c339888504725ca2011c371049e0dc4123801d06e206f4073914b010a3e440d28327008e008c2a1854b0b4a168411c85a7238604cc28086c702c632a4381817f004a041c3358327034a07443088f8e83f33ac41ed8eba83a30dc40de80e72296011c00e87d10556421a0bfc03f1be904ce8e183710a860c9c455801d037a039c8a58f91008e051caf4817f0ce604cc0e8863920a63bbc3c880010eaa1ddc0fc807f14da484c79a41f98086418c0ff41d186e2221a0e0c0431395008e00e8371037a039c8a580851f22011c31a86470a9e070431795e902fe22f401186732d5207e48ad41c1803a011c31a86470a9e0c9c36386c1163a3e3a0d2c63d008f0564023417d837a05f483a81a1155244f20c8c8a72b3a1cf2085c26503a1039677b9484808f1db4042804706de0c9c83b404786de039c16090b1046205bc2808163008e0da48d486af028e321c1af83270106091c9a1810b032257e4350887d244607f4072419186de011c07382c1216246a4123832701060d7c118801d1f2232a40fe807f2e19039600e823924ee153c207857b01ca21ac0878dca8217152c9d082a102be4c7a072cf0f1d6633ec7d1404786de0074072810b05fa0b0c031836f02ea41343d5804721a1042e01a919081cb00740728085020619ca072c36f0012004c0858ca90f560bf4161969f21a1038e14e93968173157c4d8854e80c358c4a04402d805a0644608402d8322306405c8191005a307c0308c310ada038c2af8c2708a2145428885130a1e083c3a981d701aa32f460e87710ef230ac002938720b61fb42cb849b078e19bc61280e52ae603d2016c061032230c42b680e30abe309c05c8451006200b43418591040e30d443384fd07be3094304960f07710646030802d034a01a497c81911b2506960c880b908a200c46c184fd1b5d064603080450172114401881911a26182468884fd1a410646016803500c2011405c80cf28c653dc08281e5037a33dc10d94ed04320b9c9389277040e00742b680e30abe1144288850f133657740c8875303524fac6aa92cf0486537494385ef0e0658f42f585b5195a29343538d3517fa28720c8c061017211440188cbb1992182427e8cb680c334340c88d41184200b46b6942f19b6007401a80b908a208340d280531966157411592ed0ee202b482d8025229a019c03041a583223084016801d006a02e406794032dc50646610802d1ada50bc071855f1ac2007401a80b908a2033c10d8683023a34744a99773297a164c68695150bda57dc20e86292a261ff2030ccf500c2357a0c5d08727d503260b988e110a102e601680e3017218340c58461224a06440e281a5005a00e40718461038a1834892801d0182009415b90c90cca011406441a580c601943f24191805a038c00e80c1007206940c881670572070401295850059070666a802c834b00b4071801d018245c401c806324ea00942aa8049089237e46b44191805a00e40c8806502b6021a0c8c0e308c218343f29124831730346448c91017200b42878035008a518c64e856d2a4249c4a7b821b285e524463a8c8d24ee53b463c8c7f19ee266c2ef8ddf194102e605c8c95087a062c64e8c911912548463a8c8d006613f4650418b81723032072c55f0ada162a05cc18b0172039461840b9805a038c072819100d2019c6128c1500c20ac43e980b918390646610856d003a00b4b4991d9031f013400a803902b6059c64f418b805a359461580451b5216f2072c291005901769ba807e805b00b4275805d031e1494072823307720f846448451032213bc0c583e8832300b4275805d031e14941dc83e104660e7c0c5c3e71ae5017601680e509d6017464e8c892a42303202ec23303160f9c0c784eb00ba10240c8405d80ba039428a8b9b1956119a0c8c18f005a13ac20683f310a608cc0c583e7031e03942898bb303820ea44fe418b9b5e00b466684ea80bb03940c5402d81ca00b402e818b88a2112464c405d846600b41f2818b0782416c3e280e5269e017463a418b805a0f9407282330a22) (ReplayFast.packedGroup 6 0x3541f983ad2af254d401240d5816600742bf83b5031e231a059c16b016638cc06a423f881655e206ad6f5049102ce2c2801d0492169c2ce40058b0a15fc00280b3047e05acb65886d050e03542f7927705ca127c12442e5847e0b1e0778074847f0c3c11f40d581660354002840b2ada3d6a143c0b3000a17b4b65423f847e02cc00285850afe5b2c43685ef0bda30cc20d423f816600142c2857f00ea5b2c4368125020a17bc2f683b1049102ce00285850b1215fc00e8287016601d411f8d55019a0c3c092821903524b3c1738243217e4a1c2f7963d19de2934b2e40cd861e033211fc0b300ea04140de80e703c907e68a083f714a102ce9dd801d04360a4401a8aeb0522086410d8585050e0354002857f003a06a49f592cf048642fc2f7840b18663f742a7965529ee1bd43b390f105ce02cc362832b1e69035600285850afe081c00e87292b4a08fc14385f529de1494172843b213e13bc66a8d5521aa1e641af830f27761afc077919f043230cc0fc8a4d08720b1c3a980d486bf08fc39482e5213e569414385f50a4a001a172c23f0e52161414385f529de5694292857f00ea001c00e816302f205d455a9189010a020c5a38ca9195a55246cf9157154d08fe00294ef0fe10016187800483fb53bcb9e41e98566561a059c01d0bd61c0c8998508800b0da42c4958b0b0a02cc9e381e92e7607a42c480b30b721ca4ac593c728ae0014066858506d215fc0fe823f05860afc12185a9270d08fead19769156907a62c480b30b721ca4ac593c7000a03341b481e908d207f69a5850c83d3162405985b90e52562c9e38005019a0da42c2857f03fa07a428681791a7907a603481e883fb16e4394958b278e515c00e86050c6e153cb8981e9803a049417293ea81671624ac5801d0bde07a44d88689016507a62c4958b003a1a2400285ef019a1624ac58ae1016503360b5829101e902ce1b4800503d202cc2f785850b12562c2bf8207003a177c2a781fd19aa355406685a922661d9c284850b29de149421d8799047e03d4148919f054a0b1c06a87531d563b6475284331da903567db80d51d7d0b1e79584311dfe3c5416386070eb24b7c76c423f84320ea20fec01d03f907a600e81e903fb05d40428aea83d31624ac585ef016607a400e857f0b0a278c2a78d55019a16a48998f4b226a53b428440cd99aa019c12185a5047232e46fc8703043a033410241e9803a1a22059c8cd0aa60492002c1fd049e09241b485892b1616142bf8207003a507ca0d850d0a12127411f85b908160fac077843b1866153c8a08597078621c471b84590ea632f43b88777000a02cc82d87a3078e0d7c22e867103d215321afc469055e3ef211fc01d0afe16141b485092266143437785ef217a568c1df914102d618dc657861a83fb0da41e084ef0876093c1aa941b0b121ca42dc852529de09242db958b0b0a15fc10381fd078621c407a823f055e0ae422e8e370ea632f40598e8f07ce398211fc3c3087600742a6964f0cea07643bb88210c4e17ec2a785a5047208fc381809f18e6051446a835f03590f0612783552836507c1b485890e5216e429294ef0492562c2c2857f003a182c28581fd226601d407a8c550a360b9c11c823f013e21f415f80532d250efe00e83be86d30c3c1b443a982d604921b4c3a902d603d41488369075205ac07a85892b1616142bf903d1d0617bca9083c108ca278c20d43c1a07a17bc2c4958b0b0a007403a83c10a9618521e0ce830b0a15fc20d43a98b0a15fc00e83a908d60f042a78125043201d408282e7024606f41ec8d550bb90f66ab48e828783152c235801d0b0a01d465f86192cb90ea61d4821902490ea61b4801d01ea00d41d4806703150ea61b480f5006a16142bf801d048e0dac66a8d55259e584c1e094ed07510f061d283a70b12562c2c2857f040e00742ef8edf1e6a0cec45485ef0ea61de405c87570b52000489990f117fa0abc7e48c051f7d0da62c4836904910a1e2c486f10bda173c14343bf8d7e56b21dcc03f02c10ec6a908a4b22810ea66738074873f086c05a82072b322462143c5b90bea4f4c85f426d819617720fec16b043216242c294b1024905ae07785890b0a52c410c915f220a05ac2bf801d00ea20345e5824f049210040fe820519b2004c00a852f247a1674199941f0dde1bec2d3865514f507f6156884282e70714a92416b82d633540b591d90b121614a588219003a018c033806904da5c64143416b807216242c294b1003a05cc0b3815b174607f436b8083248a091c060959302d608e436841fd82ea57d42c481fc86df102c9a8850486d315fc2af8e57207a3a0cac585ef136245021afc47b19950cae103843b10ce086c14882bb06d600d496797210c0207e435387530a123dca193d43528810c16b5a8be085bb5c5413f9280859b0cac442423396fe12645c142318abe236c2c74201a25e0802117caa9243d08ae16f857704060054526420d87f20ec20fec0e917c1074600e9002838300748204193856e087a0c8d139226e57a4554402d805a417a0bfc02d24cd05be0168768826700b40c9410b805a1cd2083c02d1029038e016876e819b517c10e40478c6a191c6bd4023803a0da48d48371064e008c02380cd0ace087c67f824f2b0e091c09980b51f2214046548265074a5142066c1bd0046)))) (q (q (ReplayFast.packedGroup 6 0x587a1dfc34b11cd0ee6492896d05d6252a1d8ce3907ce3baa1d7cd1904910e7e7658dc3076238d476283af073e0f6c2a98ec287630f9c1cf43af9d923b2c1f1839e87530b54adb41f3803a14ec2a181f2873f02d47564369800a10721afc1a109710c7e85e80b485cb1b043638702858f07c435b4287800a088a0b7d25502dd09c600285f2844b0abc4d441e983d227f4248822483d3089416381e913d508961128313140908feb209112844b28141128c0113d508961128a05091a09c44fe4225940a28040fcc1f9278a27aa0fcc2e5047e26d4143831f13f208940fc431f85ca4c24a2442e5847e26d448294ef13f24f144f58e790e8a41543ec87bd05ca0896175822485cb24140db8091016a0e4c36d83f0847f1c9405a831b05ca27ac138823f29de2b9400286f512f63e3a11fc31b05ca27ac13881c5063e281c8f6832b107608fa195c40d28910c7e17289eb063e0f3437f823e863f0b944f58a030e2e50fc4ec831b04e227f432b8905036e0de4a6784c50e4a02d41c887b70f7220cc18f80e30d7a17142e1861d139227e4a5d868b013a161c32d88a6863f241417289eb036e280c38b80b507221ef441382ff8dc217a2172c1c5255d0b1e185839d058d07a60f482c789322802138c385016a0074082865f11da534c14387230d1620d430690c3000a58fc2c185cb10be428c055870304e207148998a01144646820f4c905058e53bc4fc81e905d20bb4b3789d8858f0b1ca76849701de27ea163ca03038a1c4c4828105016a0ba472a87bb0f7e1ef442087b5104e0b1c2e394772a4e1b9437085e50cee272424b809d13f61f941f6950b0256281c4ff86b30946105418794bf04dd0b1e4828a0305d239543de8827016a22244fc428794060b1c143823e858f0c4c50082e5101e1f0448282c713f221eca69887f070a1c5c05a947d079a21ec9e190f523aa2722172c9051402197c8b0849313f647dc9618a22858f02d404890c6850f512420694cf0e4a0714a6988ed0bb6330c7a4423f920a280c89689c883f3280c4828e550f7e1d340fc87f7139107e64828a031caa1eec3cf872513fa176c04e81f90e0652144ec80fb29950896a5389d883f327f42458d5313f507a60db80b5012223a486e86db0e8a1f641f841e581de59aa0ebc1950eb5063e00e83250ada16720c5c7d52aaa24820b6c20f03ad05ae05f90508157007408290c9221e048c02294030155059e2ed932727c608920b0cdbb0169056e436859f2d9504de26e8a928083335402083b8801b0034002861706220032084cdd5005e371a066c40b0097500c04093ea801b0c4c0068723003a1524b3885830bda012c7ee93b5063e033407a80350522062a066c0b318de168c1fb91410cc24194b4740b3880e3fb451c404b803a0c4cb38840b0bda160c4038549009602cc545841d2266020420585ed19aa142c1478d4301ea066483291c681670074b3887232582198405985b721aa559c8cd92cf01e9012e189800d0e46190c94485ed0096102c95f92c11aaa228c99080b3118e522a025c01d1fba012c07a803519fa4faa025cfdd2dd2190c391816d0d161ce4025866117ed02ee1aa829f058102ce2c1801d0cb64564330867d1ff208f4423409783ea56aa024c6612d1d003600682910072025c00285ed009202cc0f480868167025c006857d003a059c0ad818f168e0fec05d96d2812f1c8c00680970d0e0adc41a4097803a19740b5818f19a9013652682c080931c8c07a8097009e1bd4635400d8092355400a800d06d64a2497380cd16b60422024c0490e4605ac02680b30d0e0ad441a40b380920014147938a809b0124391816b2862007402680050c460a3c04b80b3149a1a0c160404d8e460124a1885f08093013466a804919521c8c0b08045009e03d48ca82ff003a01dc06c840b2bc20ebc0f282c1149a04dc4c68d85218615820f2c0f50e461a0cb2641cb803a400c78e40cd8e46033400e80050b061a0c33c94632006025a0b5c6f50cbe33b2074c57d15160922066c9b10c1a173c4c340b38cc20bfc04bc583000a1c8c07a868b168a5cba03ac03f080d00160028585003a025c4798729038a17b489d80b500ea041465681e50a9602cc91e852f0dea44d406081cb095616a468c87651bd902ce0b5857f28ea0c3c07a4075800a025c05a808129de4b242c4807507020fb40598bb916d225f45028ba517822f3c04888c4816702d4248897516c22e744fe8bbb036e43748d5919c812f00142c48097013748a424684991771025e00280b5012e4b242c4810503ca06bc0cc81bd01360e7c10d821905ce17e40d48343016657ac24c91a715ba25f43df808f1b3102ce5b28b1905da2f1a04dd3bb000a02d404b92c9277a16245f08005073e086c10c82e72eba125c2498bc6812f0b1c04d80b30016004c3cc8097020a00740b580cd061e03d408b83c5049102ce04d801d0166443cabc840b075a5a4a06ac117078902ce2bf85890b0a026c06a847702d6007405987990156173c10e81191be217bc1fd8d6b0fc9035623b8105003a109c212845f01c203a458583ad1446102c7ce409b820a026c11f84848167014c97d409b816600742e78407034e025c04d848101560c3c8af40b38b0a15fc00e80b3007201a47a880d52a2a4aac2a59579118e07e420540d5816601a400e80391ea2) (ReplayFast.packedGroup 6 0x2ea2254c4110061129e451955687f30fe407a449f8b421694342449b87ca1ac223fc913149e0a1452b447d800a089a007c009001e002cb49441b8b4e0c7a19cd5731c2d0bae4428227043a15bc102423d803a5dcca018764846351240a2c01708fa05120aec15d19a63c4a0aeccd31c7a3c344508860828b0c4c00b96eb2806051432093c9288a08c4ad7815c8463005ca269773028a0074b75863d0462500c08b88d504920ce435684b108fd051618980172dd6500cbb9801d0e72590ca4288cf028a045c46a81a102bb09bc35841458626590c39c94852ee60afc1618a4d065e092200bc3130492160c002841b244e005cbb9857d1516228c2ee4017800a00dc08d811700ae22c400b88a301ce05140ae420b847a0cf20aec0570086528499582bd02864fb4126414586aa3004002803728c6046c00b88a32ee60444a47811725ba447c2c1801d0e46358ca0180e700ae22c40a29351008605741a19643294204ac067866f0416521c26284af15020924175836f90e22b4a175c229171a21b40f485d502a61d743af87a50f724a6428382eb233a2c7a105d11f0a1a102c9068a13117105762cb96bb0d5e453c1ac814523da12bc1b78d27217a5c2c7948e4b041646e47b14017800a00dc02b81171162046c2c1857d0e4619e424d854b190231bcb2a801702ba1eca24dc01d2769120e019970289030c4c695447fa99e104a23ec725082511ee391854080e349d4012807120c111b6036969288c717442e685cf2d924fba230c0b51bd501c603881ac88ab40f405a44538e06444c545868a889b017ca3d444b90164ae21d1c00507450e6e378839a888f16dc2d38cb0887b02d47c44439816a00c2219d2ef114910c62af81cc85ef1bec308840680eb011403a41d5801620420a7c105015612120a5c12511c21fac01a908681af4d7cad740319e1e15746f88f9f086258e417b8fa31d6600c410d82ab056a3dc47c280b10efe3e341918e5280633c3c17b8fa31f3e157c6f884311d6600c4b1c84330eaa035c21f8001015a02c47cd8f71055e3e140a7814b1f3a394cab2803503aa49c47c644338eee22a4103841b1e010bde6f882f7040e3c3c2188eb31f1a0c8cb65932c85ef0bdc2188eb308a65d146f88f9f1f1a086c19196ca85ef3c3c2ad84311d6600bc2298f7d1f3e19d46f884332e8a552c17b87790eee3e343ab87ed104253dca72853308da0d2c471849a886710c47598f0f08a637c47cf8f010866538c3e64433a69e50bcb6544319f3e10c47cd843d08623e6c78784331efa10e47d185ff0ab619d43138df1106e00dc3bd88a91f1a081ca3144398862157c7c6856d1be253dca6981cc842f013c10b443188623e742248f0f1f4210c40df8f9c8867046c6f8443188623e8c787844f19a642fc46696ca88630304306922f0abe37c47c6803724e20074ba6442d80da0382213c5e521c25c2220ecd91112627c220dc043288a017c8e3440184860b0a1fcc011238d0fa62278f8283e3070483241eb97de2de400e82e905e24c44542810307d22fa40e283e503d620bc8a88e4d0df60a5c10e805500a6456c01287c7148209220f5c103003a07ac0f88ce32d260fbe52083ae87d34c445f78b7902060bc454282e9131e06dc38983e917be4d8c335975505ce2d340ab945503be0864047921f142a0d1409683dd11ea1edc370817e87d3123c5f7419789de065a1f2c5430a7a07321f0c10524390f7e114904e87bb09e4a3e43d991b607321e3c20100fd0ee67cf8ae7016904de36a8a71026e2a6216ccf431d3e3d0479184471e75030e16182c101860b6415242dfabbe2a7c2718a8285332a9454e8a69270629da147d1e508ee42720fad60904dd0796ac493cd077107362c880050b15017e2e8801105b6001408d95f3023a07340f29051004e00d412482a705fa017ca5a92771c66593c1c181f51e2a39047988f2f1d023a720fad08d19a61de43ab85b70fbe38dc7dc80b125e107960029772839b00142e88a8102d700d41274011839a1c7439485ef0dde001413585d1003a5b7c2b7957b051e4a348ef801103ca05acad7918723aa07d401a824f055e0a6421d82df29ee5be404d42dfa7565b2cb6a42998bbe108c23693ab09065b2ca118ae317b22cfc464958f03d248545d5428f800a0734377872b051e5b7c2b7957b0e3a1ca413585d1148e5b84ab3873b243e36440928229046a48f44eb80cf01de291424a848909b62d4c9358bf8851f07342f7828f2dc2381a147c1cd0bde07940fa8035284e02d47be41f58ba20014540416b806e05aa0f2c5d1251a0fba0e6c0050ba20a3c0e6803715010736002828f03ca09ac00e95f722be17e48c382370ade55ec09381c5039a5a4c46f804f03ea189470141cd8abe0732147c1e5057e001413585d10abe4554ad7826e83cb00142e881e52dc20a3c00a94b501e90a3e30986ff054907962e886130d220014135801d251a0a64540828f020652f4bb98037024606640e28829230e5b1c16f80b90e060cdca0f86ad078e47dc0f243c797c248f49d59521284621b4b31429981ea001413585d122aa157c14c95b917fe0f1c1278039216d0f1e121881287870de41ba8377161109ae189826a87831dcc101426b9cfa15f4002826b0cc25aec5459187216a200414a426b9cfa160c2be80050ba209ac54587390472)) (q (ReplayFast.packedGroup 6 0x47641238dc107ca1c740b6855f10c65abcbb4931f1fda49dc10b82c082db0f941ec94b10d4249dc98f4149803a19f431140d5893e0f92017c6a30d4e149a015c8cf1a15000e7d98f4d00063a5c015903b003a00bc818964f03b61dc43bc900d20b61f2c022810f24e20fec304821b07d640842a68c9322de54f47b780cb806e044406a402fa0763d34103820f04123fc47b4947b119e1ec402f935a8007000c087900c8007000c10d903a8007000ca17903a80070a443998f4d005e3fc40b687790eae10fc81a87770f463da4065866f29420524001861904d9032e3998f4d005e3fc40b687790eae10fc81a821f000a55ac16182bf2b2a0d5412180cb054a4984173957087af4a941c6c68d01290c1e5f384cc85bf1a5c1c642d1a52e5b0c1eb42c7836201f41a0428b800a562c35240b785e223941c986e5016d04de0b9802302e604dc04082de826f131409b864321b505ce168828b1f5a13140b989c309a20b1a0b9c2d1051613a4269817315310b461459033136e13a4544417385163eb42628173093a0b1e16882c682e70a2c2748fad093a05cc26282d1a99e124404a428b86da0b441458307098a13944438a82860f0a2c4de82d1898a44fa145c4c52d1a4f941458137826e0252145c69f0d9904de168866f09322cc409b967d2d0247dc54f86ef015d04de168866f166213141458023026d0b4626294cf07da020404a849105a20c1c26984d113850c1e0408a7909aa07a2168c173058e13a4538819714dd0b1e4dc8197137505ce54c81971521052e882915f02e504d6073912a810702040de80e702962e440418a65061e539c2488b7e81070b1c103808105a200c40c585d1003a04d404180851f22039c540950285a304d404282070102052c0de80d908160c1c4a9805726ea01d4168889a860f007409a8083010a3e4492d42c781020b1c5c7414b8102052c5c7819b14ca0b1e7d884ea83370dac073831b02e306f4116414b826a0034183413586d6039cb0181350296020417e8b1305d2039c0c082c70a0205c40de92dd1722503c5c98147033645a459b960302722e1c34c953309f20b046578c5e89f3194c262861d0cee20f441f879d106603e435d85b11c86034c71b42c781021ecc18984f8852f0224683972284b70d5414b8d0904b60b1c01c813f2a722fb21f0c4e926360d2c92741e1922a078449642d187ca01fa145c13907c103e614580f905a1146e39d90048a271cec03f412181ce06f409089cb010a05c2287c1450b2513f64b88a0f040913ee205900489f341bc7b044e3815a4bb226dc7192da10ef61de968683f302040fc422b8dde08aa117c30f045d132600496c488530c443a1411f8202047a0e7c009039d0be632e8d28818b031417c420b8d52082a106c57104190086010842883e70c0c0f94479837213221b9c8e106e511762af866c88975bec711442f852e0b821b2cc770c990be623c96212921069ea7694c708ba4ccc217898a81e34614b299276812b03c454e93c514ee02540d382f884ef16bc27192051281069e07883ed1539025604a80f1153a020427e409581e22a7404a8081138102564928a69028e09dc552834b14ee5c9c1b285d10896136c04a8099034e0224386892501e22a74446850f01c2450c174946a89b7475483283df14b1112e27481472e4e1c3474c89e709f10d9613b8aa514ee051cb938a6906961c34b4c427794ee03c454e827709f60be61d28a8684ef03c4ad28a9c81e303c44e082f914b204b413b8aa506921c2c225892485f329dc17c8a3b04ee2a9407889c1124a22fc0478aa1252257dc16e42f984ee2a9438580f11382482c534834b124a3b8c53b427781e2270428f8513164e0be41ae892504ee0d948718a972afe202482a970914ed0d962898aa1124a03c4b9589c084ef09dca4042f994ee03c44e082f9150e136c52c8513154206d487488050ebe5c9c68a916514d10be652c8a770a262a8428d8a69124a03c44e088bf09be28ec8d8880329a21fbc17c8365152e43ac8f583bb14fe15cc93b451b81e22704096851f0a262c9c1a28a7709be35bc85480cf05d20db4aa0451381e2270449295f714d21c6428991830c92218a28ac12f0125144e52c83450a250ef633483bc8a2704b4225c09314ed0d9634f84f506c90a6622587ac81e35654534851300462a9414c8a3b01e24d3453b4299ab2a29a40dd851305322a840118aa50b8a179c53b451385325654a40451189ba451a14cc299104908b64d1814a81e322341a195d1045a480c14e80992da603c2165c70b05950a669b0892500462a9453b851f05d229a414c93d90686574416e822d046a1744aa8829d010a5c7a287ca87074a02d227ecaa513822a845348925185229da27cca5929aa2a5a267c6310c82229a266c4cd14222862255c1e90956133c5d844f39f4e13b6206803085370db414d93d71bba19a446e44eb882600c225ec39d2bee104a1ebc3d714250f3e1f983cf08150d062d78d3680c74b3cb6b820700c6086c1a080b519ae24621a0c21b06823dec1ed8f8086834fac10c92bb04360014032801d074a3f8c1a08413081a14941ce87e319165144ab88fdd0b0e4e446bd4063a7d601940318d1f1fde016405a8f7e88a311441cf44bb88ba18e21b4c5ed06d112e60029636896f06dc13d44b18b8a45ea255c4e709aa) (q (ReplayFast.packedGroup 6 0x1be056801d038a036c10c821b00aa014c12480d301ae0fac93b806f007a1bc42b493ff02b64bac1fa83fd078a0444a11815c81af103427683fb016901be06983e5015a036c1248219038a49dc358807300d601bc06b40d3815a036c124821b038a020400e87250b0e16040af84531516196c8a0941f01a5057e2c082490b425afa06dc2310b25035e20387e529ed034e9608f0318160074a4380db081a101c0d095af01ae47f2056d595045a00d4209822f0abe00c405682190436161c0699717010e4aec89440d385221002056c413006208bc29e8551045a00d40c29463110a49cc14890c127f60cec71496d7028e2ad40de816302be02b4069422f845a50bc2098031045a00d4117828b0522091c02080572e2e021c96792bb1336124c2469451132e100c3218d532b190a2e1178413006255ac7f49128845f104c018822d006a08bc02b8885279257ca117c22d00ce086c9f5824315dd08b60c28413045a086485e82492bfe01cc2d392770d6108b62098185217a40f4117822c850f1434216959e845f53dcb758593280643fca69422d830a104c85e96eb28060f4c939953b2d95061605a84ea82ef0614546817709162a120c2c185038a08b432f8313029d08b604a8177092e2a120c2ca9b02ee124c5424177830a2a6c0bb8183893202520bbc1831546248c0c28a9b037229d409b82cb100a203c3af87c1045a26fc8e28a571802299c0bb919d152a5354442422d830a2a6c0c18aa314ea0c3453380e7037a23ec52b834727060ba41b5822c8307061454d829714ce1c64491818306860dc41ae8287137d060e0c28a9b052e299c38c828b045e248c0c1869f0d42008c54a8b7314ea14544df429786ce0c64117428b830a2a6c117863b0a0226fc27a8a95025e0a2c1b38318851726fc53a892314ce1c640498343190a2dca143ca57025a024c53a422f812a061424c8a9a830b061404083ed137e4f140bb8a9509de2a8c9e28177045e2a520bbc92314ea299c551834b028e04bc0bb8b350eba1e943f788b314fa02742ed918523aa08a4904422f94ea4f14533834b124608bc1438a5729aa22147c3428780fa06c4494422f924629d403e8a6706961c340d8835514ae04b48e2947f07c21d7430e82e90f4a47d414488de830b04dc53a4177910a299c53a870d026e53fa09dcbeb05e22a0a083ca6d05e22eba079c99112c60bc448d40a78276251c0798b230102276c0d88a4505d25d7403e81072622029c37f8b3306822ca41b681772c3613349f0417781e62c8c0839311128e02044ed81b12eba01f409d80a70dfe2ccc1a08b2906da06a2053c10726225d7407980a71645041e0798b230102276c4a3975d00fa05dc4a38157011e03cc5918729148a001409d8b1106f22dec329808113b606c400e82e90bee05645b686f91652172434980a30e0e1d3c083417781e62c8c3948a4502cf00148b5413b8276251c0798b23148a0a141d19310827703cc591808113b6251c522816702760014bae807d1cb104ee0b39311128e03cc591808113b606c4bae8c292e122ca43a29055219e1ef48d791ad093e0db49888947003a291435086ff26fa055c14380dd011e171412f82290275059e522894701e62c8c04089db003a0ba403b80a520aa1ef48ce8b2906da056498884d105224fac6aa82c3057601940338635223503ce079906f02ee149cbae40f3948a147c4a3801d05d2014c079836d02b24c440b381850e02303c6a4809d09520a1424c8b7a830b291400e80f302b24c444a381b902ae515404785c50152462c82a8b7b101213e20b3ca4501e6147c17486f10dee25241ec86f70de200740ac86f902ce176c208900482b3001485386a481e7251c522805500a6147c00e84db030a05642e887011f2216f4079836b045e414c262829681e7056459489db1092251c0dc86ff01e62ccc2428b4e82b329140c280050a3e136c4a382e902ae5084047967502b2276c447975c830b4c444a3851f20de0a142754177928e007452282e90516511c25889db262206148f081772c362ca41b68d4905850a2e4a381b9003a291402a84f9100a20243af905523fe02940518157050a0e1c044818d2622461c145823716523e4490c822f13b513e64a38a450e3206e41748521093210fc50b84df2eb912c600293e0830b251c0c28156850f251c0ab975d09f22c8c2938287030b4c44a2a871509620612293c947003a0ba403e944713b50a1e1748a45050e33640028e7689f35d744a38a450102276c03e80a7262200146df40a7928e02044ed807d0362055c0479329014e12c4387871716f513464a382850e2e01dc2688157096247fa268c01d05d2511c4ed8947148a177cb0d82272eba1bfc6148b2906da13366a4956b265505de07389db01be03ac4a38285128e147c522975d117e055c39e81770061127e893848585da2c3221fc01d0de50c9e1a584b684a7094c19395bc8847411455c827912b10feeaff8248867700c419d80b48133026420581db04d6091c1368235000a49dca588563058109b61278217ab0e23c204cc099000a0bf44454099aaf209ac2e882db003a4f9c02f8485042e0b542fc80991ce5085e9f3826b29621a4490780050ac655e42e882db090a076c16080ef0845076e2af85d104d652c42fc8099049e30bcb8d416da6ee102c011824f2b0e) (ReplayFast.packedGroup 6 0x1400680e504d6318c0a2817fa0ba03d2003c1c5000d04ce1ae923281a75a548598fea814356540698a1503222fc40998be909c205fc5f780a102ee07ac1778b7910d63532099c17f17de02840c88bf10e0e034c50a898f278a2de44358133069607cc2b2818d23ad07aeaca8b2502fe2fbc0c88bf10e0e02840698a1516f221ac09981eb13ce20e495b8b4c83d706445f8813301a628545bc834b014205dc0bf8bef05e221ac59282fd0e0e263c0d8807d03d62d341aa8f7683d746743dc88330f6e1e943df876306961a5c45b82df240e007c67890ad19e61e6c845413381a604cc50a419182fe02848b28b7910d62fbc0698a15014205dc17887870f7e1d344c79709016d05fe05b80d3142a05fc5f484df131e02840fc81b12e124154404852105961c6412e8bf082ff02840fc94cf098a06245f880b701a628544c7807d2e121d1c82a875f0f7a05fa0c4c31309fd05fe4c780d3142a06c4aad919d169a4f3c5bc413389d202da050c1eb01a628544c78191014204cc5ef88ed049a2fc41a5870d02fe1eb43df83dd02ae4c9c1148235240e2d320bfc24d17e2534c20a80d3142a202c3da878d17ca21e40698a1510922fa2099c133091a2fa2099c19101420ba41ba898f01a628540d8943f164a03ec0c48c4102fe04cc3df8261051609ee2c3885884c3064405082e9070a034c50a898f28aa467427f8bf082ff064405082e901a6285400e812b025a04bc5a68be5131a53548a9817e832309845f78191254109861c2898f063609840ab9455011e13fc2378bf084c3007413d85870b020a2c5f482610e360db431e957c85170c6c620873084f70c6c37e8b2503222f7c0698a152a8652745f881df25664c6a0c8c0d3142a0644a698415049a2fc4130923f17d221e45f2426197e2034c17a8a14849b0c6cb234191931e034c50a81b117de1c4c0c887bf101609340e28be90a42137c05b424d849a041400e830f01be049c1f780dc849b041464741918e260e144c780d3142a06c43c3931b071e51441268bf081a7263c0118bf106c62de40db870d010206445f484c50a42203c3e080d307260e3ca2883470dfe2d320c8c19106c62de20c8c08117d2039c1c280b704c22f94263802317e209ec435828b21520ba41b5819085170e140408be9016e008c5f8827b10d60d0c829427b81a64f62130c0e7037a04e4a7e425da2ca2de2126c78f2e6d088e03e83e083e701f405b4189831207aeaca8b78831306240c6898f011e055c0488bd524be2d3493b81df230a08a40f58a1503da176c3808089058a00741a281f305d202842679693057e19c4214828929a62fc41948bdf12021ea20f9c2d3109e504c5f8840317dd07ae069802306122fc45bc870d068e0b4c1c7417f931e4434aa18b7928a22fc40db81eb03e61c345a68393068e1efc3b18fd106d605fc50a41f383d6550c5f8835511f628541a58fd083d70ba406980a1142a550c5f8898f02ae023c1c29451036e366c8ce40a181a628541c282e917de07ac988871306ae040c4c7838502ae51440508bf103e64544217828904f507ce5f8919d0f6e433c3df8763011e077c12e822904460d540f9422397e246743df87632cda07ce5a6817fa38a02da050c08f036e0db41de8b4d068a04b4a3e87bf0f6e1d8c3a690cf0f4a02845ea81f303be097413082290dc209340bf8077246e131468a41f383e6472c1739151086a088c1b9828926024d448528be48143023c9e88229049a01dc050427b916e2d32117d2d10381034e1b582e901a508b636c82fe83f330044354041806a010402b41d5808a33b20b8c0e7037a047c93d80552231058e1ae885a82b3142ca6740b7816e0c3c0ea815902e202dc10380b502c6055c279975d1231058e0b1815902e2075404081e9175a2d7c4b981b7016a1714193827b10ca2ec41e6829b2eb907560ac8bad12e605c45af8163016e232c0e2831b03f20cacad893c3030a055c193840317610616380873d01ba03ac0ea803a82e3058c39691e3016d058e0c2815982b2340405b415982c602dc465815882c72ec40b181e9016a02dc9648b5f233a1efc40581710e9a25cc05b92c916be06dc00280b50bee43745cd417190922eaa0b1cbaf01025982083c50d05a237ca05bc1071756061405b8c0116be25cc536848d04d62e9c0ab88ed0fee4c0c42e94a1162d041e05b8a6d016a512460081f912e62d7c0d88107175a103473f871702ae49dc0ef9415294e50da083c0b718022d7c4b98a6d04d622540ab8b9b0996529c58b40b7816a2ebc05b8973006212645d5840917360244afb8b5f020e235a05bc0b702c64d745af416392e6061404081e9036202d45d78bad0e1e29b408388e518f617145cd815724ee077ca0a40b782e2058c05b41718e52598a05bcbaf016e2ec438f9660816f2eb45af810712e62ebc38980b5036e0e4c3de882714da1abc3978713006202dc2f285230d66164c7d44163816a00c49e28412817302e433f843080d701ac039840682bf0684912415da602441461140d7800a01ba069c0e702e102b630087e080df02b403780d3285e00741ce80d701024fac3f19403257653dc0ae8fdd0ad2174cb5f803c82bb0cacab840d7815a01bc0698291003a02040e287e32b5e56c4967919f29ee3e3420684070ad2174cb5f956b27fe1772069c0810ec1))))) (q (q (q (ReplayFast.packedGroup 6 0x17c441a973f2b163e3a034c409019a500c0348011028a126a034c08100d2102406680ab073a1ca496585f1106a4e948e583f503c9034e02a81c500a63122055c4090156001493880cd280605141f283d306dd02ae39485f12e7e3f4a034c1c5081251d461c857501550006138800101a6086a000c00100d205e42f9827128ae55e412795f11aea077426c40d3adae000607381790be6000409c8aed063d00060bc82c1028e01a42f982c30062515cabc8247016a07740698459039208243bc83830f621d5c0008ea681a74d24094825d02f23cf416c93231c5101a62f9817900d2034c09c831f024a00d41c4943a81a755e4a2b843902f217cc0ba8287048e034c0ee80d5263d0776728809881a705e4123823504e210e401885f302f201a4afb8b8d050e0e941d381752af2177c12396cd05820a7419a80d319aa1d8416f91f725ce375c8048e2503ba3fca16fc43902ea4ddc0bc94af067623cc28440d3874a0e9c0ba8179003a177cb6981bd11de22c428e80d3201238940ee8dd6850f05e4161806982f201a41274175865e54da034c06902ea00e40bc943a80d309742ef8f3d205222a43ba88191b9a403c03488f084bb10e41f18f4107c61314143417985be05e421c825d04e20102143c0310be609c48148137041238942268f6282f30ea412183b502f20a1c2ef8e251b9237a4466859b0066386c59643a9865e0ed216fc3a904920b7c01843b59bae05e61388178850f09c41438179843605e4b6b42878872389414385f3019e05e466a81250272039470a97590ada0ed4a77929a850f0f9c143432f84360cbc2f9831f1c4d0cbe10d8287065e0f9c712421b8be6001418f841b043600dca318f2920120cbe2278cd28437106c2f98005002e0f94aab97732806120c18f83a90bbe0a1c10d8e9f0e663bac6698b2d0876110c77485991dce558c76e421b8bbe10847a08f430436116c4188f23113e02c47828f17065e0902210c5df265a40c49968cd3194a2cb421d84452056166481395632029106e2f98005002e0f94a018483063e0a1c1f390bd074a40f4a9f83d321fe0f542e79465204a127401b842107610ea621c83a90be50fee48a91a112410ea600290bd207a09241fd83a9264652fc31f431f8062093c124813900220b7eb5c831e850f10bc16f85f3050e3a34722813908590b7e6de842f1d16177c72288a90eea20646e68e7b1d1200c4124805f083622d2143cdbd085e3a2c2ef84831c8a113c14381dd1cdd0a1e16f8e67050e0a9c72f4287885e187416f8e6702363a2471c88f3003a02c407288311cea42f481e836b008a0a1a16fc6751c8a10bc7448005002e10a404a41dd83ba0b7c3bb85370fd110be6de806f1d1110b67338429841e00c20e8c1d10be9053e17e814e88471a5c7a34411800a498c8b5440589c23512201c01d0c050d66278835925590ff6256850887eb290c1f7c9d700fa39da1f0c9e9043d0f7600d800b22b50ef61b68f1b1a91073e1de821e82e30c3c1b58170802b0054029873d2c8a073a1ecc36d061e0af415d95171a910f1618186fc877b0014037821c85bf1ad416f43a3804627d21c9c3cf1c2d0e3e36f85e4870f50145cc430783be49dc56c42d7a0320b4214ac30709550966113809483e319e4318881d052a07c20e4c2071c4657c46ba8dc90272417471382c505ae072412c8dfc86fb03ac87e4293821e4c0c1494375ab2a22121b9d313063d086e22d837c833b02d40ce824f04920ad47798ef926463f620cec19d043602d4174824f2b66506ca0f835504920ad4bb4830f136e297c5448a53123606cc1b3c12d0445067610d82e9040e093cad9941b283e0d5412482b5262616dcbb4886b04d653bc509819d12aa41ba10dc0b502c20c4c1ab94a307ca086ca01805f0d610d5e02c933686533bbc05b43278efa092218cc423155e4fc42118b3882fb039c0be430d9fa601bc70142ff879e380a028c01d0012004c00a805322be0142177c40d29d5079e08b80370236007403683f71891076e01b811b22ca076c0f3811b09fd079e02b804328065dcc2c9807f06da02544d488852eca44520edc0e7057206a20e6cae91c7d063e2d784dd10ad05b6a328dff080904e6a51816d056e0ad400286830abe079c0c781bd1c9244dcaf48139039a115cb1f8c58831f1a0c15a82ab056e05b40f3855f000a115c1f2818f05de091cac381db04810bbe177824e83cf001434182b5178a10ec2af81cd0ad215b4a5883e505fe05b4b9d82b70556091c12781a92b0e50ecb8d8241004e0c7470c8dd51bda37ec6e385570ea6079c1048de285ff00140de82f582f62b0ca0d416d8c920ad40028683178a05b2177d4f91aaa339a16fc5572d210b4e0db81b312110b2e04885c3218a470214dc9b304ea240a14bc8850061098605a826309d2094a12ece211c4909362308e0d1c0e0f8c1ed8e091c0a157c6f580b52d6e36e492180692aea0da4440947083f316dc0f9c40f067503069068a1f01823be20c8c66120b903969bb80e5000a17b4011941f032207cca58856f0abe335410191c721b247641b690b683e7064407283e50bda00740f9845d06d21b0c0b6d13f02d907cea0f819103d603941f285ed10c60db4123971b263d07ae01187608323507c011800503225b5c07a4191a83e0044011800509b103962f6801d0e3a) (ReplayFast.packedGroup 6 0x3874007896d0e0e565c1a182fd1286194c071884b084656840ee88931a5e062a0eed4ef032e225c05a41c181ca58da071c69706f61e940718255240d06ae4d789b304f223f20cfca6b147a09e449340e9949e28ac13c8912801f03a4a958313001d05860b08176801f06ac8c29277033e0704007888a838308e40fb836e801f003c0d59277038203a420941c18e4a44ec7ae92eb222615cc85083928357067c00792ef222606ac3928f5d05f2589c11c836e835703a4207800f25de06ac087915f298209ba0d5c00f2009067e007868c812f0af41be82c2801f003c04b82ad048e003c04b82ad056203a411b823506fa1324a26932a82ff06aca1d409781d201bc9c5400f801e025c15f400f801e025e2af863103ba07049ab400f82fe025c15e824306d6355400796432e3d05fe31e836d0579025e074806f049e0ae404b964303e9025e12482370452506caa8800f180203a42b780970e763ce44769389024e21ac06781af038a05fc0b98489033e25941408998833f09fc1418b8082ff573c0bb847f205e49ac0b0c8fd050a26ca074c26b000200341249289000217b407481492626003400b816081d300342f680e9002e1c8c39c817e813f045408e8b1b0f8e027c1988d1e82ff52140bf4163800201ba07cc16301f20e7418580f882c703e44d689a7092a123c4c9899d0616070c96d40f9935a03e424c89a681f3067c422882d0ff225340b189ad038a0d0c1aa895d01f226ac39485bb03d6125c4c941eb881226244bf8729070244ec4d084c523d503e64b78081121a06cc92b87bb0f3e03e43db87a50f061c4c32988770bbe124424b8677133a264c0828197072e268418790a5124e573c14682130ab604bc0d99477045a255c2e085bf212a1dac26987e7083e128a0cfc94d02c626b41a187c106c225bca0987c30366269c040890c82c726b4176896f135a0ba424c839d134d03c613288a6815b06dc4834067815a1c7c05888f90c7a18d415b8067039253ac89f82fd03d61a0436091cd01e2326c203840c81e3011c20640ad8c9218f45f08067804602c4123816319aa192431a864702720724058806727d6391c05686c10d8e0b941c6866b0472169c0fe80070a0a03c48768195110611dc70b40f1910a13aa056c06727d6058c09c81c9016202b437692230d3e001c91b806718fa191c31a8e4703920b440fc8d5d077a03c2056d2370c6a191c15b813921ee1b4c38f81f9015a067c3eb9140833f104c19d40ad80fe0884ad69277110a02b41e682a282c7192415586350c8e04e40e480b113ca1a8489194f9067a058c105819f07ea1df421583a90e4e0c94a27851705ca07ca168c1c905ca108420883ab03e507f60d49587048e2bec110417388ea3ec4ae440b186d602c2084c12f044502c61878367027205cc3b082b3054e37540848dc71c3237ec17980b10ef21d5c1c192f082e70d9c09c82d102e60acc1218cd50f324b9c99381fd06c222120fec1c903f90d9e3b08e1705a205cc3b080b5089638b41e7805885a30b443b08dd085a30acc3b0817305a2508c6fb8cd31be237b41ed83cf1bdd0b4609c8df482e71d8415981731ba237cc4f081bf1bed05ce15a8173016a1d841598cd505a238ac6ec82fd29690b462358ef9136e246c0d882e906aa0d84a2d8a5314be0d9c5444173816a1d840b9813907c638b20b9c36104860acca2d80b502e60e0c235886b05a256848c387292e71007600e9606860b007418240d3803a034a216c01d0d71037600e80dc8173007405c4185803a0612017c01d005d10ae00e850284b7007412d4429803a11b2038c01d00e108fe00e823e884300746964135803a04d2023c01d008d106e00e960c859300741644187803a061a0f1c01d03c5104600e881a827f007409f43f5803a5d6a1f0c01d2cfd0f1e00e9746876b007493a43a9803a3a1a1d3c01d2c450e3600e8c54871300747ca436f803a4dea197c01d278504f600e813c8653007486f4325803a50a218fc01d21750b7e00e832485b3007431942af803a401a143c01d1f2109c600e854e84bb2bcc565421bad6609ac2a4800501ea331c1fc905d0cc24942104d2a7098107c6a7b83e083bb06442b781f08323064475e40498e4620d4889916b0091072607287da82fb51841e34179822601320bac0591c59032e7fe81751ce2032c7fb417587ce10f2070cfff0719032e7c480b51ffa01641f18ffb0aa6384a032c01d019500960028065004a05d405a8f8e804b007400292cb04e201a406c85eb01aa5184032805500a620942868509027a368c7c8802501c219641e4842b25fe0abc0d44065abba12e403289e902f1019603480d500ca0fcc138406580aa014c4128069003a01942868509027a47dc37a865480cb01a406a83ab00aa014c4128065016a001400e94612c22288c7d4406580ca577402a8053104a3a0c6aa816902f10196aee8005117658dc412806901aa17cc1f988c328c20074ac980dd082257bc032865510863ccc57181030b6a561c9d690da80cb0194af24179800a087a0bac06901aa0014138805302ea1e240f38e8282eb01a406a85cf2b5e101c00e805502f200140ba417982fa3f748434175a59e3a42055c06901aa173c0558175000a003401a946482eb005c055412988ce0ca206ac40b000102ae250806991e61ca403480052596)) (q (ReplayFast.packedGroup 6 0x23440a29748837302dc0dc83130d3506e6044880d00d201bcac188f6811302d4275895f2bda06245b58b65037202d406a85cf03f207a4424880920aa02a4044808f03ee2afa0fcd5ed062620920fbc5df12be22b48ea81c1165e48545b541f58012004c0e2831e83e703940378413215d04c6ad7813083c30d2421141dd861e10fa0e5c2fb04b5002e073800a83570204003419f827209320c5c6fb04550606073835a82fb003ca404003800638c201ec03d014500a61a5802882bf0d2c1344131823e0b22090c65f0e81002e005837e821b0c3c18582fd01e6528c0408413052e0dac2758247111602d42db8ae681e703cc0de830f05e903ce18980f306d6392407381810102051c000812101aa0364191815f07ca3b5c8368f2c81e70dac82940ad91263644056841c81d3028c6fa40cd8bb64f7a063c9a92906025200ec5d9003902eeac3837c8147033417e80bb06ea03cc066810d0146173440b81f28147033407980bb06ea0434afe9461014607fc03f8321033e09e406380e9273653e40d58a6302fa04c40c5417d814602ec1ba832104f253bc52e923b016904c607980cd06ea02ecafe810d033e135419081e10e0e028c0478d07049d03a607980cd01760dd408681e12bfa067c38380a30642023c1278077048e561ca008817031602d426e8ce0818f028c05d837503fe01fc190827901e60334afe810d033e091c114958728c20a2415580c70ac25b94b3384c314c61a540be940101d2205c098818b065a06e414c417da7422634138410d849e561c12392cb0e56544418085cd07365004155829d053e15840e540bb86ea04340799587049e4764afb817d019a04e40798247049e4c7c05d82c1053a04340ee96d903e6001ca4541f383ea0786051800f012a0b74139896c83bb033409c838282fb003c1f240c3818606b2086c0cd027203cc0078109048e561c07382c1021a06f40b5d41b010a0a1c0d683e5263e0a741da808101a904361f2965a8213003c2c940cd82d6028c066827501e609f40bb954702120a4c70b4109801e028c066827501e609f40bb810d2d9a05f412381dd02120af416180c70479077605180cd04ea09f40bb80e501e6551c007809508ae1264077818b00d204920bed3d5237e0b8c2b780b8821b03cc1239587001e0f9412040cd81e60e54066410987ca03d482e91c7237e5162066c0cd110a0394084816b021a2cac07982931c2105ae079816b104a05f2086c0f30241042606680a304e60424acb810d01ca25ba086c825014609cc007810912da1abc086818b0922125494e81e12b4105f6a1d824e821b0424acb80a304e6003c4b68069101a124494e410981e60e52066c0cd01e604241ca8914821301fc0799587220605ac8e481fb25ad0336051838504e60c8444240a3821205f403f80cd001e028c49e810d03d505f600780a3127a04240798375019a551c49682f101ca24fc0be81dd260615bc70684311c01077649e87a102fb01a424c8938819b003c0518375021203cc0ee893921e653bc39482472b0e093c0be813907ca090400085ed019a2e34b7482c123a20a749668cca82fb1ca4a30807f102e05f4b479059275e33520eec00f014605d624c893c81470dd4afb80a3001e126416e416f82d62d22051c37502de028c0ee8817274a02d4231817483bb028c084827f01e605bc87991c70106060e66a824e8147042403f827f01e605bc879837529de2b04048800f05ba020c4e381b101ca387405a807d01461d143f784971166055c1c08ac682df0dd4afb818a821304240c18a36821303cc87988850212070416c8b8c821303cc879819f01e643cc05a800f012a042424b96d8821303cc8798081035607144878a2d036e2214007809501de0e048cf8a3514520422079c00f0686077404a81f703f2051c09680f306ee243c0d8836106da2214516819f0e2607cc51b94ef1462024405a972d026e088c0b7947f05d203dc31081fd872e055a0f9c1dd0307003c0c140f386c207dc0fc81f301e609e41b68e1c83f307741b0836b035507de1b081dd06aa03a20f9c1dd01e609f40bb800f012a57dc0f981f58932062a0f9c1dd01e609f40bb95f7063a06c40a3800f012a1c1c13c834329de02d409b936f13ba0e04a3f86212db103ce00781dd012a0d0c1b0836b06aa0db40d5891501d2067c389869701e624840f981b30e261edc4258405282503ce0ee836b06c206ac48a81b3001e0254389836d033e0d540748885068607cc3db884b2826108c17480f300d24e3a0f9c00f012a1e9407191f50c9e194c1449385122107761b0800f2b2e0dac1aa836d03ba07cc13f82dd138e38745578499031653bc5608091036202d403e9177238907ce0ee836d06aa0dacacb8343001e23fc496893f125624f4178931b03661efc3dc880b0f6a20cc211815703e607d4908818a83eb53bc0cb8931126e22cc05a41f3801e24f40f5c491126907761b6835506d60d0c007827304ea387414d894f12da1c1c0ee929d0ca2038c42584232b4207ac247818a83d709d4139959729de25841c080b52476259a0eec273001e09d44b6836d1c3a1c1c1aa894f06d60a6c1a181dd03c25b64211884b01c6194ca52894283c30414007839701de062ca96810d024a569c0f28943021e078497a85091ead07761b5827305360d5413a894f06da) (q (ReplayFast.packedGroup 6 0x9206bc0b510ce3c42012c02508f9018ea0c8fef259e0162019c0d7000703a407d80e9000600cc0a2850f0bbe17b42f780d507d60484727942d1f0210dc05b8f7b07d20fcc031412181d2143c41280b501ca143429f406387ca157c182403381d2500c41293ea800703a40318003039a02d4783400381d2143c2f6814507ca092400180eb0222045c54087c72aa6254a001c0e904921574287843b28060e7c22c87790f962c84019853f10e24c8caba8fe706d22134001403381d2143c2ef80330876301412485ef0bda20940a283e52806351c43091071cd2399472781f307a60ff4051927706d21c0c11a818b11bd03ee034806e80c7209403140e99c1a03a47048dd3037e03a42248e0881d303a407d88cd1c0a0f6c23040fb9ba6382c0cf8e0f073e116c99681bf07b6382470282ff1c0d03a6547846081a7174c2d440c59a6232c4a8281ac818311cc03640bd8882029e72b80b680db03ac0778031101a0714040915f024e44140a5831f00da533cad2913f227653146a181c70dda1bc405380bd097e0a5470440bd93be03146d140a7814e02f470b8c23018a59d450f40bdaad6182c060406d838a00c40fa880d00da492c1d98e17000b00141fc406d806207d44069759081a01b4018880d1c2e08344f4821f038a00c4075831f07ba03a2036c03101de0714075831f00da02f404081f5101a55ac973898b01a6142c6d183cb0dee0f82069c59303ea203497381c501d60c7c0a5910501a6176c5f940d3aad659a47ee806b0d92092a05ec80d038a0204392944901da590c10d840d1b460624285406d857200c40e280eb2b0e0c7a018c1c50102046c01b806900da22c44a280ef2b625b7421483b5081a350c19582ef0a5a4bac28586ef0dda0f8401893252cea4e62018c40d00de3f8481f803080db046c0348291006e020403692eb2276103407d80bd01a6076c07780570086518c037850b095e01d47f692ef0bae00f40ad40d380da44ec08d81a105220204069814101de507c28540fb823601b425e92ea817b02d4036913b023601a40378037010203bc05e8043027a04fc28583cd06da3e2205ec11b00d201bc10f80b500de00dc038d4631f1d01b605e81a1023601a40378111052200dc0e280810dde1bc4396872501f601c42918121080e01b40f380dd0086472c0958793061904ae29f83ef03c904860778037008a04f40e28111017a1bc408d80fb00e2518c0f183f30a461cb438f870502560a440678081052a34e474181e900320f342ea8c13072101c61e3804500e103ee38f803700d201bc0e28081081a350c077850b027a011480240ed82ba15b42ba868e8033022400c812101da13bc28340ed811203b4a53895f03121c9409084c501f602040f485d5038a008452d801916c618ac0a78b5d29de2d9c5e69283157e3fb43be97050ee60f0487d8bf68243022400c812116c103ee044801916c203ec090d4cf024103ee0b381b9011202040e2850b01de467c58789ef16c6257c0108a5b03d217540a78b5d29de2d9c07d91f105d2290c55f81d71aa6463a0dcc089003206241f68b7482cf0064044816707da0d620b3c16716ce022404081e90baa008452d895f179a4a0ca6a8abe82cf022400c83810a0d053e00c8b6112be024405a8089010207a42ea90dd0e8a1f641f886e9025e2bc4238810a81f7008452d85df12be022404081e90baa00645b080b501da0624a53944916d62f34587840d250603ec55f9277046a077c0fb87810421008600c8b61004204862488b6881db2da400c834e804302243928019016a071418d802d02ba008460b8167065602742ed870101a65d5a010c08906361c94010802d8b02355a010c0890032529c18d81c5016a057427e8051043e035cbab401981120064a538021003219ac044895f016a2da4873882f24fa077ca608abf29de023c3c58b66804300643358089038a053a00cc089010206e4044801916ce00149ed8816803300640168021016d00b61f68088804300640c488f68033022400c8725004200b432f8089276e06e2016c50b2275008643c8088803302245b4801916c6065c0904019961e194c2ef8bcd16d6006455f85c506f202d434a802c803306e404480190dde1bc40f080210e021cf406e80ed2e91078604487250d35048624b80b6803300645b181e1011206e40b38b6712be02d40fc812116d21c3c165913b16ba131492f9185165e0f341148ab2824302240b380b5006204842064019811200648cd81e8803306e404492eb032e059c43c840d16d2176c04e8d6700323fb20f0c0890372059c0f080b509d907860fc81e9077602240dc85db013a3fb41d6812116d20714082801903c249dc38082af042a0e9a0f0c089037207143f2913b0a1607840f1939483c302240e281b9196a0f6200cc089227613140e28197051e00648f680b7165e1d8c5b5885503c1048604485db24ee4614188812083f3020404441678e52059a00cc089038a47b45b581050baa1f944a881430282037459780192e9107de0978b0f06f2257c3f7810b237a02441dd96c116b906e604481b9020a0e5c04481b9038a0ba407790ab14b602240d581f716d25d241f68b6b0e0e02040f485d5032e07145b1895f016a07e469f924b16ce4a0c16741f9887610543c687f30f06334c10941f7a99e5124a69865f08be) (ReplayFast.packedGroup 6 0x420640718002104a037c00115b501a60008b9680c700045ac405f80022c12024c00108261b2c2789762807726a4a418258806b00042c94033800213aa012c025000200cc4f9827f121100ce1418281120500960008160802f0004084400d86261a32003cdf7000b3ebc001c06f0003000c0028007049e0034000813d10d9003600080070bbe02d46fb8def1ba216646db8b2c800b00340008003002e03d4012803301aa036405a8005016637d2002c017000a000c5194005800603d402780048067000c013c06d0249005e0008007000636ea008c68d2a86444c286812b0a1100360008025001a0ffc47980d4801b000c07a4001801a000400180250022028c00b93031bd9005e001800101e90036000800301ea0ce47114001801a000401383f30006005a013c0010be5005e00393a3146500060018007049e005c1b68000802f001c12782b3007500060038327004e009400680172aae0f2c1c48007049e0acc00681390002102400b83e5000e093c019954f1df202dc0ce8e5680670fdc0b28cb10232553a013c0070002093c00b85ef001a0fcc20481390b9e1c0c12480730efa0cccaba84b305b6121c2328be0802f00342e78007029209ac44e400d800e55b2001c007004a003400b80270066509c0018062806757dc013801700d203542e780ab001a00cc01b80252806001c01a8049148e04844b483a1166e070412483df17250126000804900be001c43695450491017e003886d25f200447c740498b9e001c01280a3021e070412495510452570410780111e5900d600b80ab001a01a401380d50b9e00cc01b8009004a500c01a849900d201241aa81a88093009404a80ad000e012413f805f0e3a07cc1b6807f22d60b0c699820080bf17f451391a08093242c093895b0382348c4d64035802e02ac013806901aa173c0068033006e001c0128049006a028c0e082492aa208a402f82f104fe269202fc9bd12422a7c8278a548093291c02482f107422d5a024c3a12e3900d6012801700d202ac523800d015a009c0198037006a28844d2970920aa1ef41c887052cf200941d08b55025a45e42728bfb144e02bc09d4035815a0bc4389813707f626f4ba98390804f005c05580690136009c00681e9016a005c03480d50b9e02ac0198037004a001c0828035073e05b409180031cd606bc0e18049029a353400c4035804e005c05590e7004a01d2013c027002e01a40068033006e00d421d8ef90a0a143438e836d243500d6013800d006600dc00b806901aa173c05580b7013611ac234881f08ee1b241614027801a00cc01b80172b5e075c0f480b500d202ac01380070bbe00d42cb854326021f940d781c30032017c1cf80492ac23534601814d1cd9017e012800d006600dc00b95af03ae00d42a193010fca070c055800700e100d600b80ab00d203542e7803500be15e4a27809a80eb57dc521405f804a00340198037002e56bc0eb93010fca070c055800700be1144038ca43275a093a02fc0b70c960b7a01ac56d07ca02e200bc00d006600dc00b8035062657dc00c81e9016a02b417480491a9a5584262809b025202dc235864905ad012600c80b501aa00945e38a7312f20124389808f060e5052024c0b5178e235c4bc4035802e03540038025006a21b492c80a2806b0004012800d006600dc00b80d5006a01243be85a7022a04741fb80c51a3e04fc25a847b0bf252fc2338be08093001c09c80e52b3e40f41fb8d1f00be04fa01ac0070491005e00b8034807f02340544035804a53bc394881722d617340518d3a802f53bc003801707ca093c02f803e806700cc012805700865dccb7f80a300e100ce012805700865dccb7f80a32bee518ca018007002e00d421881390b9a15ac03480d500ea05b401983690f2655d472b4035800200940248007002e0f94127805700865dccb7f8035081200fe04f8248806b17bc2f680250092046c02b803f1a3e001c00b83e500865dccb7f80a328c6500c06a807506be34c48a780348093001c00b83e5004a015c02197732dfe028c01f9403050e518c03480d50b9e01d41e383d501ca00d408b8945018a12d423280bc806b001cacf954f1b02029a003c025000e00d4a018087001b03cc41240078132001c06380010bde17b4006804902720724012955707ca041c20490c101620b040798d55221647340d5913b038a030ca368c3c820f012407980490162031c003804903920504083409982260122003c049018e04e400085ef0bda001c05880990812427c37f93e7022635540bc90e71995001e02480b1018e000402481390bde17b40a2909f022635540038cca828b031c000800d009204e41f28247263e561c01295570bde17b40e4840b02265da4235846905824d6419a83370e060bdcb34819902d64a6a0a0c0250132028a063ce2d028a012484780f3018e57dc2ef8ddb069a1dd440c814107c600041c98e2a828b012484780f3018e57dc2ef8e2d1bb60d343ba881900b2050600c81e9069614c2063c0490162032a024c0c7001a03d439180250d2201242c1905d03221984345860f03a1031e09280e70282009406384d901e9031e10b82b9028a00940634145804a028c0a0c5d103a65824832413fa626050c3be413d85660672095c13d0411049e4be84df1215048604189f081f7020c4e34025861e)))) (q (q (ReplayFast.packedGroup 6 0x275403e91dd05e2004c031406f80de027c8ce834b00fa13a485c87be80b7028c49780af0066011c0d7893e807f06dc38b919d069616b42d584e70f7e1ee455590b90ec61d3441986e10b8201e403d803f01521af40c6861f00b6054a025c07f03be012a045c0a1146e011c51e81770146022a050c51f011b028c019408b835e28ba043c0d9021202cc7af80e4810709fc142817680c724f44e98087160d00a602389270922125c48e80291236065c48f404b85e20842024c51f00650066024804b0032124c05040198032012c024808300c6124c5be4049835a0122041c1890091018e024800f035d012e024800f009625a40628063031202f45c94069833256c41da40638096048202dc0d1222d0126034804b010602940568049027a2e440638063118227d438a94b9171650343a58ca318a6215c64b808d011601ec3709253094a016c2d9841920b61f148834049809600d40418499029e012406182fd0922125c1198b7710860b9c9c7822502dd030e01a8513010501260258499010602940568069024e0314a5c8b6f2506012456440a5821a2092034c96d009612644b4404b80d20064025800f008e029406180870025030e023896f003201a42d7804b001e001a052c04b00320e940528963257e240a052c04b00320e94034800f008e030c00180a5257e059400340a58032011c4fb85af0bca3864712882b00e61d341f98e1f0149030e0258019074a020424089ec809701a4023804b027a2e644b68019010e02044fa40bd8032021e2d784268097021c01a804b0356006474883571ece0f3c05e404b806a020c00c804b00fe27a405ece7707ce402a048c0732d49021e01a80691c5a124400c80470b5e2e140e280c1259901a60618091014201a405e88790916021a061c09101ea0282048c069017a065c04380910922031a048c069017a13bca6740698202031c0e28081093a011c06180c1012201a405196cf24ba043c966406981aa039403480832e121d243a287830fde46f48cf83bb022615cc10892770291040604080d501ca06c408080a1001e4afc06a812f008e01a426a80e5018601f4b8487450e8e1fbc3af878d02a2190c20a80cf08d1040621d849d008e02040ac80f5892e031a048c0e501aa01a407a80bd00fa06c404888b30a321fd2041c083020229ac0239352820304040bb80830cde00d452d85af092229840d5808113ba3a52080ca650932020a076c12d01260062041c0ed012a2994a24804714d6245404189b3036207140bb817914b601f43d78341013a176c8ea8a4e81db245404a818914d604f40bb95a929a6105423c8a63084a124c52f40b7a71a08ba03ac3532ab9013618b800e809301c493940478182011c03a913f09e20fb4024836d07da44fc05b804705fa0c3c18984f10e3e46a4bb086cf2eca013434e801b1aaa0f5401a835680933bcc571836d0581011e2a3913f29d601242928073008e0f44172408f9cae3eac0f4407580ce507a031c075173225b4063808f13ea018c56685950031018e03a8b9912da031c031808f13ea022416394d51675023e03a8b9900c62e440638089070e137404784f700e240a2047cb7b00c60e9404440758746031c0318b91011201d45bd84d70e2a25b40a3807d117e2b341b694d5167604b483d80cf011e04f4123941f061e0f141ec84011aaa519a047c0631722135c4b6807d1946031a03ac4f524d1018e04089f516d2018c59d80c712da0b1c5cc84f1227d018e0a186ab00c6463c08c4063818e018c5cc8b6902861aac4b694d5159a17140478595250a27d441190cf04be08a43d3406389e204ca015c24306e5007e8fa801f051221ca009c31300c6004c0e294cf28921c94a5380812b6201d407680f70062048c0eb81011a1e00ac11884330d1a34ac1b781a700e64d442854031838a004c01880f7824a03ac18f4013801e004c00d940300ea5d5a031c027038a018c018813080c70714957806280eb533c43c81050371018e620801b294e07041528063068601b415d4063838a006c0c2814b294e07041e194cf098a0204031896f159e27dc59e808f036204b407b80a880c7071400d818503820204031893f016624342e28aaa80c7533c26281c5010206dc0e1805f00ea018c04787f7025a03de6418745019e042c07b8122838706dca6784c501020a148d684b70f7e27549698ade830b00740c241c1847e4df2004c0090026014c18f41bfa30a01ca0dccc0b097656020d7c5af000d06b69c4800309010006000825c83430004169419d80020c620c8c00104c1036e00080da814300040504177800205da0c5c0010a1d05f6000847e82f3000495a417380020baa0b6c0010b1905ae00082cc82cf000419541658002095a0b0c00104a5056e00095ce829f00040b9414d80025bba0a5c00104c505260008b14828b0004a26414180025baa09fc0012a0104f6000817c82770004a51413980021912095c00128a104a6000899a824f00049fc4119800240fa089c001149104260008958820f000456540f580022dc2079c00115e90396000896a81b3000448440d5800227ca063c001172903160008b8e818700045b340bd80022e2205cc001160502ce00089aa815f000449d40ab80022ae2053c00115f9027e00089d081370004556409980022262043c001170101d60008a2480e7) (ReplayFast.packedGroup 6 0xdc48b402b808a51a41db85430d6100360e280812892533c6958859001a069c015401b802253b4040800300a6087c0f8803f007a576400d403da7d602440668fdc803753b40f8821f00a6071480280730096006c07f803d013a254492e404b80a6033406e806b049101260e295b1030a354201fc417002100f657d8248806f0924989886c805701ccac18725008e142c889868f03aa4d44194401180e2000c01980b5206e401410f805500a60774a6081a90056090c9f58d5b005e537419d8011007900ae1aa83a5000640dc847801304920ec401584e32e6100be8c2932709f5008611b821f01ba0a84078401f815a04a40a581611a460672009c01f004208a4aca8013006600b61038019041e09fc140941b049e0d54a0f8086803f00fc021820700ae00dc00f94ed13d2004c06d8f8f041e3f4a00fc03f004208a410395950032004c00f80a304fe0a0411a82e9283e506c043401f8026093c1a181df05d2081caca80192836007a010c0130491007e108940b0716313c0d04013840e000c02e40078f1e05f2000c0070116007c000805b06a243e2000c0130002055c01084971599000600f80c10001008600980070116008400f8047159e041c496851f01f60b1c04d4001802624b400f851f000e022c0e280fb00022b34392944928de0c6c01681790006061ca76802102ba4bbc03e8fdd1ced0006009892d003e147c07d81b1020e011c5678709000e022c0178ac70002008403e82c720fa01341a1830f030e08ec123402f8026007c0cb93dc803f004c01780490686012c49681070e2a007c03d837106ba271c076804c803f017c017804906aa007a02fc02f0026012c49681070e2a01241a181a506ba271c026812d01260222025c05b06a2012601780070116012c0248317009600bc003808b0092093c18886af003e074c003808b002602640ab8c1b29a61224562404b805e004c0258079159d012e003808b062e00bc031806e805f001c0458013159201d402d4013800e022c009809f061e012c017836d283a004c04f80a100dd012e04f801300de126449c805f0096023204fc09f0142011c003808b01020c3c07794ed014e02942488af8814f12444e640a5813e0284077800701160c3ca7681eb013e0284077800701160c3ca76805f1852124456a409f8102027a050c49702ad027e023801300be24f44e98b0718522b72037caff00de01ea017c07b1601004e01783550026027c2498156813f001c04580998622190c93f402f802601e400f4013813e2b64040809f15b2028402f8013013e07a40aa87b70f4a1c94003808b0622310413d802d04e200bc903804d131a065404c402f800e022c188802d04f609c404f80a100be004c1a588eb15a205543df87b504521cdc8de8ad7005e0f2406940a1925e027e050800701160c4404f893901021c940c4843b2276059c060832f005a142ca7681c5001204c41db8da2813f017c1428033013e02860d68156813f004c02f8285036e001c0458277068e026e02681c50131004e0c48013160102364e78c2915b1017e046805f008e029c03cc36d093201e2046c0070116023404d86af013e01ec05380b902060c0c24b81fc813f001c045808d01360c0c35794a70cc2029c8258403003d0236357808d00f602e4053849702ae001c045830f072e041424880f2811b0b14003808b0636023439281c5005a002410281ce81330c6cad881c101ba03da046c6af000e022c18d80a7003e02161aa824703a6093a00fc05b003e2b3c0a5804d010a012c4ea4085868a238c56f401f80f60134046801f015e0264042401f80b636440268697000e022c050809f138e0d2427088491006201418d87a50ebe20cc00f861d2221027e34b834723c2027a050c05b1b22013434b88750a2224ba046c07b000e066c045405b9802016c046807b893201ea046c007011601348fc836300b62c0449c80a7011a273a04fc51103d102361638ad8810b485404f404d809a2aec24c8ab7014224ac055808d157a02940428aae814b013455d8499156e001c8fc808a811b013455d804709322ada026c04d03122af2026cab10156023455b892b031e06741b0804c811b011c55e93cb011a028604089c4811b2abc055892b010b30a4558407b80922c1a03cccd100df01bc0ab83a515b901be003808b00de274c1b8850120a501be003808b00de0d0c187941c80df016c08c8acd11c62b72031c04900b60d8c4ea8007011601d455e812d02ea1c4418a8395068603f202dc0070732022a024c04900c6016c4974063836a06ec47f83631259016e02480af0e42203c3e0806311fe5654024892d00b64672031c007011601240578721100a20cc2d784dd06d60c244968ec11256018c0de80e702e2060408f82bb010a3f92031c007061e022a024c0490097001c0ee808a8093012424c89d28093012402580b480b7126408c404b80fa1f74025805b050a001c0459595155e0c3c1aa95870352093c66a842c80b702ac003808b06aa06a41278cd503965654187817280970efc0c79595020d001e1039595000d00fe001807e800f0234040808d008e016c00c80a3000e01bc02f400780b602340238019036e028c003889115be07a48ce834b0f760e3c3c1803f02ae06b40458019014600d40258adc800f022c02d808d008e006405180070b5e)) (q (ReplayFast.packedGroup 5 0x9440ce405384a20642026c28b0001012e3808000800b001478f404785aa0002021c25102c100fe128814a807b0014796403ba936000201cd277000100de1288138805b0944095402b84a20462014c0051bad009e0028dd4804b001479f401b800a3c4200cc1ed0001005e0f78000802708e40004011800a376a003cf0b000b006c00c8007000a005c0138032800f001c00882b904d9004600c8010800f006400d8007057a009405a801306da0d840bb83d70b5e5562012c0190d1a00aa00cc2e9000e00142398019005a00dc0cf82c08033006c01f80a30dfe11cc174800505fa0c2c0be8019056a4fd41238067045205ec01440198036006404180b5026e003c00395bb058200941b680f9036605340af4037807e02d40028e2d00b200b41238e17260e388a016c03f01620d841248229005900a600c815b004a3d7c0be401b861e006c0148037000a087401c817e806f093c014c30f000e00140148243043a018470a81bf000a0c3c014821d000e090c0308ded003601dc1b6836b06c20d0c067814b02c24cd4036812880530d541878005043a092401481ed04ce1c042164029800e001498996331265006e1878010800f00ec00d8029000e04ec01b403b803600a40038037040e001403f90d71c2d00de103800529061e842b780372b0e093c123803b103a05b201dd1d90585001e003813b0076001c014801b000a582409280eb017e0ac401a84a72c8656e48ea932a80770c3c00380290036001410e81ef0076183c2af95b504e100ee00d82c3003600a4002821d03da02ea003c01b007605dc00382a905fa0c2c155803d02d60e0c667846910d1001e01d802900360014092839527720ac400c868d01c200ac0128083068a001c595403b80521bfc002822705520aac0149725199e3bcc847834d0eee20842b082210036091c07885fb1c2638bc8338e2c805300a401d80a3007f04ec01ec0051be900ee18780298052006c01bc005026900ae002803a8053004400d81830175006e156801a80270014009401b854e0042009c20f01d100460028124801b36a41d74005800a0a44060803300e2507cb2b8454800b0034187830b00260c4c08a811d05d2000c08680110036068c00281d90ec2023c3b887750492111c82d88191cb21d447cb401b80320254051802501061bfc0d98913068a1264a09802912410046001800d05fa0c3c1858013021a500c00c876103520d5428d80372b6e0ee2006c0110006004c04094ed0036500cb6b803f00564014039824f06aa00341ce80192ee653b4023803724ee4974021820318ee14ec2ee8365087613bc74880d6806f05dc00080a3225a) (q (ReplayFast.packedGroup 4 0x400180350035000e0018023001203aca0f836d2875000e003800901d6000c013824f2b0e0324a1d40038006002407593e1000a0adc0c982b1007a013ca60806100d20192002c0070012032c01e81110002046c0228005012e002c6d49595048a4d9a003c007001a00f4000813f004d001e004800d000e009c088811b00020d0c156836b06aa0d84170800f008e01442de400f80aa00ac01f8043006e1a5c383865301c6212c7a380ef0059001e003800d801a15e44f4804f001e0022006c00905660874022800c801f03ac15682b306aa210c030833f01be05a2004c30f024a000c9f0830f004a00f40f894ed00e100060048001001e004c0a281410abe09c42b680031bd9004e000800f0035002600480010626003c018803280130c4c00082c30d1a0494020818b02c50006188801f007600042c08587009a00e410e8019001203ac06f801d02d1002600f80010b0e013401c938a8003007c2b3821f044e000400a80170012012cae1802f0b7a0084009841a803f007c0019105004e00a402b8070801b045c088800d0b79007e0428189043e00240ee8c01003d00e610c80390816058a00fc03300a6007a004c1c50012012202bc1c5101a322a000c0b7000100be0178000803f094400f40218042000200ec01d0001005600a800080ab) (ReplayFast.packedGroup 0 0x8003006a00440008003006a0014087803c800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33411 : (runProg 6 (evenMask 217) (s33411,get4 s33411 0) p33411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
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
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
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
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h36 h44 h72 h76 h82 h86 h88 h90 h100 h102 h108 h118
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u98 := (R u34 Z1712 34)
  have u35 := (R u44 (R u36 (R u34 Z1820 34) 36) 44)
  have u40 := (R u44 (R u36 (R u34 Z1829 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s33411 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R (R Z7773 u35 35) u52 52),(R u1 Z5 1)⟩,⟨Z966,(R Z5161 u102 102),Z966,Z966⟩,⟨Z2025,Z5879,Z2025,Z2025⟩,⟨(R u49 Z2921 49),(R Z6818 u4 4),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z272 u22 22),Z4164,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1200,Z5292,Z1200,Z1200⟩,⟨(R Z2237 u108 108),Z6118,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3110,(R Z7013 u52 52),Z3110,Z3110⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4756 u72 72),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1426 76),Z5505,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2393,(R Z6342 u118 118),Z2393,Z2393⟩,⟨(R u127 Z3261 127),(R (R Z7181 u40 40) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z722,(R Z4877 u72 72),Z722,Z722⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5740,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2682,(R Z6618 u52 52),Z2682,Z2682⟩,⟨Z3508,(R (R Z7510 u88 88) u118 118),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R Z7817 u118 118),(R u65 Z31 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5188,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2108 u33 33),(R (R Z5995 u4 4) u35 35),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2977,(R (R Z6865 u4 4) u40 40),Z2977,Z2977⟩⟩,⟨⟨(R Z374 u4 4),Z4428,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u90 Z1271 90),Z5310,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2316,(R Z6163 u118 118),Z2316,Z2316⟩,⟨(R u127 Z3154 127),(R Z7052 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z4780 u72 72),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1464,Z5632,Z1464,Z1464⟩,⟨(R Z2478 u40 40),(R (R Z6395 u88 88) u118 118),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3294 127),(R (R Z7236 u82 82) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4897 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5792 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),Z6671,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3582,(R (R (R Z7550 u40 40) u88 88) u118 118),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1075,Z5236,Z1075,Z1075⟩,⟨(R u34 Z2141 34),Z6038,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u90 Z3006 90),(R (R Z6908 u35 35) u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z441 65),Z4545,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5456,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2345,(R Z6219 u82 82),Z2345,Z2345⟩,⟨Z3209,Z7101,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z659 79),(R Z4826 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1497,(R Z5674 u102 102),Z1497,Z1497⟩,⟨(R u113 Z2528 113),(R Z6459 u35 35),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,(R (R (R Z7276 u40 40) u82 82) u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z788 79),Z5071,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1893 u33 33),(R Z5809 u102 102),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u63 Z2811 63),(R (R Z6729 u4 4) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3619,(R Z7609 u52 52),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3885,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1154,Z5262,Z1154,Z1154⟩,⟨Z2172,Z6079,Z2172,Z2172⟩,⟨(R u127 Z3051 127),Z6965,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z489 76),Z4652,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1388,Z5481,Z1388,Z1388⟩,⟨Z2364,(R Z6266 u40 40),Z2364,Z2364⟩,⟨(R u63 Z3238 63),(R Z7149 u52 52),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z705,(R Z4851 u72 72),Z705,Z705⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5719 u102 102),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R Z6575 u35 35) u40 40),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,⟨Z3455,(R (R Z7380 u40 40) u52 52),Z3455,Z3455⟩⟩,⟨⟨Z922,(R Z5129 u102 102),Z922,Z922⟩,⟨Z1934,Z5841,Z1934,Z1934⟩,⟨(R (R Z2880 u40 40) u52 52),(R (R Z6772 u4 4) u40 40),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,⟨Z3688,(R (R Z7670 u40 40) u52 52),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R (R Z7781 u35 35) u40 40),(R u65 Z19 65)⟩,⟨Z971,Z5166,Z971,Z971⟩,⟨Z2064,(R Z5955 u4 4),Z2064,Z2064⟩,⟨(R u113 Z2940 113),(R Z6825 u4 4),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z300,Z4228,Z300,Z300⟩,⟨Z1235,Z5297,Z1235,Z1235⟩,⟨(R u44 Z2243 44),(R Z6135 u35 35),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3119,(R (R Z7019 u40 40) u52 52),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z551 79),(R Z4765 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1431 90),Z5587,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R Z2398 u102 102),(R Z6354 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3266 63),(R (R Z7204 u82 82) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4882 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1624,Z5744,Z1624,Z1624⟩,⟨Z2691,Z6626,Z2691,Z2691⟩,⟨Z3524,(R (R Z7519 u52 52) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R (R Z7828 u40 40) u118 118),(R u1 Z40 1)⟩,⟨Z1023,Z5209,Z1023,Z1023⟩,⟨Z2113,(R Z6006 u4 4),Z2113,Z2113⟩,⟨(R Z2990 u26 26),(R Z6873 u4 4),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z378 u4 4) u40 40),Z4472,(R (R Z378 u4 4) u40 40),(R (R Z378 u4 4) u40 40)⟩,⟨(R u90 Z1317 90),Z5436,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2327,(R (R Z6178 u82 82) u88 88),Z2327,Z2327⟩,⟨(R u127 Z3165 127),Z7067,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R Z4800 u72 72),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1470,Z5637,Z1470,Z1470⟩,⟨(R Z2503 u108 108),Z6406,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3298 127),(R (R (R Z7258 u35 35) u40 40) u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4901 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z5797 u102 102),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R Z2750 u118 118),Z6698,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3593,(R (R Z7561 u52 52) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z5244,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R u44 (R u34 Z2147 34) 44),(R Z6046 u88 88),(R u44 (R u34 Z2147 34) 44),(R u44 (R u34 Z2147 34) 44)⟩,⟨(R u90 Z3010 90),(R (R Z6915 u82 82) u118 118),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4593 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1345,Z5460,Z1345,Z1345⟩,⟨Z2351,(R (R Z6227 u82 82) u118 118),Z2351,Z2351⟩,⟨Z3219,Z7114,Z3219,Z3219⟩⟩,⟨⟨Z683,(R Z4835 u72 72),Z683,Z683⟩,⟨Z1510,(R Z5679 u102 102),Z1510,Z1510⟩,⟨(R u113 Z2533 113),Z6478,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3394,(R (R (R Z7290 u52 52) u82 82) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5093 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1911,(R Z5813 u102 102),Z1911,Z1911⟩,⟨(R u63 Z2826 63),(R (R Z6741 u4 4) u40 40),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3637,(R Z7628 u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4016 u72 72) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1176 u88 88),Z5266,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z6091 u52 52),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u127 Z3062 127),Z6978,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z498 76),Z4668,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1394,Z5489,Z1394,Z1394⟩,⟨Z2368,(R Z6286 u118 118),Z2368,Z2368⟩,⟨(R u63 Z3245 63),(R Z7154 u40 40),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z709,(R Z4855 u72 72),Z709,Z709⟩,⟨Z1542,(R Z5723 u102 102),Z1542,Z1542⟩,⟨(R u113 Z2621 113),(R Z6587 u35 35),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3462,(R Z7397 u118 118),Z3462,Z3462⟩⟩,⟨⟨Z940,Z5137,Z940,Z940⟩,⟨Z1944,Z5847,Z1944,Z1944⟩,⟨(R (R Z2884 u40 40) u52 52),(R (R Z6786 u4 4) u40 40),(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩,⟨Z3706,Z7677,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,(R (R Z7800 u40 40) u52 52),(R u65 Z23 65)⟩,⟨(R (R Z995 u4 4) u52 52),Z5173,(R (R Z995 u4 4) u52 52),(R (R Z995 u4 4) u52 52)⟩,⟨(R (R Z2081 u72 72) u100 100),(R (R Z5963 u4 4) u82 82),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u113 Z2952 113),(R (R Z6830 u4 4) u35 35),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4333 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1257 u26 26),Z5302,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z6143 u40 40),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R Z3123 u108 108),(R Z7031 u52 52),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4771 u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u90 Z1435 90),Z5601,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6371 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),(R (R (R Z7212 u52 52) u82 82) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4887 u72 72),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1630,Z5748,Z1630,Z1630⟩,⟨(R Z2697 u100 100),(R (R Z6642 u40 40) u52 52),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3547,(R (R (R Z7537 u35 35) u88 88) u118 118),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3845,(R (R Z7832 u40 40) u118 118),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z1046 u22 22),Z5214,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2130,(R (R Z6019 u4 4) u52 52),Z2130,Z2130⟩,⟨(R u90 Z2995 90),(R (R Z6883 u4 4) u118 118),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4520 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1324 90),(R Z5445 u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2331,(R (R Z6198 u35 35) u82 82),Z2331,Z2331⟩,⟨Z3188,(R Z7087 u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z634 15),(R Z4805 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1481,Z5655,Z1481,Z1481⟩,⟨(R u49 Z2510 49),Z6426,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3321,(R (R Z7264 u35 35) u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z760 15),Z5060,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1812 u100 100),(R Z5801 u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2770,(R Z6706 u52 52),Z2770,Z2770⟩,⟨Z3601,(R (R Z7565 u52 52) u88 88),Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z139,Z3876,Z139,Z139⟩,⟨Z1129,(R Z5249 u102 102),Z1129,Z1129⟩,⟨(R u44 (R u34 Z2151 34) 44),Z6055,(R u44 (R u34 Z2151 34) 44),(R u44 (R u34 Z2151 34) 44)⟩,⟨(R u63 Z3024 63),(R Z6951 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z466,(R Z4604 u102 102),Z466,Z466⟩,⟨Z1364,(R Z5473 u102 102),Z1364,Z1364⟩,⟨Z2356,(R Z6238 u88 88),Z2356,Z2356⟩,⟨Z3226,(R Z7125 u52 52),Z3226,Z3226⟩⟩,⟨⟨Z693,(R (R Z4840 u72 72) u102 102),Z693,Z693⟩,⟨(R u90 Z1527 90),Z5692,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2541,Z6490,Z2541,Z2541⟩,⟨Z3412,(R (R Z7317 u52 52) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5099,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1919 u102 102),Z5817,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2841 127),(R (R (R Z6750 u4 4) u82 82) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3665,(R Z7640 u52 52),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4040 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1181,(R Z5280 u102 102),Z1181,Z1181⟩,⟨(R u44 Z2193 44),Z6099,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u44 Z3074 44),(R Z6989 u52 52),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u90 Z502 90),Z4684,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1412,Z5493,Z1412,Z1412⟩,⟨Z2377,Z6298,Z2377,Z2377⟩,⟨(R u127 Z3250 127),(R Z7161 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z713,(R (R Z4868 u72 72) u102 102),Z713,Z713⟩,⟨(R u86 Z1546 86),Z5729,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2632 113),(R (R Z6594 u35 35) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3488,(R (R Z7494 u40 40) u88 88),Z3488,Z3488⟩⟩,⟨⟨Z951,Z5144,Z951,Z951⟩,⟨(R (R Z2002 u35 35) u40 40),Z5851,(R (R Z2002 u35 35) u40 40),(R (R Z2002 u35 35) u40 40)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R (R Z6799 u4 4) u40 40) u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3735,(R Z7687 u118 118),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3813,(R Z7806 u118 118),(R u65 Z27 65)⟩,⟨Z1006,Z5177,Z1006,Z1006⟩,⟨Z2090,(R (R Z5975 u4 4) u88 88),Z2090,Z2090⟩,⟨(R u113 Z2958 113),(R (R (R Z6854 u4 4) u35 35) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4357,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1264 90),Z5306,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6155,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u63 Z3140 63),(R Z7040 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4776 u72 72),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u76 Z1439 76),(R Z5621 u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6386 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3274 63),(R Z7226 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4891 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1655,Z5752,Z1655,Z1655⟩,⟨(R u49 Z2706 49),Z6658,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3560,(R (R Z7544 u88 88) u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R Z7850 u52 52),(R u65 Z66 65)⟩,⟨(R u86 Z1053 86),Z5219,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2135,Z6030,Z2135,Z2135⟩,⟨Z3002,(R Z6894 u40 40),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z426 1),Z4536,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1333 90),Z5451,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2341,(R (R Z6206 u40 40) u82 82),Z2341,Z2341⟩,⟨Z3197,(R (R Z7092 u52 52) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z648 79),(R Z4809 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1493,Z5660,Z1493,Z1493⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6442 u118 118),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3335,(R (R Z7270 u82 82) u118 118),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z767 15),Z5067,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1817,(R Z5805 u102 102),Z1817,Z1817⟩,⟨(R Z2778 u22 22),(R Z6719 u4 4),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3615,(R (R Z7603 u35 35) u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z194,Z3880,Z194,Z194⟩,⟨Z1141,Z5256,Z1141,Z1141⟩,⟨Z2155,Z6070,Z2155,Z2155⟩,⟨Z3042,(R (R Z6956 u52 52) u88 88),Z3042,Z3042⟩⟩,⟨⟨(R Z484 u26 26),(R Z4613 u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1370,(R Z5477 u102 102),Z1370,Z1370⟩,⟨Z2360,(R Z6258 u35 35),Z2360,Z2360⟩,⟨(R u63 Z3232 63),(R (R Z7143 u35 35) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z697,(R Z4846 u72 72),Z697,Z697⟩,⟨(R u90 Z1533 90),Z5706,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z6526 u118 118),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3420,(R Z7340 u52 52),Z3420,Z3420⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5118 u102 102),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u34 Z1929 34),Z5824,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u127 Z2850 127),(R (R Z6760 u4 4) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3680,Z7663,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z249,Z4148,Z249,Z249⟩,⟨Z1190,(R Z5284 u102 102),Z1190,Z1190⟩,⟨Z2230,Z6107,Z2230,Z2230⟩,⟨Z3099,(R (R Z7007 u35 35) u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z524 15),Z4724,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u90 Z1421 90),Z5498,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2384,Z6319,Z2384,Z2384⟩,⟨(R u127 Z3256 127),Z7169,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z717,(R (R Z4872 u72 72) u102 102),Z717,Z717⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5735,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6603 u40 40),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3495,(R (R Z7503 u35 35) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z962,(R Z5157 u102 102),Z962,Z962⟩,⟨Z2009,Z5862,Z2009,Z2009⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R Z6805 u4 4) u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,⟨Z3741,(R (R Z7716 u40 40) u118 118),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3758,(R (R Z7774 u35 35) u118 118),(R u1 Z8 1)⟩,⟨Z967,(R Z5162 u102 102),Z967,Z967⟩,⟨Z2027,Z5883,Z2027,Z2027⟩,⟨(R u49 Z2927 49),(R (R Z6820 u4 4) u35 35),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u86 Z281 86),Z4168,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1201,Z5294,Z1201,Z1201⟩,⟨(R Z2238 u108 108),Z6122,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3112,(R Z7014 u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4757 u72 72),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1428 76),Z5506,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2395 u102 102),(R Z6343 u118 118),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3263 127),(R (R Z7185 u52 52) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z723,(R Z4878 u72 72),Z723,Z723⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5741,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2684,(R Z6619 u52 52),Z2684,Z2684⟩,⟨Z3510,(R Z7511 u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R Z7819 u40 40),(R u65 Z32 65)⟩,⟨(R Z1020 u82 82),Z5189,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R Z2109 u33 33),(R (R Z5996 u4 4) u35 35),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2986,(R (R (R Z6866 u4 4) u40 40) u52 52),Z2986,Z2986⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),(R Z4436 u102 102),(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨Z1280,Z5311,Z1280,Z1280⟩,⟨Z2318,Z6166,Z2318,Z2318⟩,⟨(R u127 Z3162 127),Z7057,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4781 u72 72),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1465,Z5634,Z1465,Z1465⟩,⟨Z2494,(R Z6398 u88 88),Z2494,Z2494⟩,⟨(R u127 Z3295 127),(R (R Z7241 u40 40) u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4898 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5793 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6690 u52 52),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3585,(R (R Z7551 u40 40) u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1110 86),(R Z5238 u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u34 Z2144 34),Z6039,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u90 Z3007 90),(R Z6909 u82 82),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u65 Z446 65),Z4548,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5457,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2347,(R (R Z6222 u52 52) u82 82),Z2347,Z2347⟩,⟨Z3210,Z7110,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z660 79),(R Z4827 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1500,(R Z5676 u102 102),Z1500,Z1500⟩,⟨(R u113 Z2530 113),Z6462,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,(R (R Z7277 u40 40) u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5072,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1894 u33 33),(R Z5810 u102 102),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u63 Z2814 63),(R Z6736 u4 4),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3620,Z7611,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3886,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1155,Z5263,Z1155,Z1155⟩,⟨Z2181,Z6086,Z2181,Z2181⟩,⟨(R u127 Z3056 127),Z6970,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4656,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1389,Z5484,Z1389,Z1389⟩,⟨Z2365,Z6270,Z2365,Z2365⟩,⟨(R u63 Z3239 63),(R Z7150 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z706,(R Z4852 u72 72),Z706,Z706⟩,⟨(R u90 Z1538 90),(R Z5720 u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2594,(R (R Z6576 u35 35) u40 40),Z2594,Z2594⟩,⟨Z3456,(R (R Z7381 u40 40) u118 118),Z3456,Z3456⟩⟩,⟨⟨Z935,Z5131,Z935,Z935⟩,⟨(R u34 Z1941 34),Z5843,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R Z2881 u52 52),(R Z6773 u4 4),(R Z2881 u52 52),(R Z2881 u52 52)⟩,⟨Z3697,(R (R Z7671 u40 40) u118 118),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R (R (R Z7794 u35 35) u52 52) u118 118),(R u65 Z20 65)⟩,⟨Z972,Z5167,Z972,Z972⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),(R Z5958 u4 4),(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R u113 Z2943 113),(R (R Z6826 u4 4) u52 52),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4241,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1247,Z5299,Z1247,Z1247⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6138,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R Z3120 u108 108),(R (R Z7020 u40 40) u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4766 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5589 u102 102),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2399 u102 102),(R Z6358 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3267 63),(R (R (R Z7206 u35 35) u82 82) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4883 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1627,Z5745,Z1627,Z1627⟩,⟨(R Z2694 u100 100),Z6627,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3536,(R (R Z7520 u88 88) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3831,(R Z7829 u40 40),(R u1 Z41 1)⟩,⟨Z1037,Z5210,Z1037,Z1037⟩,⟨Z2116,(R Z6007 u4 4),Z2116,Z2116⟩,⟨(R Z2991 u26 26),(R (R Z6878 u4 4) u52 52),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R (R Z379 u4 4) u40 40),Z4488,(R (R Z379 u4 4) u40 40),(R (R Z379 u4 4) u40 40)⟩,⟨(R u90 Z1318 90),Z5439,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2328,(R Z6182 u82 82),Z2328,Z2328⟩,⟨(R u127 Z3166 127),(R Z7073 u35 35),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,(R Z4801 u72 72),Z618,Z618⟩,⟨Z1471,Z5641,Z1471,Z1471⟩,⟨Z2504,(R Z6414 u35 35),Z2504,Z2504⟩,⟨(R u127 Z3299 127),(R (R Z7259 u35 35) u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4902 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1808,(R Z5798 u102 102),Z1808,Z1808⟩,⟨Z2755,Z6699,Z2755,Z2755⟩,⟨Z3594,(R (R Z7562 u88 88) u118 118),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5245,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u44 Z2148 44),(R Z6047 u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u90 Z3011 90),(R Z6925 u40 40),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4594 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1355,Z5461,Z1355,Z1355⟩,⟨Z2352,(R Z6230 u82 82),Z2352,Z2352⟩,⟨Z3222,(R Z7116 u118 118),Z3222,Z3222⟩⟩,⟨⟨Z688,(R Z4836 u72 72),Z688,Z688⟩,⟨Z1516,Z5681,Z1516,Z1516⟩,⟨(R u113 Z2534 113),(R Z6482 u52 52),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,(R (R Z7291 u52 52) u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5095,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1912,(R Z5814 u102 102),Z1912,Z1912⟩,⟨(R u127 Z2834 127),(R Z6742 u4 4),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3639,Z7629,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4024 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1177 u88 88),Z5267,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z6094 u118 118),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u127 Z3063 127),(R Z6979 u52 52),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4672,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1399,Z5490,Z1399,Z1399⟩,⟨Z2369,(R Z6287 u118 118),Z2369,Z2369⟩,⟨(R u63 Z3247 63),(R (R Z7156 u40 40) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z710,(R Z4856 u72 72),Z710,Z710⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5724 u102 102),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2622 113),(R (R Z6590 u35 35) u52 52),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3464,Z7422,Z3464,Z3464⟩⟩,⟨⟨Z948,(R Z5139 u102 102),Z948,Z948⟩,⟨Z1977,Z5848,Z1977,Z1977⟩,⟨(R (R Z2885 u40 40) u52 52),(R (R Z6794 u4 4) u88 88),(R (R Z2885 u40 40) u52 52),(R (R Z2885 u40 40) u52 52)⟩,⟨Z3724,(R Z7683 u118 118),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R (R Z7801 u40 40) u118 118),(R u65 Z24 65)⟩,⟨(R (R Z996 u4 4) u52 52),Z5174,(R (R Z996 u4 4) u52 52),(R (R Z996 u4 4) u52 52)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R Z5966 u4 4),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u113 Z2953 113),(R (R Z6836 u4 4) u52 52),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4336 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1259 u26 26),Z5303,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6146,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3124,(R Z7032 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z594 76),(R Z4772 u72 72),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5604,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6375 u40 40) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3271 63),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4888 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1631,Z5749,Z1631,Z1631⟩,⟨(R Z2698 u100 100),(R (R Z6643 u40 40) u52 52),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3553,(R (R Z7539 u40 40) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3847,Z7839,(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z1048 u22 22),Z5215,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2131,(R (R Z6020 u4 4) u52 52),Z2131,Z2131⟩,⟨Z2997,(R Z6884 u82 82),Z2997,Z2997⟩⟩,⟨⟨(R u1 Z415 1),Z4524,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1326 90),Z5446,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2338,(R (R Z6199 u35 35) u82 82),Z2338,Z2338⟩,⟨Z3194,(R (R Z7088 u40 40) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z645 79),(R Z4806 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1482,Z5656,Z1482,Z1482⟩,⟨(R u49 Z2511 49),Z6434,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,(R (R Z7265 u40 40) u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z761 15),Z5062,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1813 u100 100),(R Z5802 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2775 u22 22),(R Z6710 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3602,(R (R Z7566 u88 88) u118 118),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3877,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1130,Z5251,Z1130,Z1130⟩,⟨(R u44 Z2152 44),Z6058,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3025 63),(R (R Z6952 u40 40) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4606 u102 102),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1366,(R Z5474 u102 102),Z1366,Z1366⟩,⟨Z2357,Z6242,Z2357,Z2357⟩,⟨(R Z3227 u118 118),(R Z7126 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z694,(R Z4841 u72 72),Z694,Z694⟩,⟨(R u86 Z1528 86),Z5696,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2546 49),(R Z6498 u35 35),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3415,Z7331,Z3415,Z3415⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5100,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1920 u102 102),Z5819,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2846 127),(R (R Z6752 u4 4) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3666,(R (R Z7657 u35 35) u52 52),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4042 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1187,(R Z5281 u102 102),Z1187,Z1187⟩,⟨(R u44 Z2199 44),(R Z6102 u82 82),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3075,(R Z7001 u35 35),Z3075,Z3075⟩⟩,⟨⟨(R u90 Z504 90),Z4688,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5495,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2378,Z6302,Z2378,Z2378⟩,⟨(R u127 Z3252 127),Z7162,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z714,(R (R Z4869 u72 72) u102 102),Z714,Z714⟩,⟨Z1553,Z5730,Z1553,Z1553⟩,⟨(R u113 Z2633 113),(R (R Z6595 u35 35) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3489,(R Z7497 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z952,Z5145,Z952,Z952⟩,⟨Z2004,Z5852,Z2004,Z2004⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R Z6802 u4 4) u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,⟨Z3737,(R (R Z7698 u35 35) u40 40),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3814,(R Z7812 u52 52),(R u65 Z28 65)⟩,⟨Z1016,Z5178,Z1016,Z1016⟩,⟨(R Z2104 u33 33),(R Z5978 u4 4),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2961,(R (R Z6856 u4 4) u40 40),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z344 79),Z4360,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1265 90),Z5307,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 (R Z2265 u12 12) 44),(R Z6158 u52 52),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u127 Z3151 127),(R Z7042 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4777 u72 72),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u76 Z1440 76),(R Z5622 u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6387 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3291 127),(R Z7230 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4892 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1656 u88 88),(R Z5789 u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2707 49),(R Z6662 u52 52),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3561,(R (R Z7546 u40 40) u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3856,(R (R Z7852 u52 52) u118 118),(R (R Z87 u82 82) u98 98)⟩,⟨(R u86 Z1057 86),Z5220,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2136,Z6031,Z2136,Z2136⟩,⟨Z3003,(R Z6899 u118 118),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z434 65),Z4540,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5452,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2342,(R (R Z6207 u40 40) u82 82),Z2342,Z2342⟩,⟨Z3198,(R (R Z7093 u88 88) u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z656 79),(R Z4810 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1494,Z5661,Z1494,Z1494⟩,⟨(R u113 Z2525 113),Z6446,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3341,(R (R Z7272 u40 40) u82 82),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z768 15),Z5068,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1871,(R Z5806 u102 102),Z1871,Z1871⟩,⟨(R Z2779 u22 22),(R Z6723 u4 4),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3616,(R Z7604 u35 35),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3881,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1142,(R Z5259 u102 102),Z1142,Z1142⟩,⟨(R u34 Z2156 34),Z6071,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u127 Z3045 127),(R (R Z6957 u88 88) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z4616 u102 102),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1375,(R Z5478 u102 102),Z1375,Z1375⟩,⟨Z2361,(R Z6259 u35 35),Z2361,Z2361⟩,⟨(R u63 Z3234 63),(R Z7144 u35 35),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z702,(R Z4847 u72 72),Z702,Z702⟩,⟨(R u86 Z1534 86),Z5707,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2550 49),Z6530,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3428,(R Z7350 u52 52),Z3428,Z3428⟩⟩,⟨⟨(R Z887 u22 22),Z5120,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u34 Z1930 34),Z5827,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u127 Z2852 127),(R (R (R Z6761 u4 4) u52 52) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3682,(R Z7664 u52 52),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z258,(R Z4154 u102 102),Z258,Z258⟩,⟨Z1191,Z5285,Z1191,Z1191⟩,⟨Z2231,Z6110,Z2231,Z2231⟩,⟨Z3101,(R Z7009 u40 40),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z531 15),Z4732,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1422 90),Z5499,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2386,Z6326,Z2386,Z2386⟩,⟨(R u127 Z3257 127),(R Z7171 u52 52),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z718,(R (R Z4873 u72 72) u102 102),Z718,Z718⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5736,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2645,Z6606,Z2645,Z2645⟩,⟨Z3496,(R Z7504 u88 88),Z3496,Z3496⟩⟩,⟨⟨Z963,(R Z5158 u102 102),Z963,Z963⟩,⟨Z2010,Z5864,Z2010,Z2010⟩,⟨Z2912,(R (R Z6809 u4 4) u35 35),Z2912,Z2912⟩,⟨Z3742,(R Z7727 u52 52),Z3742,Z3742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R (R (R Z7779 u35 35) u40 40) u52 52),(R u1 Z12 1)⟩,⟨Z969,(R Z5163 u102 102),Z969,Z969⟩,⟨Z2028,(R Z5887 u82 82),Z2028,Z2028⟩,⟨(R u49 Z2930 49),(R Z6821 u4 4),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u86 Z290 86),Z4172,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1202,Z5295,Z1202,Z1202⟩,⟨(R Z2240 u108 108),Z6126,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3115,Z7015,Z3115,Z3115⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4759 u72 72) u102 102),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1429,Z5507,Z1429,Z1429⟩,⟨(R Z2396 u102 102),Z6346,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3264,(R (R Z7195 u40 40) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z726 15),(R Z4879 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1606,Z5742,Z1606,Z1606⟩,⟨Z2686,(R Z6622 u118 118),Z2686,Z2686⟩,⟨Z3517,(R (R Z7515 u40 40) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,(R (R Z7821 u40 40) u118 118),(R u65 Z34 65)⟩,⟨(R Z1021 u88 88),Z5191,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2110,(R Z5999 u4 4),Z2110,Z2110⟩,⟨(R Z2988 u26 26),(R (R (R Z6867 u4 4) u40 40) u118 118),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R (R Z376 u4 4) u40 40),Z4444,(R (R Z376 u4 4) u40 40),(R (R Z376 u4 4) u40 40)⟩,⟨Z1287,Z5312,Z1287,Z1287⟩,⟨Z2319,(R Z6170 u82 82),Z2319,Z2319⟩,⟨(R u127 Z3163 127),(R Z7059 u35 35),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4782 u72 72),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1468,Z5635,Z1468,Z1468⟩,⟨Z2495,(R Z6399 u88 88),Z2495,Z2495⟩,⟨(R u127 Z3296 127),(R (R Z7245 u52 52) u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4899 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 (R u34 Z1723 34) 36),(R Z5794 u102 102),(R u36 (R u34 Z1723 34) 36),(R u36 (R u34 Z1723 34) 36)⟩,⟨(R u113 Z2744 113),(R Z6694 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3589,(R Z7553 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5240,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u34 Z2145 34),Z6042,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3008,(R (R Z6910 u40 40) u82 82),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z447 65),Z4552,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,Z5458,Z1341,Z1341⟩,⟨Z2348,(R (R Z6223 u52 52) u82 82),Z2348,Z2348⟩,⟨Z3213,(R Z7111 u40 40),Z3213,Z3213⟩⟩,⟨⟨Z669,(R (R Z4829 u72 72) u102 102),Z669,Z669⟩,⟨Z1503,(R Z5677 u102 102),Z1503,Z1503⟩,⟨(R u113 Z2531 113),(R Z6466 u40 40),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,(R (R Z7287 u52 52) u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5090,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1896 u33 33),(R Z5811 u102 102),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u63 Z2815 63),(R Z6737 u4 4),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3632,(R Z7617 u40 40),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3992 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1167,Z5264,Z1167,Z1167⟩,⟨(R (R Z2183 u98 98) u108 108),Z6087,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u127 Z3057 127),Z6974,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4660,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1390,Z5486,Z1390,Z1390⟩,⟨Z2366,Z6278,Z2366,Z2366⟩,⟨(R u63 Z3241 63),Z7151,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z707,(R Z4853 u72 72),Z707,Z707⟩,⟨(R u90 Z1539 90),(R Z5721 u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2607 49),(R Z6579 u35 35),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3458,(R Z7392 u52 52),Z3458,Z3458⟩⟩,⟨⟨Z938,Z5134,Z938,Z938⟩,⟨(R u34 Z1942 34),Z5844,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R (R Z2882 u40 40) u52 52),(R Z6775 u4 4),(R (R Z2882 u40 40) u52 52),(R (R Z2882 u40 40) u52 52)⟩,⟨Z3703,(R Z7672 u40 40),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R (R Z7796 u35 35) u118 118),(R u65 Z21 65)⟩,⟨Z975,Z5168,Z975,Z975⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R Z5959 u4 4),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u113 Z2946 113),(R (R Z6827 u4 4) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4246,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1248,Z5300,Z1248,Z1248⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6139,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R Z3121 u108 108),(R Z7021 u40 40),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4767 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1433 90),Z5591,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2400 u102 102),(R (R Z6367 u35 35) u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3268 63),(R (R Z7207 u82 82) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4885 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1628,Z5746,Z1628,Z1628⟩,⟨Z2695,(R Z6631 u40 40),Z2695,Z2695⟩,⟨Z3538,(R (R (R Z7532 u35 35) u40 40) u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3832,(R (R (R Z7830 u40 40) u52 52) u118 118),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z1044 u22 22),Z5211,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2121,(R Z6015 u4 4),Z2121,Z2121⟩,⟨Z2992,(R (R (R Z6881 u4 4) u52 52) u118 118),Z2992,Z2992⟩⟩,⟨⟨Z406,(R Z4517 u102 102),Z406,Z406⟩,⟨(R u90 Z1320 90),Z5440,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2329,(R Z6186 u82 82),Z2329,Z2329⟩,⟨Z3175,(R Z7083 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z621 15),(R Z4802 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1473,Z5648,Z1473,Z1473⟩,⟨(R Z2505 u108 108),Z6418,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3300 127),(R (R (R Z7262 u35 35) u52 52) u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4903 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1809,(R Z5799 u102 102),Z1809,Z1809⟩,⟨Z2764,(R (R Z6702 u52 52) u118 118),Z2764,Z2764⟩,⟨Z3595,(R Z7563 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),Z5246,(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R u44 Z2149 44),Z6050,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3012,(R Z6929 u52 52),Z3012,Z3012⟩⟩,⟨⟨Z455,(R Z4596 u102 102),Z455,Z455⟩,⟨Z1361,Z5462,Z1361,Z1361⟩,⟨Z2353,(R Z6231 u82 82),Z2353,Z2353⟩,⟨(R Z3224 u118 118),(R Z7119 u35 35),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z689,(R Z4837 u72 72),Z689,Z689⟩,⟨(R (R Z1522 u22 22) u26 26),Z5690,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2537 113),(R Z6486 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3397,(R (R Z7292 u82 82) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5096,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1917,(R Z5815 u102 102),Z1917,Z1917⟩,⟨(R u127 Z2837 127),(R Z6747 u4 4),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3641,(R Z7631 u52 52),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4028 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1179 u88 88),(R Z5278 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2189,(R Z6095 u118 118),Z2189,Z2189⟩,⟨Z3068,(R Z6980 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u76 Z500 76),Z4676,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1401,Z5491,Z1401,Z1401⟩,⟨Z2370,Z6290,Z2370,Z2370⟩,⟨(R u127 Z3248 127),(R Z7157 u40 40),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z711,(R Z4857 u72 72),Z711,Z711⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5725,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2623 113),(R (R Z6591 u35 35) u52 52),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3465,(R Z7465 u52 52),Z3465,Z3465⟩⟩,⟨⟨Z949,Z5141,Z949,Z949⟩,⟨(R (R Z1999 u35 35) u40 40),Z5849,(R (R Z1999 u35 35) u40 40),(R (R Z1999 u35 35) u40 40)⟩,⟨Z2891,(R (R (R Z6797 u4 4) u35 35) u88 88),Z2891,Z2891⟩,⟨Z3730,Z7684,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R Z7802 u40 40),(R u65 Z25 65)⟩,⟨Z1004,Z5175,Z1004,Z1004⟩,⟨Z2083,(R Z5971 u4 4),Z2083,Z2083⟩,⟨(R u113 Z2955 113),(R (R (R Z6849 u4 4) u35 35) u40 40),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4344,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1260 u26 26),Z5304,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2254 44),Z6147,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3127 63),(R (R Z7034 u52 52) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4773 u72 72),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u76 Z1437 76),Z5605,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6378 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),(R (R Z7218 u35 35) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4889 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1653 u88 88),Z5750,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2699 u100 100),(R (R Z6647 u40 40) u118 118),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3555,(R Z7542 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3848,(R Z7842 u118 118),(R u65 Z62 65)⟩,⟨(R u86 Z1051 86),Z5217,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2133,(R (R Z6023 u4 4) u118 118),Z2133,Z2133⟩,⟨(R u90 Z2998 90),Z6889,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z420 1),Z4528,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u90 Z1327 90),Z5447,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2339,(R Z6202 u82 82),Z2339,Z2339⟩,⟨Z3195,(R Z7089 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z646 79),(R Z4807 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1490,Z5658,Z1490,Z1490⟩,⟨(R u49 Z2515 49),Z6435,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3325,(R Z7268 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z762 15),(R Z5064 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1814 u100 100),(R Z5803 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2776 u22 22),(R Z6711 u118 118),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3613,(R Z7597 u35 35),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3878,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1133,Z5254,Z1133,Z1133⟩,⟨(R u34 Z2153 34),(R Z6066 u35 35),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u63 Z3036 63),(R Z6953 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z4609 u102 102),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1367,(R Z5475 u102 102),Z1367,Z1367⟩,⟨Z2358,Z6246,Z2358,Z2358⟩,⟨(R Z3228 u118 118),(R Z7137 u35 35),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z695,(R Z4842 u72 72),Z695,Z695⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5703,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6510,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3417,(R Z7336 u40 40),Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5101,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1922 u102 102),Z5820,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2847 127),(R (R (R Z6755 u4 4) u35 35) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3668,(R Z7659 u35 35),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z244,(R Z4044 u72 72),Z244,Z244⟩,⟨Z1188,(R Z5282 u102 102),Z1188,Z1188⟩,⟨(R Z2215 u35 35),(R Z6103 u82 82),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R u44 Z3087 44),(R (R Z7002 u35 35) u40 40),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u90 Z505 90),Z4692,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5496,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2380,(R Z6315 u35 35),Z2380,Z2380⟩,⟨(R u127 Z3253 127),(R Z7167 u52 52),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z715,(R (R Z4870 u72 72) u102 102),Z715,Z715⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5732,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6598 u35 35),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3491,(R Z7500 u88 88),Z3491,Z3491⟩⟩,⟨⟨Z960,Z5146,Z960,Z960⟩,⟨Z2006,Z5853,Z2006,Z2006⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R (R Z6803 u4 4) u52 52) u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3738,(R Z7705 u40 40),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3816,(R Z7813 u118 118),(R u65 Z29 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5183,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2105 u33 33),(R Z5979 u4 4),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2965,(R (R Z6860 u4 4) u52 52),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z346 79),Z4361,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1267 90),Z5308,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2295,(R Z6159 u52 52),Z2295,Z2295⟩,⟨(R u127 Z3152 127),(R (R Z7044 u35 35) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4778 u72 72),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1447,(R Z5623 u102 102),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6390 u52 52) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3292 127),(R (R Z7231 u40 40) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4893 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1657 u88 88),(R Z5790 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2719 49),(R Z6666 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3572,(R (R Z7548 u40 40) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3858,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u86 Z1058 86),Z5221,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u44 (R u34 Z2138 34) 44),(R Z6034 u82 82),(R u44 (R u34 Z2138 34) 44),(R u44 (R u34 Z2138 34) 44)⟩,⟨(R u90 Z3004 90),(R (R Z6903 u82 82) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z437 65),Z4541,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5453,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2343,(R Z6210 u82 82),Z2343,Z2343⟩,⟨Z3200,(R Z7094 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z657 79),(R Z4811 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1495,Z5662,Z1495,Z1495⟩,⟨(R u113 Z2526 113),Z6450,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,(R (R Z7274 u40 40) u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5069,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1873,(R Z5807 u102 102),Z1873,Z1873⟩,⟨Z2806,(R (R Z6724 u4 4) u40 40),Z2806,Z2806⟩,⟨Z3617,Z7606,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3882,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1150,Z5260,Z1150,Z1150⟩,⟨Z2168,(R Z6075 u40 40),Z2168,Z2168⟩,⟨(R u127 Z3049 127),(R Z6962 u35 35),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4620 u102 102),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1376,(R Z5479 u102 102),Z1376,Z1376⟩,⟨Z2362,Z6262,Z2362,Z2362⟩,⟨(R u63 Z3235 63),(R Z7145 u40 40),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z703,(R Z4848 u72 72),Z703,Z703⟩,⟨(R u86 Z1535 86),(R Z5717 u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z6570 u35 35),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3451,(R (R Z7367 u35 35) u52 52),Z3451,Z3451⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5125,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u34 Z1931 34),Z5839,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2855,(R (R Z6765 u4 4) u88 88),Z2855,Z2855⟩,⟨Z3684,(R Z7665 u118 118),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z262,(R Z4156 u102 102),Z262,Z262⟩,⟨Z1192,Z5289,Z1192,Z1192⟩,⟨Z2235,(R Z6114 u88 88),Z2235,Z2235⟩,⟨Z3106,Z7010,Z3106,Z3106⟩⟩,⟨⟨(R Z536 u12 12),(R Z4751 u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5503,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2387,Z6334,Z2387,Z2387⟩,⟨(R u127 Z3259 127),(R Z7172 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z719,(R (R Z4874 u72 72) u102 102),Z719,Z719⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5737,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2678,Z6614,Z2678,Z2678⟩,⟨Z3498,(R (R Z7505 u40 40) u88 88),Z3498,Z3498⟩⟩,⟨⟨Z964,(R Z5159 u102 102),Z964,Z964⟩,⟨Z2013,Z5865,Z2013,Z2013⟩,⟨(R u49 Z2914 49),(R (R Z6811 u4 4) u40 40),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3745,(R (R Z7730 u52 52) u118 118),Z3745,Z3745⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3760,(R (R (R Z7780 u35 35) u40 40) u118 118),(R (R u1 Z18 1) u33 33)⟩,⟨Z970,(R Z5164 u102 102),Z970,Z970⟩,⟨Z2029,(R Z5943 u52 52),Z2029,Z2029⟩,⟨(R u49 Z2932 49),(R (R Z6822 u4 4) u40 40),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4212,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1204 u22 22),Z5296,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2241,(R Z6134 u35 35),Z2241,Z2241⟩,⟨(R Z3118 u108 108),(R Z7018 u40 40),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4764 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u76 Z1430 76),Z5508,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2397,(R Z6350 u88 88),Z2397,Z2397⟩,⟨(R u63 Z3265 63),(R (R Z7203 u82 82) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4881 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1617,Z5743,Z1617,Z1617⟩,⟨Z2688,(R Z6623 u118 118),Z2688,Z2688⟩,⟨Z3521,(R Z7518 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3829,(R Z7822 u40 40),Z35⟩,⟨(R (R Z1022 u82 82) u88 88),Z5192,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2112,(R (R Z6003 u4 4) u40 40),Z2112,Z2112⟩,⟨(R Z2989 u26 26),(R (R Z6868 u4 4) u40 40),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z377 u40 40),Z4470,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u90 Z1315 90),Z5432,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2326,(R Z6174 u82 82),Z2326,Z2326⟩,⟨(R u127 Z3164 127),(R Z7061 u40 40),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4783 u72 72),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1469,Z5636,Z1469,Z1469⟩,⟨(R Z2502 u108 108),Z6402,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3297 127),(R (R Z7257 u35 35) u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4900 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 (R u34 Z1725 34) 36),(R Z5796 u102 102),(R u36 (R u34 Z1725 34) 36),(R u36 (R u34 Z1725 34) 36)⟩,⟨(R u113 Z2745 113),(R Z6695 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3591,(R Z7556 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z5243,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2146,Z6043,Z2146,Z2146⟩,⟨(R u90 Z3009 90),(R (R Z6914 u52 52) u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4592 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1343,Z5459,Z1343,Z1343⟩,⟨Z2350,(R (R Z6226 u82 82) u118 118),Z2350,Z2350⟩,⟨Z3215,Z7112,Z3215,Z3215⟩⟩,⟨⟨Z671,(R Z4831 u72 72),Z671,Z671⟩,⟨Z1504,(R Z5678 u102 102),Z1504,Z1504⟩,⟨(R u113 Z2532 113),Z6470,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3393,(R (R Z7288 u82 82) u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z794 79),Z5091,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1897 u33 33),(R Z5812 u102 102),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u63 Z2824 63),(R (R Z6739 u4 4) u35 35),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3635,Z7622,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4008 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1168,Z5265,Z1168,Z1168⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z6090 u52 52),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u127 Z3061 127),(R Z6975 u40 40),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4664,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1392,Z5488,Z1392,Z1392⟩,⟨Z2367,(R Z6282 u52 52),Z2367,Z2367⟩,⟨(R u63 Z3244 63),(R Z7152 u40 40),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z708,(R Z4854 u72 72),Z708,Z708⟩,⟨(R u86 Z1541 86),(R Z5722 u102 102),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2609 49),(R Z6586 u35 35),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3460,(R (R Z7395 u52 52) u118 118),Z3460,Z3460⟩⟩,⟨⟨Z939,Z5136,Z939,Z939⟩,⟨(R u34 Z1943 34),Z5846,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R Z2883 u40 40),(R (R Z6776 u4 4) u52 52),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3704,(R Z7676 u118 118),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R Z7799 u40 40),(R u65 Z22 65)⟩,⟨Z981,Z5172,Z981,Z981⟩,⟨(R (R Z2080 u72 72) u102 102),(R (R Z5962 u4 4) u82 82),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u113 Z2947 113),(R Z6828 u4 4),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4328,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1256 u26 26),Z5301,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u44 Z2248 44),(R Z6142 u40 40),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3122 u108 108),(R Z7025 u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4769 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 (R u76 Z1434 76) 90),(R Z5599 u102 102),(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6370 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),(R (R (R Z7208 u40 40) u82 82) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4886 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1629,Z5747,Z1629,Z1629⟩,⟨(R Z2696 u100 100),(R Z6639 u40 40),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3540,(R (R (R Z7536 u35 35) u52 52) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3842,(R (R Z7831 u40 40) u52 52),(R u1 Z43 1)⟩,⟨(R Z1045 u22 22),(R Z5213 u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2128,(R (R Z6018 u4 4) u52 52),Z2128,Z2128⟩,⟨Z2994,(R (R Z6882 u4 4) u52 52),Z2994,Z2994⟩⟩,⟨⟨(R u1 Z408 1),(R Z4518 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1321 90),Z5443,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2330,(R Z6190 u82 82),Z2330,Z2330⟩,⟨Z3177,(R Z7084 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4804 u72 72) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1478,(R Z5654 u102 102),Z1478,Z1478⟩,⟨(R u49 Z2509 49),(R Z6422 u40 40),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3316,(R (R (R Z7263 u35 35) u82 82) u118 118),Z3316,Z3316⟩⟩,⟨⟨Z758,Z5058,Z758,Z758⟩,⟨Z1810,(R Z5800 u102 102),Z1810,Z1810⟩,⟨Z2767,(R (R Z6703 u52 52) u118 118),Z2767,Z2767⟩,⟨Z3596,(R (R (R Z7564 u52 52) u88 88) u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z5247,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R u44 (R u34 Z2150 34) 44),Z6054,(R u44 (R u34 Z2150 34) 44),(R u44 (R u34 Z2150 34) 44)⟩,⟨Z3018,(R Z6947 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z459,(R Z4600 u102 102),Z459,Z459⟩,⟨Z1363,Z5463,Z1363,Z1363⟩,⟨Z2355,Z6234,Z2355,Z2355⟩,⟨(R Z3225 u118 118),Z7120,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z690,(R Z4838 u72 72),Z690,Z690⟩,⟨(R (R Z1525 u22 22) u26 26),Z5691,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2540 113),(R Z6487 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3399,(R (R Z7313 u40 40) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5098,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1918 u102 102),(R Z5816 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2840 127),(R (R Z6748 u4 4) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3661,(R Z7632 u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4036 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1180 u88 88),(R Z5279 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2192 44),Z6098,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3071,(R Z6985 u40 40),Z3071,Z3071⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z4680,(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1403,Z5492,Z1403,Z1403⟩,⟨Z2375,(R Z6294 u88 88),Z2375,Z2375⟩,⟨(R u127 Z3249 127),Z7159,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z712,(R Z4858 u72 72),Z712,Z712⟩,⟨(R u90 Z1545 90),Z5728,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2624 113),(R (R Z6592 u35 35) u52 52),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3467,(R Z7488 u118 118),Z3467,Z3467⟩⟩,⟨⟨Z950,Z5143,Z950,Z950⟩,⟨(R Z2001 u40 40),Z5850,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2902,(R (R Z6798 u4 4) u88 88),Z2902,Z2902⟩,⟨Z3733,(R (R Z7685 u52 52) u118 118),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3810,(R Z7805 u52 52),(R u65 Z26 65)⟩,⟨Z1005,Z5176,Z1005,Z1005⟩,⟨Z2084,(R (R Z5974 u4 4) u88 88),Z2084,Z2084⟩,⟨(R u113 Z2956 113),(R (R (R Z6853 u4 4) u35 35) u52 52),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4356,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1262 90),Z5305,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6154,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u63 Z3128 63),(R Z7036 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4775 u72 72) u102 102),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1438,(R Z5618 u102 102),Z1438,Z1438⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6379 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3273 63),(R (R Z7220 u40 40) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4890 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1654 u88 88),Z5751,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2700,(R Z6651 u40 40),Z2700,Z2700⟩,⟨Z3557,(R (R Z7543 u52 52) u88 88),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3849,(R (R Z7849 u52 52) u118 118),(R u65 Z63 65)⟩,⟨(R u86 Z1052 86),Z5218,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2134,(R Z6027 u4 4),Z2134,Z2134⟩,⟨(R u90 Z3001 90),Z6893,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u1 Z423 1),Z4532,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1330 90),Z5450,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2340,(R Z6203 u82 82),Z2340,Z2340⟩,⟨Z3196,(R Z7091 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z647 79),(R Z4808 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1491,Z5659,Z1491,Z1491⟩,⟨(R u49 Z2518 49),(R Z6438 u52 52),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,(R (R Z7269 u52 52) u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z766 15),Z5066,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1815 u100 100),(R Z5804 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2777 u22 22),(R (R Z6717 u4 4) u88 88),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3614,(R Z7599 u35 35),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3879,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1136,Z5255,Z1136,Z1136⟩,⟨(R u34 Z2154 34),(R Z6067 u35 35),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u63 Z3037 63),(R Z6955 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4612 u102 102),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1369,(R Z5476 u102 102),Z1369,Z1369⟩,⟨Z2359,Z6250,Z2359,Z2359⟩,⟨(R Z3229 u118 118),(R (R Z7142 u35 35) u52 52),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z696,(R Z4845 u72 72),Z696,Z696⟩,⟨(R u90 Z1532 90),Z5704,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2548 49),Z6518,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3418,Z7339,Z3418,Z3418⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5116,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1923,Z5823,Z1923,Z1923⟩,⟨(R u127 Z2849 127),(R (R (R Z6757 u4 4) u40 40) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3670,(R Z7660 u40 40),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z247,(R Z4045 u72 72),Z247,Z247⟩,⟨Z1189,(R Z5283 u102 102),Z1189,Z1189⟩,⟨Z2229,Z6106,Z2229,Z2229⟩,⟨(R Z3093 u52 52),(R (R Z7006 u35 35) u52 52),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z512,Z4716,Z512,Z512⟩,⟨(R (R Z1420 u12 12) u26 26),Z5497,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2381,Z6318,Z2381,Z2381⟩,⟨(R u127 Z3254 127),(R Z7168 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z716,(R (R Z4871 u72 72) u102 102),Z716,Z716⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5734,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),(R Z6599 u35 35),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3493,(R Z7501 u88 88),Z3493,Z3493⟩⟩,⟨⟨Z961,Z5147,Z961,Z961⟩,⟨Z2007,Z5858,Z2007,Z2007⟩,⟨(R Z2910 u88 88),(R (R (R Z6804 u4 4) u88 88) u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3739,(R (R Z7715 u40 40) u52 52),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3817,(R (R Z7815 u52 52) u118 118),(R u65 Z30 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5186,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2107 u33 33),(R Z5983 u4 4),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2971,(R (R Z6861 u4 4) u118 118),Z2971,Z2971⟩⟩,⟨⟨(R Z349 u72 72),Z4364,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u90 Z1268 90),Z5309,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2300,(R Z6162 u118 118),Z2300,Z2300⟩,⟨(R u127 Z3153 127),(R (R Z7046 u40 40) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4779 u72 72),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1452,(R Z5624 u102 102),Z1452,Z1452⟩,⟨Z2454,(R (R Z6394 u88 88) u118 118),Z2454,Z2454⟩,⟨(R u127 Z3293 127),(R (R Z7235 u52 52) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4894 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5791 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),Z6670,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3575,(R (R (R Z7549 u40 40) u52 52) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3859,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1059 86),Z5235,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u44 Z2140 44),(R Z6035 u82 82),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3005,(R Z6905 u82 82),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z440 65),Z4544,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5455 u102 102),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2344,(R Z6218 u82 82),Z2344,Z2344⟩,⟨Z3201,(R Z7098 u35 35),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z658 79),(R Z4812 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1496,(R Z5673 u102 102),Z1496,Z1496⟩,⟨(R u113 Z2527 113),(R Z6458 u35 35),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3376,(R (R (R Z7275 u40 40) u52 52) u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z787 79),Z5070,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1892 u33 33),(R Z5808 u102 102),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u63 Z2808 63),(R (R Z6728 u4 4) u52 52),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3618,Z7608,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3884,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1153,Z5261,Z1153,Z1153⟩,⟨Z2169,Z6078,Z2169,Z2169⟩,⟨(R u127 Z3050 127),(R Z6964 u40 40),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4624,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1382,(R Z5480 u102 102),Z1382,Z1382⟩,⟨Z2363,Z6263,Z2363,Z2363⟩,⟨(R u63 Z3237 63),Z7148,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z704,(R (R Z4850 u72 72) u102 102),Z704,Z704⟩,⟨Z1536,(R Z5718 u102 102),Z1536,Z1536⟩,⟨(R u113 Z2569 113),(R Z6571 u35 35),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3452,(R Z7374 u52 52),Z3452,Z3452⟩⟩,⟨⟨Z917,Z5127,Z917,Z917⟩,⟨Z1933,Z5840,Z1933,Z1933⟩,⟨Z2859,(R Z6767 u4 4),Z2859,Z2859⟩,⟨Z3686,(R Z7667 u40 40),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R Z270 u22 22),Z4160,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1199,Z5290,Z1199,Z1199⟩,⟨(R Z2236 u108 108),(R Z6115 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3108,Z7012,Z3108,Z3108⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4753 u72 72),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u90 Z1424 90),Z5504,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2390,(R Z6338 u52 52),Z2390,Z2390⟩,⟨(R u127 Z3260 127),(R (R Z7179 u35 35) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z720,(R (R Z4875 u72 72) u102 102),Z720,Z720⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5739,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2680,Z6615,Z2680,Z2680⟩,⟨Z3500,(R (R Z7509 u52 52) u88 88),Z3500,Z3500⟩⟩,⟨⟨Z965,(R Z5160 u102 102),Z965,Z965⟩,⟨Z2024,Z5871,Z2024,Z2024⟩,⟨(R u49 Z2920 49),(R Z6817 u4 4),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3746,(R Z7731 u52 52),Z3746,Z3746⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33411 ok33411)
