import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s36565 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105597) (lf 9003074060844199149628) (lf 57349)) (node (lf 4362346521) (lf 981891932425502760) (lf 4362346521) (lf 4362346521)) (node (lf 1135012671898730652) (lf 1080949679992438812) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 108203214782563847118569510) (lf 6272631650169745866760) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 756688309476966532) (lf 3260715) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128105521160357) (lf 981901280086278228) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928820162573) (lf 8043708250025619996712) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091627) (lf 8707610877302113878028) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161191059) (lf 3473751) (lf 14161191059) (lf 14161191059)) (node (lf 133603213631667) (lf 954863182198259728) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045589) (lf 8855419040162426601526) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250681444) (lf 8707800032884510294036) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1946378259) (lf 107212584452112) (lf 1946378259) (lf 1946378259)) (node (lf 16711622839) (lf 83567984345112) (lf 16711622839) (lf 16711622839)) (node (lf 12839492372788972978204) (lf 9298122896727891165262) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 16980598971) (lf 129753513033766) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597575) (lf 3350935) (lf 127557308317776) (lf 1597575)) (node (lf 1351717) (lf 100066497495094) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 8855301932278463594524) (lf 614467) (lf 614467)) (node (lf 66528037642281) (lf 93467615510536) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624254603) (lf 3211577) (lf 13624254603) (lf 13624254603)) (node (lf 3020251173) (lf 702645106632753168) (lf 3020251173) (lf 3020251173)) (node (lf 114912858267791) (lf 1080966172666970156) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194319) (lf 7674692288364302270476) (lf 16175194319) (lf 16175194319))) (node (node (lf 10268876947) (lf 3162467) (lf 10268876947) (lf 10268876947)) (node (lf 12416491669) (lf 1135012667535654928) (lf 12416491669) (lf 12416491669)) (node (lf 16577650899) (lf 981890277923455040) (lf 16577650899) (lf 16577650899)) (node (lf 16980549845) (lf 8707628904894762926116) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129237020685) (lf 119859854393360) (lf 51129237020685) (lf 51129237020685)) (node (lf 136901614182553) (lf 8043618169236979400728) (lf 136901614182553) (lf 136901614182553)) (node (lf 2105565) (lf 9298239996915272777818) (lf 2105565) (lf 2105565)) (node (lf 114852675792889672658419804) (lf 114360618450986) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11074084997) (lf 3375385) (lf 8560226107782356140102) (lf 11074084997)) (node (lf 100616656707719) (lf 105564055633984) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035941177349128326) (lf 9298275991627431346204) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117024664621449384) (lf 114358336749576) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 81000834017453136398098442) (lf 3162439) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 59926403915789) (lf 864776894657298448) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465169) (lf 954876376337989676) (lf 5436465169) (lf 5436465169)) (node (lf 132507192107241) (lf 8117504218126684389388) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268893331) (lf 3441009) (lf 10268893331) (lf 10268893331)) (node (lf 93696104730989123407855638) (lf 981902372551442448) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136353804877976) (lf 9150548936441364922432) (lf 136353804877976) (lf 136353804877976)) (node (lf 16577650871) (lf 9002857874867945439268) (lf 16577650871) (lf 16577650871))) (node (node (lf 103914654638221) (lf 963859940656201752) (lf 103914654638221) (lf 103914654638221)) (node (lf 138001394393243) (lf 1134990677303197720) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876163) (lf 11946156082) (lf 1876163) (lf 1876163)) (node (lf 139104664527037) (lf 129754318340146) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 11208417415) (lf 3522847) (lf 9003074085033454960744) (lf 11208417415)) (node (lf 3825541157) (lf 117658683621452) (lf 3825541157) (lf 3825541157)) (node (lf 99740291233317385788735498) (lf 8855256902879259574312) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 9003056017858387312648) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973577) (lf 3440975) (lf 1140973577) (lf 1140973577)) (node (lf 7583670289) (lf 1080956277062172688) (lf 7583670289) (lf 7583670289)) (node (lf 102158438020456222074355730) (lf 1135039055815114796) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679219) (lf 101165002326036) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330428900450345598984) (lf 3187075) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35737953558569) (lf 9150287705672744402968) (lf 35737953558569) (lf 35737953558569)) (node (lf 1126020867820175514) (lf 1080981565829988428) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 17249018101) (lf 9003056033251550101540) (lf 17249018101) (lf 17249018101))) (node (node (lf 221207) (lf 927848736091652124) (lf 221207) (lf 221207)) (node (lf 68723570860061) (lf 9298239960631389061144) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852630117) (lf 1062977062656868415) (lf 7852630117) (lf 7852630117)) (node (lf 115457138689183988937637950) (lf 8707800052675719594040) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 155655) (lf 17249018049) (lf 120959567364166) (lf 155655)) (node (lf 1319069) (lf 10939367468) (lf 1319069) (lf 1319069)) (node (lf 1581121) (lf 7822239228152575868956) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 90169080578056) (lf 15638257831) (lf 15638257831))) (node (node (lf 92369178402950) (lf 3244337) (lf 92369178402950) (lf 92369178402950)) (node (lf 1044936279962468516) (lf 1135023667417153620) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1695823) (lf 9150666016837537234984) (lf 1695823) (lf 1695823)) (node (lf 131957302051044) (lf 7674611223571009454092) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 14161240211) (lf 3391835) (lf 14161240211) (lf 14161240211)) (node (lf 12416606373) (lf 864793387331960848) (lf 12416606373) (lf 12416606373)) (node (lf 16443416787) (lf 7822284280641524072506) (lf 16443416787) (lf 16443416787)) (node (lf 13724936103172250566740) (lf 6936723459416915230756) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10537361555) (lf 10939105296) (lf 10537361555) (lf 10537361555)) (node (lf 101717107875993) (lf 1116976278525018136) (lf 101717107875993) (lf 101717107875993)) (node (lf 139103053766869) (lf 9298239990318203011150) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846250171) (lf 8707800042780114944038) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335443) (lf 3293453) (lf 127557442535506) (lf 1335443)) (node (lf 10773348921001831055364) (lf 954870335600754742) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1728707) (lf 954848888547278876) (lf 1728707) (lf 1728707)) (node (lf 136905372803303) (lf 8117369107938839773192) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624369291) (lf 3440955) (lf 13624369291) (lf 13624369291)) (node (lf 59926403964965) (lf 837753097467133968) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532717199) (lf 954868679756480556) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911055) (lf 111060070252556) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537345173) (lf 3342691) (lf 10537345173) (lf 10537345173)) (node (lf 16443220133) (lf 131948912148496) (lf 16443220133) (lf 16443220133)) (node (lf 16577650839) (lf 7822347334334842257472) (lf 16577650839) (lf 16577650839)) (node (lf 8121147495) (lf 101166076067876) (lf 8121147495) (lf 8121147495))) (node (node (lf 85837127663781805736280076) (lf 138551552344080) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064487963) (lf 7600923333064909127704) (lf 33539064487963) (lf 33539064487963)) (node (lf 2105505) (lf 1044909887320743944) (lf 2105505) (lf 2105505)) (node (lf 114852675792886373586534460) (lf 129753781469226) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 738671712145571973) (lf 3490073) (lf 8707809067571555745862) (lf 738671712145571973)) (node (lf 15503646887) (lf 963877535526600768) (lf 15503646887) (lf 15503646887)) (node (lf 5436399625) (lf 92364077367336) (lf 5436399625) (lf 5436399625)) (node (lf 7315742795) (lf 129751499767816) (lf 7315742795) (lf 7315742795))) (node (node (lf 85771370446980) (lf 3408201) (lf 85771370446980) (lf 85771370446980)) (node (lf 16040419471) (lf 981870486713761808) (lf 16040419471) (lf 16040419471)) (node (lf 62127843418129) (lf 1117005965339246636) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057856721) (lf 8707854071681992327180) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282159251) (lf 3228021) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669491) (lf 1080983764853276688) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357895706) (lf 9298276011418640646208) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528306077753) (lf 115459727441956) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121508719730837) (lf 1080971123154092056) (lf 121508719730837) (lf 121508719730837)) (node (lf 138001260044443) (lf 8855364980474223640600) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892547) (lf 13288333382) (lf 1892547) (lf 1892547)) (node (lf 9445872513900345131196) (lf 108863999754296) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1122313) (lf 3260709) (lf 1122313) (lf 1122313)) (node (lf 57728185999397) (lf 131952334995532) (lf 57728185999397) (lf 57728185999397)) (node (lf 981897982089117834) (lf 7822257249148155150376) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68726792478797) (lf 6272631652368769122316) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2214731785) (lf 3293521) (lf 2214731785) (lf 2214731785)) (node (lf 7583834129) (lf 102258474057744) (lf 7583834129) (lf 7583834129)) (node (lf 120410819158163) (lf 8043645207327418089526) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846332147) (lf 108861583835156) (lf 16846332147) (lf 16846332147))) (node (node (lf 12416393367) (lf 3416479) (lf 12416393367) (lf 12416393367)) (node (lf 66524279136297) (lf 6862945483724127797272) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605909) (lf 1117012562409111628) (lf 68725718605909) (lf 68725718605909)) (node (lf 141303956185273) (lf 97867675353126) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1319067) (lf 1080971123422527516) (lf 1319067) (lf 1319067)) (node (lf 68723570745373) (lf 756690504405811228) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443580645) (lf 6272523563778688778248) (lf 16443580645) (lf 16443580645)) (node (lf 2056439) (lf 9003056044246666379320) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 114362765934666) (lf 1106053)) (node (lf 303139) (lf 119859854393388) (lf 303139) (lf 303139)) (node (lf 141300197728441) (lf 837755297698627612) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577781927) (lf 8707601867903835865096) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033271307) (lf 3277107) (lf 5033271307) (lf 5033271307)) (node (lf 1044936279962452104) (lf 1135024766928781398) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100949364644900102929465414) (lf 927841584031383596) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 9002776796880513089548) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 3539291) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685041813) (lf 1135009369000722448) (lf 12685041813) (lf 12685041813)) (node (lf 14832803989) (lf 1116994970222952506) (lf 14832803989) (lf 14832803989)) (node (lf 16980549875) (lf 9002758795676143108132) (lf 16980549875) (lf 16980549875))) (node (node (lf 12550627475) (lf 107215269134352) (lf 12550627475) (lf 12550627475)) (node (lf 12953526425) (lf 7600878297068635340824) (lf 12953526425) (lf 12953526425)) (node (lf 14832803997) (lf 9150566961834990714964) (lf 14832803997) (lf 14832803997)) (node (lf 68727732084829) (lf 6936804527508742930474) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 872488965) (lf 3457297) (lf 129757136912476) (lf 872488965)) (node (lf 1026913085091496068) (lf 1135014320695902262) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302181895) (lf 1134992876326453276) (lf 5302181895) (lf 5302181895)) (node (lf 132506789388457) (lf 8560117987306438590472) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 15944059559941) (lf 3277117) (lf 15944059559941) (lf 15944059559941)) (node (lf 4094009381) (lf 963853888912556048) (lf 4094009381) (lf 4094009381)) (node (lf 1071971074416656526) (lf 1116998268757737516) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 70926084186217) (lf 127552744914956) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14295474325) (lf 3260777) (lf 14295474325) (lf 14295474325)) (node (lf 1098981675520901284) (lf 963883575726948368) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 16711868629) (lf 9298086860234290741312) (lf 16711868629) (lf 16711868629)) (node (lf 16712130803) (lf 8560118002699601379364) (lf 16712130803) (lf 16712130803))) (node (node (lf 103914386186389) (lf 107212584615960) (lf 103914386186389) (lf 103914386186389)) (node (lf 67623924949019) (lf 9150449835259330035736) (lf 67623924949019) (lf 67623924949019)) (node (lf 942181) (lf 1044912086343999500) (lf 942181) (lf 942181)) (node (lf 139105067180253) (lf 8707908131370195288106) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4764852231) (lf 3440925) (lf 8117504252211544850506) (lf 4764852231)) (node (lf 2751782949) (lf 1080969471201927232) (lf 2751782949) (lf 2751782949)) (node (lf 180325276237832) (lf 981877083783659560) (lf 180325276237832) (lf 180325276237832)) (node (lf 16040960235) (lf 8117459179931387346952) (lf 16040960235) (lf 16040960235))) (node (node (lf 10470137988) (lf 3162443) (lf 10470137988) (lf 10470137988)) (node (lf 15973302414) (lf 819747494782369808) (lf 15973302414) (lf 15973302414)) (node (lf 16107839694) (lf 1117009263874179116) (lf 16107839694) (lf 16107839694)) (node (lf 1153054011731837160) (lf 6789140490831622602772) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14429905047) (lf 3252619) (lf 14429905047) (lf 14429905047)) (node (lf 135801968418983) (lf 1135043453861691408) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139035) (lf 1117005965339246668) (lf 138003542139035) (lf 138003542139035)) (node (lf 13872528070710259417144) (lf 134151425392676) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 8117414157133615939732) (lf 89620667007004) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1126003273486385306) (lf 8855392002071987912728) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1925283) (lf 14764728412) (lf 1925283) (lf 1925283)) (node (lf 9445872510601273245884) (lf 120958627840056) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2751537157) (lf 3211559) (lf 2751537157) (lf 2751537157)) (node (lf 7046766601) (lf 138551552344140) (lf 7046766601) (lf 7046766601)) (node (lf 51132727140427) (lf 7822284270745919422504) (lf 51132727140427) (lf 51132727140427)) (node (lf 68726792429645) (lf 7305649320498383061004) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1543675923) (lf 3277139) (lf 1543675923) (lf 1543675923)) (node (lf 11289920813158002606098) (lf 116553870049296) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8043744303020015894674) (lf 954863182198439990) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880243) (lf 120956211920916) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268876937) (lf 3359103) (lf 10268876937) (lf 10268876937)) (node (lf 66524816023577) (lf 7895963151853741735960) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718605853) (lf 1135043453861691468) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056315) (lf 8707691956389057855526) (lf 2056315) (lf 2056315))) (node (node (lf 1269903) (lf 819747502097350696) (lf 1269903) (lf 1269903)) (node (lf 139101174472891) (lf 9297915703657241051164) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443547813) (lf 8117197971152999383048) (lf 16443547813) (lf 16443547813)) (node (lf 8658067577) (lf 115461338054716) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1597573) (lf 3260675) (lf 129755928952906) (lf 1597573)) (node (lf 1351843) (lf 131954482479148) (lf 1351843) (lf 1351843)) (node (lf 140750441906336) (lf 9297996768450533867548) (lf 140750441906336) (lf 140750441906336)) (node (lf 66528037642343) (lf 91268592222216) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5033517067) (lf 3424567) (lf 5033517067) (lf 5033517067)) (node (lf 90068884532266470469812234) (lf 1135026965952036954) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912858300615) (lf 1116992771199516716) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449960527) (lf 7305739392490930634764) (lf 7449960527) (lf 7449960527))) (node (node (lf 10182981044251920580612) (lf 3293533) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16443138197) (lf 963875879145439248) (lf 16443138197) (lf 16443138197)) (node (lf 12617996332616565440534) (lf 9298276008120105762874) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980582645) (lf 7305676355290286866468) (lf 16980582645) (lf 16980582645))) (node (node (lf 14698373275) (lf 116559171977232) (lf 14698373275) (lf 14698373275)) (node (lf 16711622809) (lf 9150404799263056248856) (lf 16711622809) (lf 16711622809)) (node (lf 778331) (lf 9298140915524447191126) (lf 778331) (lf 778331)) (node (lf 68727329366109) (lf 8560136020396645777450) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2483134469) (lf 3227925) (lf 134156257230956) (lf 2483134469)) (node (lf 10847144904496058220550) (lf 927848738104918074) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127007486173319) (lf 9150539909450900865052) (lf 127007486173319) (lf 127007486173319)) (node (lf 9150666052579048063144) (lf 8117414143935113560072) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 42334217707533) (lf 3440961) (lf 42334217707533) (lf 42334217707533)) (node (lf 7315365933) (lf 1134990677302771728) (lf 7315365933) (lf 7315365933)) (node (lf 5436465229) (lf 117653516156972) (lf 5436465229) (lf 5436465229)) (node (lf 7584194641) (lf 7748524300655548481548) (lf 7584194641) (lf 7584194641))) (node (node (lf 1677910023) (lf 3244397) (lf 1677910023) (lf 1677910023)) (node (lf 1098981675520786580) (lf 981901273039798288) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 16711868569) (lf 9150539929242110165056) (lf 16711868569) (lf 16711868569)) (node (lf 16577880279) (lf 7674692301558441803812) (lf 16577880279) (lf 16577880279))) (node (node (lf 121508719730843) (lf 89620398833688) (lf 121508719730843) (lf 121508719730843)) (node (lf 103916399648923) (lf 963853888912982040) (lf 103916399648923) (lf 103916399648923)) (node (lf 106994141370981130044981282) (lf 990873288258060308) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224719037) (lf 114361155321906) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11208302727) (lf 3359007) (lf 9003056054142271029322) (lf 11208302727)) (node (lf 2751782921) (lf 113260637044812) (lf 2751782921) (lf 2751782921)) (node (lf 99740291233317385855918146) (lf 7084369471799921393704) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943819) (lf 8117504215927661133832) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892706443) (lf 3342667) (lf 13892706443) (lf 13892706443)) (node (lf 3020234769) (lf 927833887449874448) (lf 3020234769) (lf 3020234769)) (node (lf 102158438020456222141603906) (lf 1080983764853276716) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1153054011597586640) (lf 93468420816916) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 18143619751945) (lf 3449251) (lf 18143619751945) (lf 18143619751945)) (node (lf 1107986675685277846) (lf 7084252369413516525592) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 138003407790235) (lf 1080980466318344268) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712130793) (lf 8560226089090658467876) (lf 16712130793) (lf 16712130793))) (node (node (lf 270363) (lf 878304192388087836) (lf 270363) (lf 270363)) (node (lf 35738222026781) (lf 8855401009271242670104) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876069) (lf 1044946171204460618) (lf 1876069) (lf 1876069)) (node (lf 1007727) (lf 7674737348549831868472) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2751668233) (lf 3326247) (lf 2751668233) (lf 2751668233)) (node (lf 101716168335497) (lf 1080977173353726030) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132458688525) (lf 954855485617045544) (lf 51132458688525) (lf 51132458688525)) (node (lf 110016382146554406048989228) (lf 9002749775282748817420) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5570453523) (lf 3490133) (lf 5570453523) (lf 5570453523)) (node (lf 16308953267) (lf 136347495268368) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 7896134305132256542774) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 7748524305053594992660) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12416458905) (lf 3473791) (lf 12416458905) (lf 12416458905)) (node (lf 11511308769138242289688) (lf 9297915701458217795608) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 68725718491165) (lf 9298113889528636407886) (lf 68725718491165) (lf 68725718491165)) (node (lf 8255135803) (lf 111061815083046) (lf 8255135803) (lf 8255135803))) (node (node (lf 2214830105) (lf 927848736896958504) (lf 2214830105) (lf 2214830105)) (node (lf 12953559197) (lf 927827290380140572) (lf 12953559197) (lf 12953559197)) (node (lf 7047274567) (lf 6936642379230459625480) (lf 7047274567) (lf 7047274567)) (node (lf 8658034753) (lf 134153036005436) (lf 8658034753) (lf 8658034753)))))) (node (node (node (node (node (lf 90117) (lf 17249050817) (lf 111063962566726) (lf 90117)) (node (lf 4362346513) (lf 1080971124227833896) (lf 4362346513) (lf 4362346513)) (node (lf 532543) (lf 1116978477548273692) (lf 532543) (lf 532543)) (node (lf 16040927463) (lf 6567779555349635563528) (lf 16040927463) (lf 16040927463))) (node (node (lf 83572078723204) (lf 3309867) (lf 83572078723204) (lf 83572078723204)) (node (lf 128104447385737) (lf 1080980471888609364) (lf 128104447385737) (lf 128104447385737)) (node (lf 59929625468941) (lf 8855364989270316662824) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104396091621) (lf 6789167508031340363788) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12013723795) (lf 3490135) (lf 12013723795) (lf 12013723795)) (node (lf 133603213598867) (lf 981884780365135888) (lf 133603213598867) (lf 133603213598867)) (node (lf 1531287651155091538) (lf 9150666024534118629430) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 13724936103172250681428) (lf 8707908119275567382548) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 3959660571) (lf 107212852920336) (lf 3959660571) (lf 3959660571)) (node (lf 106115288719529) (lf 927825091356885016) (lf 106115288719529) (lf 106115288719529)) (node (lf 14832853205) (lf 9150566958536455831630) (lf 14832853205) (lf 14832853205)) (node (lf 16846315739) (lf 134151559610406) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1204363) (lf 3211529) (lf 129756331606096) (lf 1204363)) (node (lf 10773096719422698307588) (lf 107214598144054) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 680003) (lf 9150449837458353291292) (lf 680003) (lf 680003)) (node (lf 7584161833) (lf 7674611221371986198536) (lf 7584161833) (lf 7584161833))) (node (node (lf 11476787339) (lf 3277113) (lf 11476787339) (lf 11476787339)) (node (lf 4094009387) (lf 756688302966505488) (lf 4094009387) (lf 4094009387)) (node (lf 131405666967695) (lf 1135009369000722476) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974511) (lf 8117414146134136815628) (lf 1974511) (lf 1974511))) (node (node (lf 10537312403) (lf 3228003) (lf 10537312403) (lf 10537312403)) (node (lf 16443187365) (lf 116553870311440) (lf 16443187365) (lf 16443187365)) (node (lf 14430134423) (lf 1080969471202000960) (lf 14430134423) (lf 14430134423)) (node (lf 9298276040563618513108) (lf 9002776810074652622884) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 51131384569877) (lf 131952334995472) (lf 51131384569877) (lf 51131384569877)) (node (lf 9150449853405433495704) (lf 8855274908481676066840) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1810593) (lf 738665109907603464) (lf 1810593) (lf 1810593)) (node (lf 114852675792889672658419772) (lf 115460130095146) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 10000375941) (lf 3408153) (lf 8707800060372300988486) (lf 10000375941)) (node (lf 127005875314855) (lf 107215269232704) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575395639430) (lf 819747494782402600) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 115457848393736) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017453136196747268) (lf 3211591) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59927477723149) (lf 85767007469584) (lf 59927477723149) (lf 59927477723149)) (node (lf 62127843434513) (lf 963883575726948396) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192107217) (lf 8560226075896518934540) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268893319) (lf 3457393) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123407757334) (lf 1080981565829988368) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 8855419045659984740416) (lf 1794139) (lf 1794139)) (node (lf 9150697582724241866934) (lf 108862657576996) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 121506840682637) (lf 963877532842246168) (lf 121506840682637) (lf 121506840682637)) (node (lf 102816351084699) (lf 7822347312344609701912) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 12348809272) (lf 1876131) (lf 1876131)) (node (lf 139104664395965) (lf 134152364916786) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13355901063) (lf 3178789) (lf 13355901063) (lf 13355901063)) (node (lf 2751766537) (lf 117660831105100) (lf 2751766537) (lf 2751766537)) (node (lf 129207314800843) (lf 9150404808059149271080) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234301610) (lf 9003074032256896827400) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140957193) (lf 3457359) (lf 1140957193) (lf 1140957193)) (node (lf 4362412049) (lf 1116985074618007568) (lf 4362412049) (lf 4362412049)) (node (lf 120410953392339) (lf 1135043453861691436) (lf 120410953392339) (lf 120410953392339)) (node (lf 8255332403) (lf 7305739396888977145876) (lf 8255332403) (lf 8255332403))) (node (node (lf 84122774184073) (lf 3219847) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558553) (lf 9297861658262689251352) (lf 35737953558553) (lf 35737953558553)) (node (lf 1126020317460381850) (lf 1117010363385823308) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16712114409) (lf 9003074047650059616292) (lf 16712114409) (lf 16712114409))) (node (node (lf 778267) (lf 954870333855924252) (lf 778267) (lf 778267)) (node (lf 35738221912093) (lf 756690502258327580) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315693605) (lf 1062977062656868447) (lf 7315693605) (lf 7315693605)) (node (lf 2105595) (lf 9002947957855609290808) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 155659) (lf 2105585) (lf 127556637229126) (lf 155659)) (node (lf 12953329817) (lf 13086851116) (lf 12953329817) (lf 12953329817)) (node (lf 4362575929) (lf 8043600157037493141532) (lf 4362575929) (lf 4362575929)) (node (lf 16040911047) (lf 7674584199774221926408) (lf 16040911047) (lf 16040911047))) (node (node (lf 92369178402948) (lf 3162419) (lf 92369178402948) (lf 92369178402948)) (node (lf 1044928033423917192) (lf 981902379597906006) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535523139655) (lf 9298239969427482083368) (lf 44535523139655) (lf 44535523139655)) (node (lf 138554573168874) (lf 8117333081340843999244) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 14161436819) (lf 3440987) (lf 14161436819) (lf 14161436819)) (node (lf 12416606357) (lf 102259682131984) (lf 12416606357) (lf 12416606357)) (node (lf 14295916693) (lf 8855301948771138011194) (lf 14295916693) (lf 14295916693)) (node (lf 139104933028083) (lf 91270471270436) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537361547) (lf 13086588944) (lf 10537361547) (lf 10537361547)) (node (lf 136901614297257) (lf 1134990677302935576) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510733455517) (lf 9298276019115222040654) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846119099) (lf 8707908129171172032550) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597587) (lf 3326221) (lf 129756465823826) (lf 1597587)) (node (lf 10773348923200854310916) (lf 963877534855512118) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 963856087936237596) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 101164197019656) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624500363) (lf 3506491) (lf 13624500363) (lf 13624500363)) (node (lf 33538124898317) (lf 864774695634010128) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405532684431) (lf 963875879145439276) (lf 131405532684431) (lf 131405532684431)) (node (lf 1958119) (lf 114358605185036) (lf 1958119) (lf 1958119))) (node (node (lf 10268876933) (lf 3457383) (lf 10268876933) (lf 10268876933)) (node (lf 16443220117) (lf 136347495530512) (lf 16443220117) (lf 16443220117)) (node (lf 135804116164759) (lf 7896134310629814681664) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121147479) (lf 7305739405685070168100) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127663780156267462668) (lf 878287699444989976) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 67624059232307) (lf 7822284261949826400280) (lf 67624059232307) (lf 67624059232307)) (node (lf 140752254009504) (lf 9395757068) (lf 140752254009504) (lf 140752254009504)) (node (lf 139105067245805) (lf 134151828045866) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1105927) (lf 3522841) (lf 8707854103567829532742) (lf 1105927)) (node (lf 15503515783) (lf 981891934036115520) (lf 15503515783) (lf 15503515783)) (node (lf 7047012361) (lf 927833887449907240) (lf 7047012361) (lf 7047012361)) (node (lf 7315742763) (lf 134149546344456) (lf 7315742763) (lf 7315742763))) (node (node (lf 9463480452) (lf 3424585) (lf 9463480452) (lf 9463480452)) (node (lf 16040386703) (lf 1080949679992307728) (lf 16040386703) (lf 16040386703)) (node (lf 7583965201) (lf 1135020364117164076) (lf 7583965201) (lf 7583965201)) (node (lf 141303419347153) (lf 8707908114877520871436) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14429642899) (lf 3277173) (lf 14429642899) (lf 14429642899)) (node (lf 101717107859607) (lf 1117012562409111568) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 954876376337989708) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259515496) (lf 120957285662756) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 121508719730829) (lf 1116999920173121560) (lf 121508719730829) (lf 121508719730829)) (node (lf 846779546229620890) (lf 9150512885654113337368) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1892515) (lf 13556768842) (lf 1892515) (lf 1892515)) (node (lf 9445872513900345000124) (lf 111063023042616) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1140924423) (lf 3309861) (lf 1140924423) (lf 1140924423)) (node (lf 57727112224777) (lf 131954482479180) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053955576127045770) (lf 8855274917277769089064) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727060930637) (lf 6789140486433576091660) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5435957257) (lf 3162451) (lf 5435957257) (lf 5435957257)) (node (lf 1369155863667114024) (lf 105557411594256) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 133604958691475) (lf 8855301946572114755638) (lf 133604958691475) (lf 133604958691475)) (node (lf 16443662547) (lf 111060607123476) (lf 16443662547) (lf 16443662547))) (node (node (lf 88520954912905) (lf 3441021) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524279136281) (lf 7084306412609045069848) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398294557) (lf 1135026961187029068) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018041) (lf 6936804525309719674918) (lf 17249018041) (lf 17249018041))) (node (node (lf 1319063) (lf 1116999920441557020) (lf 1319063) (lf 1319063)) (node (lf 11658900734477227884572) (lf 7822176177757792567324) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 15638241445) (lf 6789032397843495747592) (lf 15638241445) (lf 15638241445)) (node (lf 2056431) (lf 108864268189756) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 115462277578826) (lf 1138821)) (node (lf 319523) (lf 131948911886371) (lf 319523) (lf 319523)) (node (lf 106115490054304) (lf 7822257242551085383708) (lf 106115490054304) (lf 106115490054304)) (node (lf 15503777959) (lf 9002749773083725561864) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885804043) (lf 3309875) (lf 2885804043) (lf 2885804043)) (node (lf 1400875) (lf 1080983768276009050) (lf 1400875) (lf 1400875)) (node (lf 100948774286038799349235726) (lf 954863182198259756) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584211051) (lf 97865930522636) (lf 7584211051) (lf 7584211051))) (node (node (lf 10182728842672787832836) (lf 3178845) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16443220147) (lf 105558217064464) (lf 16443220147) (lf 16443220147)) (node (lf 16443416725) (lf 9298113878533520130106) (lf 16443416725) (lf 16443416725)) (node (lf 16443662549) (lf 6789167521225479897124) (lf 16443662549) (lf 16443662549))) (node (node (lf 14698111123) (lf 10939367440) (lf 14698111123) (lf 14698111123)) (node (lf 16711688377) (lf 7822239225953552613400) (lf 16711688377) (lf 16711688377)) (node (lf 16980353181) (lf 9298140914424935563348) (lf 16980353181) (lf 16980353181)) (node (lf 68727732084797) (lf 7674674290458467172394) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1409359877) (lf 3490065) (lf 134155183489116) (lf 1409359877)) (node (lf 1368103) (lf 878307492936286266) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 7896134290838605381660) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835899561) (lf 8707691939896383438856) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 24740152582149) (lf 3350935) (lf 24740152582149) (lf 24740152582149)) (node (lf 3020201997) (lf 981868287690473488) (lf 3020201997) (lf 3020201997)) (node (lf 1071971074416623758) (lf 1135012667535654956) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 62129722695761) (lf 129751768203276) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295408773) (lf 3309929) (lf 14295408773) (lf 14295408773)) (node (lf 1098981675520901268) (lf 1080977167783411728) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 14430150809) (lf 7896161332227578953792) (lf 14430150809) (lf 14430150809)) (node (lf 16712130791) (lf 8707691955289546227748) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506572230805) (lf 878301993096364056) (lf 121506572230805) (lf 121506572230805)) (node (lf 94905178124558541550665754) (lf 9298023787849274884120) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876647) (lf 1062926485121654796) (lf 876647) (lf 876647)) (node (lf 139105067180221) (lf 103366038880306) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 4765048839) (lf 3473693) (lf 8707800062571324244042) (lf 4765048839)) (node (lf 22542605918217) (lf 1080971125838446656) (lf 22542605918217) (lf 22542605918217)) (node (lf 1477237857751449608) (lf 1080956277062205480) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16846266603) (lf 8117477194329896861704) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 3195211) (lf 1171471) (lf 1171471)) (node (lf 15973269646) (lf 837761893560287248) (lf 15973269646) (lf 15973269646)) (node (lf 1728595) (lf 1135023662652096556) (lf 1728595) (lf 1728595)) (node (lf 1085498367919587536) (lf 90169885884436) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7896026202252887867526) (lf 3375481) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968320663) (lf 702645107706527768) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003407855819) (lf 1135020364117164108) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710125199416) (lf 7674737337554715590692) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 8117414157133615939724) (lf 85766403620892) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1126002723126591642) (lf 9150539907251877609496) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990851) (lf 15570108511) (lf 1990851) (lf 1990851)) (node (lf 1056887) (lf 127555697705016) (lf 1056887) (lf 1056887)))) (node (node (node (lf 22541666230281) (lf 3227943) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716168335525) (lf 954876383787122766) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928820162635) (lf 8855301938875533361192) (lf 59928820162635) (lf 59928820162635)) (node (lf 68726792233005) (lf 7674584201973245181964) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3422724115) (lf 3293523) (lf 3422724115) (lf 3422724115)) (node (lf 11289920815357025861650) (lf 117653515894800) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8929188018558074372242) (lf 963870381587398710) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315731) (lf 127553281785876) (lf 16846315731) (lf 16846315731))) (node (node (lf 12416393365) (lf 3383707) (lf 12416393365) (lf 12416393365)) (node (lf 66524279021593) (lf 8043537104443686584344) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718556749) (lf 7896161339924160348238) (lf 68725718556749) (lf 68725718556749)) (node (lf 8389615707) (lf 9002839861568947552294) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237135) (lf 878301994170105896) (lf 1237135) (lf 1237135)) (node (lf 12685107357) (lf 819740897712635932) (lf 12685107357) (lf 12685107357)) (node (lf 1099008067021611172) (lf 8707493781512778776584) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 8658067569) (lf 120958896275516) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 134153975529546) (lf 1138823)) (node (lf 1368227) (lf 136347495268387) (lf 1368227) (lf 1368227)) (node (lf 140750441873568) (lf 864776895462899740) (lf 140750441873568) (lf 140750441873568)) (node (lf 8121032805) (lf 8560036922513145774088) (lf 8121032805) (lf 8121032805))) (node (node (lf 9597722763) (lf 3473719) (lf 9597722763) (lf 9597722763)) (node (lf 12550758539) (lf 1117024662070427760) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967755) (lf 1135007169977434156) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449927759) (lf 7674674273965792755724) (lf 7449927759) (lf 7449927759))) (node (node (lf 10182981046450943836164) (lf 3342685) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685090981) (lf 981890277923356688) (lf 12685090981) (lf 12685090981)) (node (lf 12618104422856248672278) (lf 927847081589702720) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114405) (lf 7674611236765148987428) (lf 16712114405) (lf 16712114405))) (node (node (lf 8043618171440365453450) (lf 116561319460880) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115288604825) (lf 9297978751853001097240) (lf 106115288604825) (lf 106115288604825)) (node (lf 778327) (lf 9150666042126304673878) (lf 778327) (lf 778327)) (node (lf 68727329366077) (lf 9002857878166480322602) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2483200005) (lf 3277077) (lf 7748542346939895201862) (lf 2483200005)) (node (lf 12282306727) (lf 981891933633462330) (lf 12282306727) (lf 12282306727)) (node (lf 127008023044231) (lf 9298113862040845713436) (lf 127008023044231) (lf 127008023044231)) (node (lf 1080992019110461608) (lf 8560136001704948105224) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 42334217805837) (lf 3506497) (lf 42334217805837) (lf 42334217805837)) (node (lf 7315234829) (lf 756690501989793808) (lf 7315234829) (lf 7315234829)) (node (lf 62127843434573) (lf 131948912148524) (lf 62127843434573) (lf 62127843434573)) (node (lf 8657969257) (lf 8707754992490189996044) (lf 8657969257) (lf 8657969257))) (node (node (lf 3691192343) (lf 3260781) (lf 3691192343) (lf 3691192343)) (node (lf 1499191) (lf 1080980466318344208) (lf 1499191) (lf 1499191)) (node (lf 2040021) (lf 9298113881832055013440) (lf 2040021) (lf 2040021)) (node (lf 16577880247) (lf 8117414159328276348964) (lf 16577880247) (lf 16577880247))) (node (node (lf 88521223348365) (lf 107212584878104) (lf 88521223348365) (lf 88521223348365)) (node (lf 138001394393267) (lf 981868287690899480) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892581) (lf 11006631972) (lf 1892581) (lf 1892581)) (node (lf 141304224653533) (lf 115460666966066) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13355786375) (lf 3408159) (lf 8560235120479169036368) (lf 13355786375)) (node (lf 7046766631) (lf 113262784528460) (lf 7046766631) (lf 7046766631)) (node (lf 99739700883462732043010058) (lf 819747496258879528) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943787) (lf 8707800026287440527368) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171591) (lf 3457357) (lf 1171591) (lf 1171591)) (node (lf 7583670313) (lf 954855485616750608) (lf 7583670313) (lf 7583670313)) (node (lf 102157552558725185994768402) (lf 1117012562409111596) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1990771) (lf 8707628896098669903892) (lf 1990771) (lf 1990771))) (node (node (lf 31337759285257) (lf 3473785) (lf 31337759285257) (lf 31337759285257)) (node (lf 1107986675685179542) (lf 702645109854011416) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1126020867820241098) (lf 1117009263874179148) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 136905775456441) (lf 8707800041680603316260) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 270359) (lf 878307490923020316) (lf 270359) (lf 270359)) (node (lf 68723839311931) (lf 8855419023669752184856) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315726437) (lf 1044950569250971730) (lf 7315726437) (lf 7315726437)) (node (lf 1007711) (lf 8560181064089500958776) (lf 1007711) (lf 1007711)))) (node (node (node (lf 79790579942186610048679940) (lf 3162411) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521160359) (lf 1117005970372755534) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928551710733) (lf 1080956277062467624) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824881924623630434348) (lf 6936723446222775697420) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10134659219) (lf 3359063) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 138546786959376) (lf 12550824083) (lf 12550824083)) (node (lf 64327672045651) (lf 9150539923744552026166) (lf 64327672045651) (lf 64327672045651)) (node (lf 2007157) (lf 7748542319452104507412) (lf 2007157) (lf 2007157))) (node (node (lf 12416393353) (lf 3506559) (lf 12416393353) (lf 12416393353)) (node (lf 12953526455) (lf 819738698689380376) (lf 12953526455) (lf 12953526455)) (node (lf 12839492372788973043788) (lf 8043744299713359953998) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 16980599027) (lf 114360350015526) (lf 16980599027) (lf 16980599027))) (node (node (lf 2214830097) (lf 954870334661230632) (lf 2214830097) (lf 2214830097)) (node (lf 16980123837) (lf 954848888547016732) (lf 16980123837) (lf 16980123837)) (node (lf 7047274535) (lf 81372987424776) (lf 7047274535) (lf 7047274535)) (node (lf 8657969217) (lf 7748524327043827548220) (lf 8657969217) (lf 8657969217)))))) (node (node (node (node (node (lf 155653) (lf 17249018097) (lf 114362497499206) (lf 155653)) (node (lf 10805813401) (lf 105564055535660) (lf 10805813401) (lf 10805813401)) (node (lf 516155) (lf 1134992876326191132) (lf 516155) (lf 516155)) (node (lf 16577798375) (lf 6789140484234552836104) (lf 16577798375) (lf 16577798375))) (node (node (lf 92368171745412) (lf 3326251) (lf 92368171745412) (lf 92368171745412)) (node (lf 128105521160329) (lf 1117009266760155220) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249124504285802504266) (lf 9150539916047970631720) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1135039063399416036) (lf 93467883945996) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14161207443) (lf 3539287) (lf 14161207443) (lf 14161207443)) (node (lf 8929061901273685835922) (lf 1080963973643681808) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1531287651155091476) (lf 864793388137316410) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 13724918087124272316500) (lf 9003074038853966594068) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 6107144219) (lf 92369915805712) (lf 6107144219) (lf 6107144219)) (node (lf 106115288719513) (lf 954846689523761176) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980353243) (lf 9298140911126400680014) (lf 16980353243) (lf 16980353243)) (node (lf 16846315707) (lf 7674737338654227218470) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1335435) (lf 3178765) (lf 134154378182736) (lf 1335435)) (node (lf 10773348923201055662114) (lf 927848737836482614) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1630403) (lf 9298023790048298139676) (lf 1630403) (lf 1630403)) (node (lf 8121032745) (lf 8707628889501600137224) (lf 8121032745) (lf 8121032745))) (node (node (lf 13624270987) (lf 3359035) (lf 13624270987) (lf 13624270987)) (node (lf 3020251149) (lf 83565836697616) (lf 3020251149) (lf 3020251149)) (node (lf 131405532717255) (lf 105558217064492) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943823) (lf 8560136003903971360780) (lf 16040943823) (lf 16040943823))) (node (node (lf 14295408787) (lf 3260771) (lf 14295408787) (lf 14295408787)) (node (lf 16443187349) (lf 117653516156944) (lf 16443187349) (lf 16443187349)) (node (lf 16577650887) (lf 1116998268757835840) (lf 16577650887) (lf 16577650887)) (node (lf 2023543) (lf 97867541135396) (lf 2023543) (lf 2023543))) (node (node (lf 51131384569869) (lf 131954482479120) (lf 51131384569869) (lf 51131384569869)) (node (lf 1531963) (lf 9297996766251510611992) (lf 1531963) (lf 1531963)) (node (lf 2105553) (lf 738665112055087112) (lf 2105553) (lf 2105553)) (node (lf 114852675792889672658288700) (lf 120957688315946) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11074117765) (lf 3424537) (lf 8117513257211776352326) (lf 11074117765)) (node (lf 127004935774343) (lf 927848738507571264) (lf 127004935774343) (lf 127004935774343)) (node (lf 8486466157489704943750) (lf 837761893560320040) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449976939) (lf 120955406614536) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000834017453136398098436) (lf 3293511) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11476983951) (lf 954848888546885648) (lf 11476983951) (lf 11476983951)) (node (lf 7583965261) (lf 981897974504865836) (lf 7583965261) (lf 7583965261)) (node (lf 132507192074449) (lf 8707800028486463782924) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282175639) (lf 3482023) (lf 12282175639) (lf 12282175639)) (node (lf 93696104730988573316399126) (lf 1117010363385823248) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133398278219) (lf 9150666030031676768320) (lf 51133398278219) (lf 51133398278219)) (node (lf 2039929) (lf 111061680865316) (lf 2039929) (lf 2039929))) (node (node (lf 103914386137229) (lf 981891931351760920) (lf 103914386137229) (lf 103914386137229)) (node (lf 138001260109995) (lf 7896134288639582126104) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 12617244732) (lf 1925351) (lf 1925351)) (node (lf 139104127525053) (lf 8560136028093227171896) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13356032135) (lf 3195173) (lf 13356032135) (lf 13356032135)) (node (lf 7046766629) (lf 119857706909772) (lf 7046766629) (lf 7046766629)) (node (lf 120410416439435) (lf 9297978760649094119464) (lf 120410416439435) (lf 120410416439435)) (node (lf 1941613) (lf 6051198665889813790732) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 3490127) (lf 44531361882121) (lf 44531361882121)) (node (lf 7583834153) (lf 1134999473395925008) (lf 7583834153) (lf 7583834153)) (node (lf 133605092925651) (lf 864791189114060854) (lf 133605092925651) (lf 133605092925651)) (node (lf 7718199347) (lf 8707691946493453205524) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268893333) (lf 3375485) (lf 10268893333) (lf 10268893333)) (node (lf 66524816023607) (lf 756688303235072024) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 1135024762163740748) (lf 1810525) (lf 1810525)) (node (lf 16712114361) (lf 6936741474914936373286) (lf 16712114361) (lf 16712114361))) (node (node (lf 778263) (lf 963877533110681628) (lf 778263) (lf 778263)) (node (lf 68723839311917) (lf 6715371533333206204444) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852564517) (lf 5460866824533992112136) (lf 7852564517) (lf 7852564517)) (node (lf 2105591) (lf 8707854095871248138296) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 548875) (lf 17248952513) (lf 129755660517446) (lf 548875)) (node (lf 1319065) (lf 113262784528428) (lf 1319065) (lf 1319065)) (node (lf 96718788228421268288241696) (lf 9150404801462079504412) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 8117306057544056471560) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 3195187) (lf 1138699) (lf 1138699)) (node (lf 8560118005452542083208) (lf 1080981571400237142) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 61028331806791) (lf 864791188308672556) (lf 61028331806791) (lf 61028331806791)) (node (lf 138554371817700) (lf 8560054939110678544396) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 7748434236364146507923) (lf 3473755) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443187379) (lf 963872580610506768) (lf 16443187379) (lf 16443187379)) (node (lf 134704470319253) (lf 9298023806540972556346) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712114419) (lf 8560036937906308562980) (lf 16712114419) (lf 16712114419))) (node (node (lf 12550643867) (lf 107214597963792) (lf 12550643867) (lf 12550643867)) (node (lf 136901614297241) (lf 7084369463003828371480) (lf 136901614297241) (lf 136901614297241)) (node (lf 139103053766813) (lf 8043744303011894837332) (lf 139103053766813) (lf 139103053766813)) (node (lf 9298289549712696230074) (lf 9003056034351061729318) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 7158066364012550996100) (lf 3375377) (lf 134154512400466) (lf 7158066364012550996100)) (node (lf 11342749829) (lf 981891933365026870) (lf 11342749829) (lf 11342749829)) (node (lf 5839118407) (lf 1080949679992700956) (lf 5839118407) (lf 5839118407)) (node (lf 136904835915945) (lf 7305739390291907379208) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7453250302387237781643) (lf 3178813) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59927477723179) (lf 83567984181264) (lf 59927477723179) (lf 59927477723179)) (node (lf 1071971074416656582) (lf 981890277923356716) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1958095) (lf 115458116829196) (lf 1958095) (lf 1958095))) (node (node (lf 14295441557) (lf 3178857) (lf 14295441557) (lf 14295441557)) (node (lf 16443023509) (lf 138546787221520) (lf 16443023509) (lf 16443023509)) (node (lf 1108003719927611542) (lf 8043708263219759530048) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121147447) (lf 7674674287159932289060) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663781805736230924) (lf 878294296514854936) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 67624059232283) (lf 8043645190834743672856) (lf 67624059232283) (lf 67624059232283)) (node (lf 843877) (lf 9396019212) (lf 843877) (lf 843877)) (node (lf 139105067245789) (lf 7674737340853250474026) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 2617319431) (lf 3375389) (lf 8707908146763358076998) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 1080969471201902627) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047094281) (lf 954855485616783400) (lf 7047094281) (lf 7047094281)) (node (lf 8255266891) (lf 7453376393276635529224) (lf 8255266891) (lf 8255266891))) (node (node (lf 10470137994) (lf 3457353) (lf 10470137994) (lf 10470137994)) (node (lf 11409866894) (lf 1134992876326060048) (lf 11409866894) (lf 11409866894)) (node (lf 12396716465226540220432) (lf 981901273039798316) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 141303419314385) (lf 9003056020057410568204) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12282159239) (lf 3309941) (lf 12282159239) (lf 12282159239)) (node (lf 135802102669479) (lf 1117024657037197328) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139083) (lf 963883575726948428) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710259515448) (lf 127554355527716) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6936696433977169445004) (lf 1135014318682636312) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1126003273486450858) (lf 9298086838244058185752) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1990891) (lf 13959422032) (lf 1990891) (lf 1990891)) (node (lf 9445872513899808129212) (lf 114361557975096) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1677795335) (lf 3326245) (lf 1677795335) (lf 1677795335)) (node (lf 3825541129) (lf 136350381572172) (lf 3825541129) (lf 3825541129)) (node (lf 1053962173196812426) (lf 864783492532666408) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727060930605) (lf 6936714439023520940044) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82209907356971112272592904) (lf 3195219) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1369155862324903952) (lf 5100634128) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 133605361377491) (lf 9150449851752004452406) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662515) (lf 114359142055956) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805780629) (lf 3506557) (lf 10805780629) (lf 10805780629)) (node (lf 35737953443865) (lf 756688305382555672) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718605901) (lf 1117024657037197388) (lf 68725718605901) (lf 68725718605901)) (node (lf 16712016057) (lf 7674674288259443916838) (lf 16712016057) (lf 16712016057))) (node (node (lf 1319055) (lf 1135014318951071772) (lf 1319055) (lf 1319055)) (node (lf 11658900736126696652828) (lf 8855193845887406506012) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 16443613413) (lf 6936606350433440595976) (lf 16443613413) (lf 16443613413)) (node (lf 2023663) (lf 111063291478076) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 120959835799626) (lf 1204357)) (node (lf 352291) (lf 131952334995500) (lf 352291) (lf 352291)) (node (lf 140750441906360) (lf 8855274910680699322396) (lf 140750441906360) (lf 140750441906360)) (node (lf 9076870068535266164902) (lf 6789149491433807593480) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033287691) (lf 3326259) (lf 5033287691) (lf 5033287691)) (node (lf 10994736881380184383522) (lf 1080983770423492698) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 100949364644900102929465358) (lf 963870381587218476) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211047) (lf 8707664920497642422284) (lf 7584211047) (lf 7584211047))) (node (node (lf 83418980732527781374738436) (lf 3244381) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12013838485) (lf 927847081589604368) (lf 12013838485) (lf 12013838485)) (node (lf 1098999269653364884) (lf 8043744288718243676218) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104933028069) (lf 6936741473815424745508) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12550627467) (lf 13086851088) (lf 12550627467) (lf 12550627467)) (node (lf 12416524441) (lf 8043600154838469885976) (lf 12416524441) (lf 12416524441)) (node (lf 139103053717661) (lf 8855419057754612645974) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727732019261) (lf 8707691958588081111082) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 2483101701) (lf 3522833) (lf 129757942218856) (lf 2483101701)) (node (lf 10846928731713944436742) (lf 102265520750650) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 127008023109831) (lf 8043708243428550230044) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803241) (lf 103363220307976) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 24740957921293) (lf 3375425) (lf 24740957921293) (lf 24740957921293)) (node (lf 7315234853) (lf 1080947480969019408) (lf 7315234853) (lf 7315234853)) (node (lf 1071970524325265550) (lf 113254932774956) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7584194665) (lf 134149814779916) (lf 7584194665) (lf 7584194665))) (node (node (lf 7822122132367603810436) (lf 3342697) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1098979476094877844) (lf 1117005965339246608) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 2040023) (lf 8043735284817523802176) (lf 2040023) (lf 2040023)) (node (lf 16712130775) (lf 9002839860469435924516) (lf 16712130775) (lf 16712130775))) (node (node (lf 103914386186381) (lf 878304192119652376) (lf 103914386186381) (lf 103914386186381)) (node (lf 94905178124558541550600218) (lf 927825091357147160) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 1062926485121916940) (lf 942183) (lf 942183)) (node (lf 141304224719085) (lf 108863597101106) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9597689991) (lf 3490077) (lf 8117513259410799607882) (lf 9597689991)) (node (lf 57727112241189) (lf 1116999922857476160) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033081294923) (lf 1116985074618040360) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726091) (lf 8560199052099731406856) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301739535) (lf 3244363) (lf 5301739535) (lf 5301739535)) (node (lf 130853293572238) (lf 864783491727163408) (lf 130853293572238) (lf 130853293572238)) (node (lf 50033618231379) (lf 1080981565829988396) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153054011731837136) (lf 8707601874500905631764) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1253401) (lf 3408249) (lf 1253401) (lf 1253401)) (node (lf 828762948696850582) (lf 6715317487938654404632) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 120410684874907) (lf 963886874261880908) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775554793) (lf 8707755005684329529380) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8117414155484147122316) (lf 107212853051420) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548349) (lf 9298113859841822457880) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 15838576735) (lf 1990819) (lf 1990819)) (node (lf 1056879) (lf 129754720993336) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1677860873) (lf 3260711) (lf 1677860873) (lf 1677860873)) (node (lf 92919941079177) (lf 963883583041880142) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388921869) (lf 9150449844055423057960) (lf 44535388921869) (lf 44535388921869)) (node (lf 110016824881924623630630988) (lf 8560027917512914272268) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5570207763) (lf 3342675) (lf 5570207763) (lf 5570207763)) (node (lf 12550856883) (lf 119852807585808) (lf 12550856883) (lf 12550856883)) (node (lf 8929206032956583854226) (lf 1116992771199696950) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315699) (lf 129752305074196) (lf 16846315699) (lf 16846315699))) (node (node (lf 101715631349897) (lf 3408255) (lf 101715631349897) (lf 101715631349897)) (node (lf 11511056563710617518104) (lf 8855193843688383250456) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 51132995575837) (lf 8043735292514105196622) (lf 51132995575837) (lf 51132995575837)) (node (lf 8389615675) (lf 103365233573926) (lf 8389615675) (lf 8389615675))) (node (node (lf 87971266216078) (lf 878307491728326696) (lf 87971266216078) (lf 87971266216078)) (node (lf 16980091067) (lf 864776894657429532) (lf 16980091067) (lf 16980091067)) (node (lf 1892455) (lf 9002641686692668473352) (lf 1892455) (lf 1892455)) (node (lf 8658067521) (lf 127555966140476) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 115462680232016) (lf 1204359)) (node (lf 1400995) (lf 138551552344108) (lf 1400995) (lf 1400995)) (node (lf 1597507) (lf 7600923335263932383260) (lf 1597507) (lf 1597507)) (node (lf 7047258153) (lf 9002758780282980319240) (lf 7047258153) (lf 7047258153))) (node (node (lf 10403029131) (lf 3506487) (lf 10403029131) (lf 10403029131)) (node (lf 15772115115) (lf 1135039060579942512) (lf 15772115115) (lf 15772115115)) (node (lf 114912858300559) (lf 864793387331960876) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194347) (lf 8707691942095406694412) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182981046451145187332) (lf 3318163) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12685090965) (lf 1080969471201902608) (lf 12685090965) (lf 12685090965)) (node (lf 12618104422856248573974) (lf 954868679756578880) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664461525) (lf 8117333094534983532580) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1286173) (lf 117658683621392) (lf 1286173) (lf 1286173)) (node (lf 136902151184553) (lf 7084387477402337886232) (lf 136902151184553) (lf 136902151184553)) (node (lf 778319) (lf 9298239994716249522262) (lf 778319) (lf 778319)) (node (lf 68727329235005) (lf 108863060230186) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 9463472261) (lf 3293461) (lf 8117477228414757322822) (lf 9463472261)) (node (lf 11342766215) (lf 1080971125435793466) (lf 11342766215) (lf 11342766215)) (node (lf 1035945575865442498) (lf 8043744272225569259548) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117020816129425576) (lf 108860778528776) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 80999653353768227677749252) (lf 3522881) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538124849165) (lf 85764859985936) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523155985) (lf 136347495530540) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584161873) (lf 8707773006888699510796) (lf 7584161873) (lf 7584161873))) (node (node (lf 5838675991) (lf 3342701) (lf 5838675991) (lf 5838675991)) (node (lf 31339772796967) (lf 1117009263874179088) (lf 31339772796967) (lf 31339772796967)) (node (lf 1745049) (lf 8043744292016778559552) (lf 1745049) (lf 1745049)) (node (lf 16577781975) (lf 8560136017098110894116) (lf 16577781975) (lf 16577781975))) (node (node (lf 103914654638229) (lf 927848735823216664) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399583387) (lf 1080947480969445400) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925349) (lf 11140849702) (lf 1925349) (lf 1925349)) (node (lf 141304224653501) (lf 120958225186866) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11208351879) (lf 3440927) (lf 9003002015344788996178) (lf 11208351879)) (node (lf 57728185999399) (lf 116559171977292) (lf 57728185999399) (lf 57728185999399)) (node (lf 99740291179273090748661770) (lf 7822239234749645635624) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250187) (lf 8117513223126915891208) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892706439) (lf 3490125) (lf 13892706439) (lf 13892706439)) (node (lf 4362444817) (lf 963862685005709328) (lf 4362444817) (lf 4362444817)) (node (lf 102158438002440724053245970) (lf 1135026961187029036) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255348851) (lf 9002776801278559600660) (lf 8255348851) (lf 8255348851))) (node (node (lf 10330320810210796666888) (lf 3506553) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1107986125593821334) (lf 7822122132363240767512) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 990912328639266970) (lf 1135023662652096588) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 16712130745) (lf 8707854084876131860516) (lf 16712130745) (lf 16712130745))) (node (node (lf 270351) (lf 89620667269148) (lf 270351) (lf 270351)) (node (lf 33539064438813) (lf 9298140881439586730008) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852597349) (lf 1044956066809110620) (lf 7852597349) (lf 7852597349)) (node (lf 974959) (lf 9002902921859335503928) (lf 974959) (lf 974959)))) (node (node (node (lf 92919001325703) (lf 3195179) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447402121) (lf 1135020368882270286) (lf 128104447402121) (lf 128104447402121)) (node (lf 59929625501773) (lf 1116985074618302504) (lf 59929625501773) (lf 59929625501773)) (node (lf 110016824868412175078228012) (lf 91268860657676) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10403094675) (lf 3408215) (lf 10403094675) (lf 10403094675)) (node (lf 16308986035) (lf 864791188308672528) (lf 16308986035) (lf 16308986035)) (node (lf 51132995624981) (lf 8043744286519220420662) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867123) (lf 7748569341049868779540) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 6789122479188201341064) (lf 3539327) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416639145) (lf 837753097467297816) (lf 12416639145) (lf 12416639145)) (node (lf 12839352759550854397980) (lf 8855401038958056620110) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 16980599019) (lf 115459861659686) (lf 16980599019) (lf 16980599019))) (node (node (lf 4362346525) (lf 963862690173468712) (lf 4362346525) (lf 4362346525)) (node (lf 139101174472861) (lf 963856087935975452) (lf 139101174472861) (lf 139101174472861)) (node (lf 7986798663) (lf 8117233999950018412552) (lf 7986798663) (lf 7986798663)) (node (lf 17249050873) (lf 8707854098070271393852) (lf 17249050873) (lf 17249050873)))))) (node (node (node (node (node (lf 90119) (lf 2105593) (lf 115462009143366) (lf 90119)) (node (lf 12953329821) (lf 107215269134380) (lf 12953329821) (lf 12953329821)) (node (lf 516151) (lf 7084369465202851627036) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 6936714436824497684488) (lf 15638257863) (lf 15638257863))) (node (node (lf 756688309476966532) (lf 3211569) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 828755251310133384) (lf 1117009268907638868) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12249124504285802504204) (lf 9298113868637915480104) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1135039063399416036) (lf 7305676342096147333132) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12013756563) (lf 3359067) (lf 12013756563) (lf 12013756563)) (node (lf 12685090995) (lf 1116992771199516688) (lf 12685090995) (lf 12685090995)) (node (lf 14832804051) (lf 7600923351756606799930) (lf 14832804051) (lf 14832804051)) (node (lf 13724936101522781798484) (lf 6789149506826970382372) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 6107389979) (lf 107213658325008) (lf 6107389979) (lf 6107389979)) (node (lf 136902151184567) (lf 1080947480969183256) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853149) (lf 9150666037728258162766) (lf 14832853149) (lf 14832853149)) (node (lf 16846250203) (lf 8560226090190170095654) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1597579) (lf 3260685) (lf 120960372670546) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 954863187500105782) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 927827290380402716) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487820840) (lf 97865662087176) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11476885643) (lf 3391803) (lf 11476885643) (lf 11476885643)) (node (lf 7315234859) (lf 819738698689216528) (lf 7315234859) (lf 7315234859)) (node (lf 113813078204559) (lf 927847081589604396) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958123) (lf 108861046964236) (lf 1958123) (lf 1958123))) (node (node (lf 86321931657349) (lf 3309923) (lf 86321931657349) (lf 86321931657349)) (node (lf 12684927125) (lf 119852807847952) (lf 12684927125) (lf 12684927125)) (node (lf 14430036119) (lf 1135012667535753280) (lf 14430036119) (lf 14430036119)) (node (lf 8121147507) (lf 6936804524210208047140) (lf 8121147507) (lf 8121147507))) (node (node (lf 85837127663781805736280084) (lf 136352529055760) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064487979) (lf 864774696439644184) (lf 33539064487979) (lf 33539064487979)) (node (lf 1712289) (lf 9127583752) (lf 1712289) (lf 1712289)) (node (lf 114852675792889672121417788) (lf 127554758180906) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11074183301) (lf 3473689) (lf 8560235114981610897478) (lf 11074183301)) (node (lf 12282290311) (lf 954870336271843392) (lf 12282290311) (lf 12282290311)) (node (lf 7047094343) (lf 864783491727196200) (lf 7047094343) (lf 7047094343)) (node (lf 8255283307) (lf 127552476479496) (lf 8255283307) (lf 8255283307))) (node (node (lf 85771370446980) (lf 3375433) (lf 85771370446980) (lf 85771370446980)) (node (lf 16040419495) (lf 963856087935844368) (lf 16040419495) (lf 16040419495)) (node (lf 5436448785) (lf 1080977167783411756) (lf 5436448785) (lf 5436448785)) (node (lf 141303419347177) (lf 8707809035685718540300) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14429659287) (lf 3178869) (lf 14429659287) (lf 14429659287)) (node (lf 101717107957927) (lf 1135024762163740688) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 9298239982621621616704) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528440393785) (lf 114360215797796) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 121506572181645) (lf 1080953530968047640) (lf 121506572181645) (lf 121506572181645)) (node (lf 138001260109979) (lf 8043708241229526974488) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 1044938474623066172) (lf 1990887) (lf 1990887)) (node (lf 9445872513900345131228) (lf 8707709980683172020280) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 7305658333200028598407) (lf 3227941) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833158153) (lf 119859854393420) (lf 31338833158153) (lf 31338833158153)) (node (lf 1053962173398212802) (lf 7084387486198430908456) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129722712141) (lf 81373255860236) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5435957261) (lf 3211601) (lf 5435957261) (lf 5435957261)) (node (lf 7583637521) (lf 100059182366736) (lf 7583637521) (lf 7583637521)) (node (lf 133605361361107) (lf 7822284278442500816950) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577896691) (lf 103364025614356) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893321) (lf 3391869) (lf 10268893321) (lf 10268893321)) (node (lf 31339772715033) (lf 6715371531134182948888) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398294605) (lf 1080983764853276748) (lf 51133398294605) (lf 51133398294605)) (node (lf 17249018089) (lf 8707628905994274553894) (lf 17249018089) (lf 17249018089))) (node (node (lf 86441664369572614215221262) (lf 981891931620196380) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723839311901) (lf 7084306414808068325404) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906709733) (lf 6051162634893771505672) (lf 15906709733) (lf 15906709733)) (node (lf 2105583) (lf 8707908139066776682552) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105537) (lf 134153707094086) (lf 77978150488493595035746308)) (node (lf 1581217) (lf 116561319460908) (lf 1581217) (lf 1581217)) (node (lf 106115557171361) (lf 7084387479601361141788) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577781959) (lf 8560027915313891016712) (lf 16577781959) (lf 16577781959))) (node (node (lf 2885787659) (lf 3227955) (lf 2885787659) (lf 2885787659)) (node (lf 1044936279962468488) (lf 1117010368419266646) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 61028197523471) (lf 100060658843692) (lf 61028197523471) (lf 61028197523471)) (node (lf 138554573168868) (lf 8707628891700623392780) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1220629) (lf 3490139) (lf 1220629) (lf 1220629)) (node (lf 12685041829) (lf 1116994970222805008) (lf 12685041829) (lf 12685041829)) (node (lf 16443482325) (lf 963872580610654266) (lf 16443482325) (lf 16443482325)) (node (lf 139104664576213) (lf 8707610890496253411364) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14698127515) (lf 105564055535632) (lf 14698127515) (lf 14698127515)) (node (lf 12953526441) (lf 819738700165857304) (lf 12953526441) (lf 12953526441)) (node (lf 16980353237) (lf 8855401042256591503444) (lf 16980353237) (lf 16980353237)) (node (lf 2072701) (lf 97867943788586) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3440913) (lf 127558113624156) (lf 1089541)) (node (lf 15369314469) (lf 1116999922186387510) (lf 15369314469) (lf 15369314469)) (node (lf 6912860231) (lf 1116978477548535836) (lf 6912860231) (lf 6912860231)) (node (lf 136905372803301) (lf 7674674271766769500168) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1155085) (lf 3244349) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 954846689523597328) (lf 59926403964941) (lf 59926403964941)) (node (lf 936862535504150670) (lf 1080969471201902636) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1974385) (lf 120955675049996) (lf 1974385) (lf 1974385))) (node (node (lf 10537312389) (lf 3211625) (lf 10537312389) (lf 10537312389)) (node (lf 846777896962130068) (lf 954876376337989648) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1761493) (lf 8855365002464456196160) (lf 1761493) (lf 1761493)) (node (lf 7986667575) (lf 8117396144929766834212) (lf 7986667575) (lf 7986667575))) (node (node (lf 86322065875085) (lf 89620398571544) (lf 86322065875085) (lf 86322065875085)) (node (lf 67623924949035) (lf 8855301930079440338968) (lf 67623924949035) (lf 67623924949035)) (node (lf 876645) (lf 990868890211549196) (lf 876645) (lf 876645)) (node (lf 139105067245757) (lf 8560226092389193351210) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 4764803079) (lf 3391773) (lf 7748569370736682729546) (lf 4764803079)) (node (lf 1384489) (lf 1080969474624847936) (lf 1384489) (lf 1384489)) (node (lf 180326886932550) (lf 963862685005742120) (lf 180326886932550) (lf 180326886932550)) (node (lf 7181262891) (lf 7748524298456525225992) (lf 7181262891) (lf 7181262891))) (node (node (lf 85771370446980) (lf 3539273) (lf 85771370446980) (lf 85771370446980)) (node (lf 15973302438) (lf 92361929850896) (lf 15973302438) (lf 15973302438)) (node (lf 16174948559) (lf 1080980466318344236) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464107210014928) (lf 6272631656766815633428) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14429642887) (lf 3342709) (lf 14429642887) (lf 14429642887)) (node (lf 100617327796375) (lf 1135039055815114768) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733373595) (lf 981897974504865868) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872496543863466164280) (lf 129753378816036) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8117288054694580748428) (lf 878294296783290396) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1126003273486450842) (lf 8043735262827291246616) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1925315) (lf 14093639762) (lf 1925315) (lf 1925315)) (node (lf 9335178535360133824700) (lf 115461069619256) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1677795333) (lf 3162407) (lf 1677795333) (lf 1677795333)) (node (lf 7046897705) (lf 136352529055820) (lf 7046897705) (lf 7046897705)) (node (lf 8634058124478159274122) (lf 7600923341861002149928) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722466349) (lf 90169349013516) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1204243) (lf 3227987) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 113254932512784) (lf 1466419) (lf 1466419)) (node (lf 8929206034056162730178) (lf 9298023804341949300790) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880275) (lf 115458653700116) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094446217) (lf 3539325) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524816023593) (lf 7822176175558769311768) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398229021) (lf 1135039055815114828) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445854497302812360888) (lf 8560118003799113007142) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1269911) (lf 107213658357800) (lf 1269911) (lf 1269911)) (node (lf 12953559227) (lf 9150341751067296202780) (lf 12953559227) (lf 12953559227)) (node (lf 15906676901) (lf 76974940848136) (lf 15906676901) (lf 15906676901)) (node (lf 140754267586798) (lf 114361826410556) (lf 140754267586798) (lf 140754267586798))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 127556905664586) (lf 1335429)) (node (lf 417827) (lf 131948912074796) (lf 417827) (lf 417827)) (node (lf 1153027620096901280) (lf 9150422815860589019164) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1908841) (lf 6936723444023752441864) (lf 1908841) (lf 1908841))) (node (node (lf 5033385995) (lf 3359031) (lf 5033385995) (lf 5033385995)) (node (lf 10994736873683535806474) (lf 1117012567442522202) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100949364644900102929432590) (lf 1080963973643681836) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211023) (lf 101164465455116) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182981046451145187346) (lf 3277149) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16443138213) (lf 954868679756480528) (lf 16443138213) (lf 16443138213)) (node (lf 1761367) (lf 8855419042361449857082) (lf 1761367) (lf 1761367)) (node (lf 139104933028053) (lf 93469494558756) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14698111115) (lf 113262784528400) (lf 14698111115) (lf 14698111115)) (node (lf 16711622825) (lf 8855256894083166552088) (lf 16711622825) (lf 16711622825)) (node (lf 1135028616763703452) (lf 9150566962934502342742) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889558077) (lf 103365502009386) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 1409392645) (lf 3178773) (lf 134155988795496) (lf 1409392645)) (node (lf 10847144912192706764834) (lf 107214866579514) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 118211393151111) (lf 8855364982673246896156) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117024664621465828) (lf 7674692286165279014920) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 42333143965709) (lf 3408193) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094009357) (lf 1116976278524854288) (lf 4094009357) (lf 4094009357)) (node (lf 1712209) (lf 116553870311468) (lf 1712209) (lf 1712209)) (node (lf 8657969261) (lf 7674737324360576057356) (lf 8657969261) (lf 8657969261))) (node (node (lf 1237015) (lf 3178861) (lf 1237015) (lf 1237015)) (node (lf 1098981675118133396) (lf 963886874261880848) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1761433) (lf 8855392024062220468288) (lf 1761433) (lf 1761433)) (node (lf 16712130743) (lf 103365099356196) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506572230797) (lf 878307490654584856) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399648939) (lf 954846689524023320) (lf 103916399648939) (lf 103916399648939)) (node (lf 942187) (lf 9932890132) (lf 942187) (lf 942187)) (node (lf 141304224719069) (lf 111062620389426) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 10134560903) (lf 3522845) (lf 8707854105766852788298) (lf 10134560903)) (node (lf 3825541159) (lf 1135014321366990912) (lf 3825541159) (lf 3825541159)) (node (lf 50032947060747) (lf 1134999473395957800) (lf 50032947060747) (lf 50032947060747)) (node (lf 15906726059) (lf 9002920909869565952008) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171595) (lf 3260747) (lf 1171595) (lf 1171595)) (node (lf 4362444841) (lf 92364077334544) (lf 4362444841) (lf 4362444841)) (node (lf 50033483997203) (lf 1117010363385823276) (lf 50033483997203) (lf 50033483997203)) (node (lf 1153054011731804368) (lf 91269397528596) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13745439023113) (lf 3424633) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107986675685277862) (lf 6862891440528599253016) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 138003407855771) (lf 981901273039798348) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712130805) (lf 9002902910864219226148) (lf 16712130805) (lf 16712130805))) (node (node (lf 8117414157133615890572) (lf 878301993364799516) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738222026797) (lf 8043744270026546003992) (lf 35738222026797) (lf 35738222026797)) (node (lf 8929278100447367282850) (lf 16375513183) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056863) (lf 134152767569976) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2751602697) (lf 3309863) (lf 2751602697) (lf 2751602697)) (node (lf 128104447402149) (lf 981897981551394894) (lf 128104447402149) (lf 128104447402149)) (node (lf 59929625469003) (lf 9298023796645367906344) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016824881924623630630956) (lf 8707601870102859120652) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3422773267) (lf 3391829) (lf 3422773267) (lf 3422773267)) (node (lf 12282388627) (lf 131948911886352) (lf 12282388627) (lf 12282388627)) (node (lf 8929206034056095482002) (lf 1135007169977614390) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16309182643) (lf 134150351650836) (lf 16309182643) (lf 16309182643))) (node (node (lf 10805780617) (lf 3441023) (lf 10805780617) (lf 10805780617)) (node (lf 11511308765289750265880) (lf 9150341748868272947224) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725718556701) (lf 9150539936938691559502) (lf 68725718556701) (lf 68725718556701)) (node (lf 8255332443) (lf 8560136018197622521894) (lf 8255332443) (lf 8255332443))) (node (node (lf 1318945) (lf 927833893154439208) (lf 1318945) (lf 1318945)) (node (lf 139100906021021) (lf 85767007600668) (lf 139100906021021) (lf 139100906021021)) (node (lf 7986815079) (lf 6051198663690790535176) (lf 7986815079) (lf 7986815079)) (node (lf 8658034801) (lf 129754989428796) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1335431) (lf 3326211) (lf 120960238452816) (lf 1335431)) (node (lf 1466531) (lf 878307492667850806) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 7822284264148849655836) (lf 581699) (lf 581699)) (node (lf 8121098345) (lf 6936741458422261956616) (lf 8121098345) (lf 8121098345))) (node (node (lf 11476770955) (lf 3522871) (lf 11476770955) (lf 11476770955)) (node (lf 1053944578863022218) (lf 1135043458626453624) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405666967751) (lf 102259682132012) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194343) (lf 103363488743436) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321931657363) (lf 3514795) (lf 86321931657363) (lf 86321931657363)) (node (lf 16443220153) (lf 1116998268757737488) (lf 16443220153) (lf 16443220153)) (node (lf 14430134471) (lf 963875879145537600) (lf 14430134471) (lf 14430134471)) (node (lf 16980549861) (lf 8560054952304818077732) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537050976269) (lf 117660831105040) (lf 33537050976269) (lf 33537050976269)) (node (lf 136902151184537) (lf 837753098675372056) (lf 136902151184537) (lf 136902151184537)) (node (lf 1810641) (lf 9150666044325327929434) (lf 1810641) (lf 1810641)) (node (lf 68726792364093) (lf 111062083518506) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 10000343173) (lf 3326229) (lf 7748569368537659473990) (lf 10000343173)) (node (lf 15503532199) (lf 1135014320964337722) (lf 15503532199) (lf 15503532199)) (node (lf 963883583311200390) (lf 8855419025868775440412) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1117024664621465768) (lf 111059801817096) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 81000834017446539126980612) (lf 3547567) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59927477723173) (lf 837755296490422288) (lf 59927477723173) (lf 59927477723173)) (node (lf 7583965263) (lf 138546787221548) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991999184976) (lf 7748569336651822268428) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5838921751) (lf 3285391) (lf 5838921751) (lf 5838921751)) (node (lf 65424633258023) (lf 1135023662652096528) (lf 65424633258023) (lf 65424633258023)) (node (lf 2039961) (lf 8855401031261475225664) (lf 2039961) (lf 2039961)) (node (lf 16577781943) (lf 8707709969688055742500) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506840682645) (lf 954852741401444376) (lf 121506840682645) (lf 121506840682645)) (node (lf 138001394393259) (lf 1116976278525280280) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990885) (lf 11409285162) (lf 1990885) (lf 1990885)) (node (lf 139104664527069) (lf 127555295051826) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13355835527) (lf 3490079) (lf 9003074078436385194076) (lf 13355835527)) (node (lf 57727112241161) (lf 116561319460940) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233316286277107722) (lf 7896026211044618059816) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250155) (lf 8560235080896750436360) (lf 16846250155) (lf 16846250155))) (node (node (lf 1695887) (lf 3359055) (lf 1695887) (lf 1695887)) (node (lf 7583834157) (lf 981877083783626768) (lf 7583834157) (lf 7583834157)) (node (lf 102158438020455122562727954) (lf 1117024657037197356) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 97866467393556) (lf 7852679251) (lf 7852679251))) (node (node (lf 10330428900450345598996) (lf 3539321) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515577) (lf 8855139800492854706200) (lf 1515577) (lf 1515577)) (node (lf 1126020867820241050) (lf 981902372551442508) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 141303956283625) (lf 8707908128071660404772) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 778273) (lf 107212853313564) (lf 778273) (lf 778273)) (node (lf 68723570860077) (lf 9150666008041444212760) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047258149) (lf 1062970465587028060) (lf 7047258149) (lf 7047258149)) (node (lf 974943) (lf 8560226100085774745656) (lf 974943) (lf 974943)))) (node (node (node (lf 92919001325701) (lf 3244331) (lf 92919001325701) (lf 92919001325701)) (node (lf 101716168319113) (lf 963886881576763476) (lf 101716168319113) (lf 101716168319113)) (node (lf 51132727140365) (lf 1134999473396219944) (lf 51132727140365) (lf 51132727140365)) (node (lf 110016824881924623227781164) (lf 7674593209172499939340) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 12013707411) (lf 3424599) (lf 12013707411) (lf 12013707411)) (node (lf 16308920467) (lf 100060658843664) (lf 16308920467) (lf 16308920467)) (node (lf 64327135158293) (lf 8855401025763917086774) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867093) (lf 8560226080294565445652) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269787) (lf 113262784528419) (lf 1269787) (lf 1269787)) (node (lf 12416639129) (lf 864774695634173976) (lf 12416639129) (lf 12416639129)) (node (lf 12839492372788973043740) (lf 9150548944137946316878) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980599003) (lf 120957419880486) (lf 16980599003) (lf 16980599003))) (node (node (lf 2214797329) (lf 963877533915988008) (lf 2214797329) (lf 2214797329)) (node (lf 16980091037) (lf 981870486713892892) (lf 16980091037) (lf 16980091037)) (node (lf 6912794663) (lf 6125057697579801018376) (lf 6912794663) (lf 6912794663)) (node (lf 17249050865) (lf 8707908141265799938108) (lf 17249050865) (lf 17249050865)))))))
set_option maxRecDepth 524288 in
private def p36565 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8748b8516d885245b28a8c39122a144de3279136a20b109c882510f8dee443a87ac42721e9433e2f190cea1ff109c87f507d8b1a41f2844c5eb211111be213846e88d3109c2344467884e119a277c42909dd093610d824c853f087414f44f7885213da278c42909e1110e2128442860b087c1824445884a1112220c425088110f6212843c887f109421f446b884e11aa236c42708d913d621484f4a0d7109c8355193884a464a8d2c5ef220d452e10e914aa24b081c89251a381e60bc488c811a908b256442251a1849a1834168485b90b6079a8cfc89d1207247c481489992b222628cec6a30da13df67be8f82a33720f44a651998d021a0c2eb5197832e425a8cac7ef059607d28c9c0650c2611128c8c21f0f021dec182518f81b6035c016518d80321704068518b85b20b6c58e51898efe16343e544f3885213ca7becf7d09fe3b5a8c3c2190c124434008824ca30b07f41ec8183034d460e27f9026a30313fc814517f8bce18f242bc8bf10ad45f60c3877909aa151a8bdc781079945e614e83cca2ef3d2476984fd1e9545d6304863ca2e71a7c34e85d69bf305141aa495792b2255a62ccdf918b22dac1b28b6698b30dc41b58c589bf30dcc1b4836f171937966fc9173034606946f251739bfa067c6f84e398c1218e26fccdf91bda068471c4b998fca1fa43e344f38dee13ca5bbcb9916ed13ce08584f2a2e3109c33085d699db07a40f7817c98c7010402c8080910b22cc4424b9997320db41b18c62973331d41b38cec96ef2e645bb8361176145be8b0820503de07428b6c10109e945ae00c8021010145a68b19164a2cf0c14016829b032a0f428b2c0590499458e308860d0fdd0bc610b82f0a2c308140be515f88520404279515d8f020f3a875c7ff21d5456e4018416a2b310a42795157807e05c40435155884a181c2205153a01e406c2459024a2a3082c1fd8416a29f1e041e8514d831a074a8a5c66101560a7a8a4c20708253a3e15c82a31d1d451e16791458d561a9c2eb5143842a023c14c5141901e106a89fceaf1d6611dc754513d88fe11d480a4deb81ce03ac6f5513b8fe61e9289cc479206144de10a8099053144d607a803b09fe42d4899d0af023120f648e883c907f22cc41f51318b8a171c3c6512f8b7a16fc3c650778c2641da896c5e70c1208c2895c7eb0fd209241ae81f305a944a6407820f082d449e407820f083144961fe88030831448e3fa840c857f178401a82bea24317843cd867ca23f21ec431511d8bd6179c7a7511b8d723d1a88cc88b106d1da611887fd0fdd1d6e3ad87690fdd445e04c8296911725844455115a22a17942f19038a22b3d3c2f08f50a227408c2f09024a223175c3858684a21f042c27b4341880e0d02886c5eb01a1442e212805f01be1112884c5eb220f01140685105814211a2881c14b220300b40c481f4909f25a442742318efa1dec2eb40d1843208c2066c0cd0026034287fc0a108d541de10d9076a1fb20241c3841aa1ef408c87b9010a1f71e0c2eb50f98efe16343e650f788f63aaa848c0df212143d6050846ca1e71e0c273855ea1e3408c2418eaaa1df010c07d802ca1db1e24875c69d0fdd43a63c587ee83af083c20d41d583aa07a40eb50e786da0d9c67250e58bbe08a2411c86512c6208a871c6a30da90afe10882bf0455438610888630451437e3c087eea1bb072c06750db8ffe1f1a86cc93910cd435e47d8973108143563cc84830cf9434e3e2868aa1a31e642808706a19f084401c82c1045543360e48596a197192433c50c9818e431e0d781bb03e943161de81f4a18721bc49b493992a224e2860c1c1018d42fe3cd8706a17b067409a481b9036252c38350bb8e8205441ac416b8036004c04d808302c705ac0b181f4a1731b1c36087eea16f13fc07a811aa16b179411550b388461b7c07a84dea163046c857c869107724fc41d48d191a2258441247558eaa1d7c3f750ad8342120c06250ab827a1cac854c161214f1d44852c849123e2572851c6a10da942860f681eb05a61fb41ad509f8d460b4a84ec40702761cb41a1909b8ea2426644b897312a5425e3bf855ea12b425415a82b31be542566f382bb1c21022e04f80c68113022c00880888db318dc33fc7590ece1fba33dc427212916be33f85af0cf51b4e36987e70db1425633080ab08d5424e3c483cc81f703f407d81f4a1231ab425847d18d5a12d23e7c7cf0fc61f4243cc14506fe05f2410c82110f1231648e88c491832584468481390262302847c14503e9236e4a288da90f7258443d492f828e07d2478c64b0c923e7a461c81b11e1205e40b892e9123206c448488d902e230a438c87112c62232846c8d112c224da845c96310e142262f48f50a10f21c44b1887ca10b3b4c794831d1e6d1a3e3478e6e90df258443750838bd6405a43fc88f1063254443f468f8bd63ac20a7c9451061052e0a5814f00591a2e34785bd0d1542060a68149005941fe0a18141005941f63bf907b831e157a83cc6d50bce1b5a83bc065049941d61038418a0e70ad415982a11d1d41c635e86b91fcd41be0f581ef03a541b67e884791f9541ae0c5818f08d941a60f681f103a5089e1088226a0cf299c26a8a62a0cb1f8c831c18d079d399602e806103e937de8318df7006200d47324df7a0c637dc01c8de4a0c700cc01b803b1bcd) (ReplayFast.packedGroup 6 0x4a6e1ce929aa5530fa41f08ca0a54f04f4395851aa54b064414f52a3914e24aa950c3f9224d4a7e1f79126a53b0e4c94dc80908354a6694c827104c63cc294cce3104ca381294bd081005a0bdc1ac50ef813e08748775295871e4502949c36b02761cb411b529185760ad473a528f85760ad4735528d9d3a0acc799528b9ebe0acc765528982a214b2943c72b0e994a1689f896920290416084810503e94a0e0e9914d03160a7a940c01124ff006c067527d872205f293dc18d03e949e62c385aa9b0f06341e84b35966a13042658d86966b2d3425f8b34a4ef1f8c3c2878920f2175a90dc075243549d611d82d4a48f1ab406f84b28c8304fc923463f8c7e16ec3205273807a031a938c4d124971ab4925526f859a49b60f9835ca4d701d40b0526981be1342933c65f053d499626885aaa4c71dcc3d352619092227292fd239034d497601f8082a4b705241aa5259a222020a92bc2e705c2315292ac89f12e1494e27b8514a4a304f403a842d01aa0584420921991be23ec90c8496a49f463c169524d8852109c2ae524b81be0b4a924c18d03a1491e3978340a48b42448a59166a3db47b44705243901e16aa920c7e30fce158491fc1f1096148f61c1841b0fca1f9c918523b92de06a291cc855115548de422885890bf01342fd885ea46b010c045523392de1e922a3c1850a8d48be11d82cf059a1fb4917523184760b4c917c1f306b5459e06f91669107207444151fb841247ea916c03f222200b2915d111010148a60c7858703a5489e0cc83cea44b215445d51c79002471a911c059005948862f5863ca3fb060c8fe521f80d2058290ec189031600b28fec3e123f9486e09d8160a4331f7428e521783ea0d3c16a52158fca1fa43e65213905624f2908c7390fdd483e3c283cf0de31bc43f7520d840e482e4068418a413205c43252078fce0b4a902c78907a1480e3bf85850f9948060c183d9035147fe4658452a3fb1dd41da51fb901616aa744c2b31d1147e640686d6a3ef252c45b51f584fa05f28f9c127023e00b28f8c23b23df0d6c0f9909ea3db23fc28e51eb901e47828f4c2cd05a61a9c14f51e783e605f22a4c77908aa15228d3c40d234e05828f2d08106b5478e3c58562a3c3082c1cd841aa3bf04440af51dd885a476e39791d9827e14728ebc14506b1475602180c886071e140c8830307a546fe33587f30af206143b984550f4e46fc2a451d3920e21324b7c85712dd47460c387790769473e0c38548a39b05141ad51cb82f602228e4c13d02c1471e10485930b5547160c78560a38713fc80e51c18c26110a8dfc8b312d946f62f182c1219e46ee86c867ca37306643c58560a36f04440d351b5876a0a4c16851b3906622ea8d8c5e90c7946be01e91ad8142033a8d5c77f0ac146a634b842d092d469e42488baa34310b4229518b8d1a46728bed111010945a635182d0a2cf1ab416851398c0e18f289ac5eb22e944b63b98546a24722144305117840e106a888c05500ae07d242fc81d10bd18e62f38638a1e3082c20d41e783ce24a2875c6a10dad439604580c701ae0b3286ac6a3059d43464228160a193087c8b350c18086432285ac5ed222142b610d91a0a13b086c8b4416b813a05aa62cc21b231d2dde01b90ac92fb1784868497b8bc243524bcc36b213925de878901e92eb0b5c8c549738b3245f24b4c47b2271259e3be90ea92c731645bb4961843644b24acc403224525461089134928b193c88b491f9016075a48ec03b2169243e10890e4917f00f48604461807a0212111c21104450a5610a82948533085414c4297842a0a5a1a1c42108c108de20383428427084c11b4239842608e211ac21304691176210845c868b101c1a24229842208a2112c211044908ae108822a85e7085c179440d8806103226ec42309b910ce20f843289b3108c26c44e18846138226dc42309b515262cc8548892b167424a485d917e217245ec8bf1179227e45f889e909722fc4254835917e20d20f3c91f03cd23e648f88f890ab247c42a48dd923e2372472c91f11c922ce48f890e9067247c4194849923e2122007c8b3001d21b6459886c905722cc41548959166225240ec91d1039246648e891891d324744744829923a20a2479c91d11e518064a28600928725144a148e3928a238a466c945119923fe4ac88fe91972564465494b92d2259a484c969121123de4b488f6914f25a4453492592e6249240fc973103d241e4b9890691f725cc47d48df92e6237a452c9731149225e4b98896927f24fc4a54917927e245a458c93f1161228e49f88a2922b254448a48d592a22352457c951115d22264a8888891cf258c47348a192c62282443c963110d24864b089209023258440848eb92c223aa3f0c9790fc125c64be87e0925725d43f0492992f61f82493c9770fc124964b887e08c0324ac30045b9924a16e2491c9230b71248649085b890c324a42dc485f924e16e20f3c85f03cd217643081e690b321740f3481f90b2079a007c81f001d207640e800e903320640074815902a003a408c811001d0ece20283b2876b10141da45478b32151a28dc59b0a3514662cd85188a3b166c28e44938b3a124a248c59d0921125e2ce849688b7108422d445f8842117a22cc42108b1137e21184dea30f09dc8c34c6384ea318a8a0c20f2281459610d9164a2e3)) (q (ReplayFast.packedGroup 6 0x4e72945d2912515486e0ff921aa857180ca15534780724d1aa1ec03b04514ec610893b0a5b70ab496d527d841649f2956c0db255915260c38548a35312fc8d442af855e5102a11c27d28795066406841a829b0534a1153b5828a4ed21d9c3e107654b5628592d4a4f3082493c5229841248a28bcc78922f1251610a8944923b084448e52cd80825062286c50d259945464019150a8970e3c20054498bf217ec7c25447888e3d0aa22d29904c209bc7075443807a032aa20c08f0c960a5aa1fc54b08d950f62f4876322e950ee30186050fdd50e63968340a86f0a1c2f5828ea86b161c8fd5433813e026c16854318b92170431b542f80c610faa16c1ef03d6073aa15c6510bce175aa14c2850111509e3058440a84b017c0fa542384820d6aa0fc26d2531402ea0f94230896402aa11d41f1c82111c723541fa83e38f2a10c27f0111507e805844d2009402e8059020a83b17ec11c541ba01a403c3cc9008a0171134224900aa8330a0c88654178402057a4e1c21b084a184c11849c19382270c2eb4aa183fa080c1008aa0a82b245447754139fe611dc7f654118d4a175aa07c5ab03d207b42b087eb0961130e06a84c30d2e125aa06c6ed0e45502e04f829ea8131f9c3f587c6873f20241cf5407879e07bc1aa5405840e105a8dac17f03e246d2900c1fd2401500e37082f0a16300ec8588228a80323ec4a953af84ea02129a1c545275e4d0a9ffc27f010d467e108891d223e2512462c8c510d514668cf8518a7fb42bc9fa53fb838a47529fcc17b010d4f769ee851ca7ef4b3c11453f5807604629f9c27922c94fc62e685bf0d194f269e48626a7df04c406653ed8072177c1598265044d4fae1f082f2a7d3195c14f53e7908205824b8c84b12e14f96009829ea7c7210447d851ca7c309a448753df8e96255c493405180a220429eec8ff10b14f6e3708706a7b30dcc85553178b764c5a9a2c2af26894f5e055866108dd4f564ab8750a7a704648cdd19b0e0d4f461ac835b05f24f3e12185d6a79b0ffc3e553cba21e14529e4c93f12614f1e08084f0a21f10a488753c58caa119a9e1c05b087d4f0628e93bf88961d429dec78b03320f429ddc3e707c22e721cfc20b073e106a9dcc21b04320a228e0c06523814ede1fa915ca1bf1ffc86f53b587120d6a88cd11905e54ece02982388eb718ec31e86a10eb54d0e048847926854ec6160891ca2870bcc43f9142a75f16dc26f53ad857a08aa9d5c7c5274d4ea63bf855aa74f195c34653a58cae1a229d1c73d0bad4e8632a846aa73f19842365209a412089a9cec48101ca03129cdc09108f602fa9ccc17902d207d296cc5af0cf21bfc96c5397831e158a9cac8010f914e4e92a8236a61b09ac98653918c321c0222ec0910c921172382c90f0c4a1c129c6d0bf033e253441e90b6a287192c15791429e77167c79d508b88963d52430c82110c12056845881488bb11ec22e44dd82321c1426e815527194e3e47a883f02314e3628b87450a814e2e38f87c8a5131d0494453898b7a16ec24c8441270f006c2355385807200d46f7537781f20bcc9bb822aa70708e4176888910e54e063fc937f881a4dbc3a6537d924a4dee4a98750a6f31794370822905e24dde4458862a37746ec114537581f21b9426f537380160bca9b8c6550d194dbe45e895ea6db24fc49d536b85e622544305369911622b2651c3e719454d9e0e380cca6cb16f42e68722a6c717342df878f0d194d863cd840b057232ca9afc86f04714d763258678a6b7008c9acc01501954d5e00d80caa4ff00f493f5355833a03329a9c5cd0b7e4d463e2868ca663179c99850bf89fe1b7c85f534f80b64c429a6c7490e094d2e0b88088a69305ec04153478582089a9a2c64b12f54d0e2a2845ea6830164988533f8dd6456299ec15b01ea046299dc6d50c6d4ce61b18ae6a66f1d8c31b53358b3e0742999c5e70d921a22998c6c90c6d448e3279123226d4cbe1b5837119194cb600880d0a657171434253298bda1c8c2e68684a64f16ec992c5c50d114c8e07f8304a64304f4943931fa14a057a98ec36119f54c6e32a90fea63317b43df8722a62f171434653158dd604042869158a627482431350dd807a028486e5311807e4c3e0b88082a61b00d4487530b90c60892984cbbf260b4c1467a530792061472982c36306d63492553caa706ca2aaa981c8f310d54c0632a90f4a4ff49fc04152ff838e46b297ec1c7019d4bee24c867aa5f3152c87a52f78a3e4bd602d8442a5e7005401180c8a5e30f8464e52ef913a21240af52ed90d224fc38052eb8dd61c8a974c10b0dee0c12973c6550d094b9649c8676a5c735141b58ceaa5c332c41b18c98a5bf176c35a8678a5bb023c06152db874e192c8a1519fa33e4aaa96cc5b30c4d4b5e01d8119215e08a296ac51f22bd4b4e3038442a5a31b9407c84dca59f24fc43452cd8dd645b2965c4050eea2492964c89711694b1e10e821b059d4b1640691e0a0ab135422a856720a94b0e40286350da11bc637a86f0a5831dd43d342ff85fe04343758334a57f00ec111471d816e07ec0d4470f8e1e1c748a252bd8e561d2a95dc6570d094ae63f287ed0da14ade395813d0a394ad61058412a567208c11452b183321e2c2af43b383061dd41d95243841e490a957c73f06b94ab63f38e6505a54aae397813f046d) (q (ReplayFast.packedGroup 6 0x385c57647478fd61f9c3e487471ec60ae47c68ce10f363daa7c6d1270fd61f9c3e487471ec60ae47b5879b1f1732cc7b8c2e915f50316396875081833d2c23b8f448007031400180c09ed742247b04f638e8e3cda7aed07501993cee02d91549e730b7416c8c729e231ae479c87991e75385e1748ca498eb31d457582e5159d378665282e5189131d617382e9188d1d1e3f587e70f9208bc3a34c6f85be19b43378d268e8f17ac3a382b91fe91d1e2f587eb0fce449c3a38ff528ea0b9467092a907ce51e46004c679f1a0964730479798ae0b9c57d4747995e32cc25dc66b19490d3e63d85c10fd61f9c70b8f110f92319c20a84bb1ebe3ccc205834f0c661d1c1518e6d1e42027c16482c70f2750dc01e8339066203fc016805721811d1e7b18cb319621e7419c86ff1eba1444654434f98f6385c7888c6709763ccc20587e7082a1fac3e4834f05463c841638f0f04ae3dc4639434f9e663d8c20587e7082a1fac3e487ed1966311c3ce8339066209b412b8f5d1c223c3c84e82f5069e32741f08bf5037e06cc8ca44bb8bd608bc7f3840b0fda1f9c3b790611bc2378c20a87eb0f921a447c882a31f620b1c7c586ad04ae31bc63b8c7518e61e5c3c9874718da1f8425d8f6a9f233f9c20587ed0fce1dbc8308cb31962311c37f8373195214f45bf4f118bd217c47af4c679e22319a70fc72d0d7e1d444ab894098cf1fac3f387c918f6385c70f82a318ce3c841638f0f1ee23e6ca3782d71f213e6e1518f211cda027c83a92731c220964a324f9192ea31ca7b8c7e705be0b8416d946320ea2b52633c2a3056e16f42f58c671d963ec416d947d2815387e63d8e171c3e3cfc7af4f6b92861afa79fc76d0c7d387e3f587e70f92387c67092a906120f3c0f4818d083230041f38cae9c3f51d43f587e705ca0b9c1848aeb08324e74a264e179ffe17ac79f4c7b8c2e385c70f86b51ee20ae41538c7b0be23c9c78a826f058e0a247b34c7b9c3e385c7b882a705721ad430b87eb0fce1fb43e4876f18f63d047938f150e9209bc7e38c8898f708bc30b87ed0fce1dbc15382b90d6a105463d826f18e632241b283710e9231845ba8f9b028a0b1c1ad4c7b854e0ae435a8f91058e3dac12d8c7a9ee31ad43f384150c2e32bc7b885f128ce3c9ca2882890fd61f9c38f8ce125520f9c1638d87180151462f887e7082a32bca338f270c2e1fac629825b25323c1c84e87e70e3e4aa417a9450a8cf17c430b826f18a60a2438d8cdf1ee70d9411d8c969ee31ad43f38415195e185c3f587ed0f921dbc6708cdf1ee2102c954879b07ce3cd4600822f1b0e314c163825b1ee53dc635a862518a608bc7a087491e4d387e3f38e17082a185c70f8f710be23cfc79982a304de102c79082c7051231cca27c2e115a93dc670f87e71c2e105430b87ed0ede3dc479f8f331ec60a8c137840b0e923c8463a8fc7858e0a227b8c22f1f8e0a8c3f587e70f921054a27946f04de3dc41638f94a89f1f9c20a82df05c20b6c56a4fc78c2e1fb43f3876f082a40047e3874904de08bc911cc8905be31d270fce171e9e08bc30b87ed0fce17c43b787eb0f92105470f944f24463dc4a2ccc530c3e31527b8c25b04de3dc2911c5f10c2e1fb43f3876f1c3e1fac3e485c1058e0f440ca819128b209bc1388e330082488aa27d2a9289e18841728cb0a89f311c62b83db1889387e8008fc70e9209bc62a4e178c2e385ca278e1f05720a9ca348e6d28ce3c52a34c22f1c2d387e35a822f1c3e3cdc38f9468a8d73d1423d8e6ea8cf027c16394430515513e70b8f11845e3d3a73dc01b0105385e70b8e7b0d6a3d9c12d82711e220ae41538f09058e3c52788cf371e221c7ca338f0a9e231fac3f387c919c24aa43cd8f111c26513ca284f6798a63d9615c8f369cf7385c7a74e1f8c2e17ca70bc7eb0fce17c43e48f670d6a385c15c947519c24aa412d879b28d63e0a70bcf670d6a1fac3f385f10f9251c415d82a718f6096c1388e1f1c2e39ec7b2804128ab027c0654e1f858e515470f4c7b98f619cc64554718d6a314c12d82711eea38d4a2ac7eb0fce515224dc49b21fd3d9e3f587e70be21f242de94771fee0adc1518c6705b6096c138830928e251ec740940b1ecd51ee15187eb0fce0b1ca2a8e2498cf1f9c633947b28fb0c24a38547b8fd6518ca3cc18d28bd319e6338c8b07be31aa633c2df28c641d463b83df18cd51de3f587e70be21f247fb947504b651dc954946b1f0151de3f587e70be21f247fb862328eb1fac3f38c5728ea3114a2f945998ae51d462281e9031a1064a2c547587b60f84623907517c551ce02d8440a8e31fac3f383cf03d2063420c946f05ae351c1f48c20a8df322c1f28c72a8db1b8407982f2a8d70c24a2854698fd61f9c9548ce1071e0c3465783cf07ce063460054678fce4aa418694509cdb39b415c82b71ced39b673682bb1e7d519664583e917d9518e1708ae507d22aeaa30cc7707d22f9aa2fc309079d517608d800b0185516e0799402a8b3315c5f183e7188d515e1718caea8ab42741bf8c62a553338465092a907b641d465754538f363382a28c7eb058e0f32a27c3472139513683a92a905ce510655e8ae907c22bea9cec1e9079d4aa660092a919c14dde3729376a247108489152778fd649da9a6c5dd2699146609f8518a71b17849c652918062) (ReplayFast.packedGroup 6 0x1ae478145f19e021ad477f445f89a2402a09cc34f0be204e47e290d11e4e3dcc03483d50fda368c66f87f908be185c13e8647170e4ed457b8c9704060d943968fe88c8f1fe41008371081a22e4422864688bf0f547b98f271b46337c3fc840300d2284c50b85d90d220a2457b82030d5a08ec6638c970b3a13041b2872d1e663cc420688bb116a20cc472845f12493c9e7b987e71e4e421620d820b01113c9e6298f730fce1ab48428cdf1e4e337c629863f0c4a3cc2842ccaf210a331c79d9087170e14e48628cd4a10f0db4795842d210d42163f387ed0e361dba7b9d08505220a1c3198cdf1e523dcc8685085a10a43468a08caea10b314c3f3908519be3c9c31f9298a10b1ab466385bb210a2e1c29c8cd5087a43162168f42a10b0db403c8e049f8b04e41a790851f8a0e3c1ea8caf072e337c03490c502f62e1a862c7f906be080420688b9108a058409d908b86fa325a844c3ef07f60fe41bd8ca119c2300464b840503061dd43f881e78e5a04ec0f35085827217c4842838f1e7e0e3c1c98cdf18a62bdc31280771c1d421609c85f1069e0f5465790851f89421e29a8cd4a10b0d7c1cb837d072a337c64b8b870ff21cb4100840d117222644ab929304660a2c30b87509f6301e43128e0e9eaf0a1479f4f3580c639ee8f490c50599383684382389c071ab42684cd78696093264ac07500f22b3a1d7cc950d720eba64acf5f0d7a3d6a50dc09d0dbb06d406746b78a5e10f2300cf5f211638421d7c6b51eb104e609c9141075d130e0098e7a875f04e42f887ed18ea368c70686171c063cd41d7827d1bc21ab47a786b909860ba41b286b6898701a45bf8ca715d6180426191ff11c11ade7d88ae6875f17c409c8c751c1a380c79a8f4f0d6e1ae414385e90c2e1ab411d82c7047a45541d78f430dba0d945bd8c91085a14dc64a46dd96fe329c300c42d092314dc65543af850e08cc6d18cb1171232642018cc90b3a286c2ec86910a6e335c397813f085a147478c8f571202241447f88e30c02227c4938491068a1b741d791229c07383430b8da31e6a3d3c35c8e0300d209f43f68de106e20dac646835b026e0544655872b20ae1ab46535057885a468428e88fb118d380e6d182871c060dc41b5823b19193cd62f48f330d723cb479a859f1e5e50243cc8f8a9fff4a4c964840c9c1b368c6f0861f1e99381e66883711951380e6588363047632626d2c36516f5368e3f387ed0e3618cc3b746bb9c0e312a09cc5f1069e0c7c09c838f072618fc2f94139869e17c47cd8fc5049e0a1413d837d072a1ddc1ea835f210a0f541af831f060e1aec7cd876d1e9e1adc35c8fff1c26380c6ff80f30dc2368c100840d117221140b0813b02720bc443882349b47382c7098da31b4a1a446588c8d0e5a1d442cf895328123834492879119653ffe35b83d51f361db435d835f02b23ffc174840d1172255c6f087510e5a2b9a7ffc07515d53f161a785f11e7e3e6e18f85f283b7254c4af8897117a08dc0ed840c9e1f0ef405391e89d8b0ef414f4e07885a313a35dc5bb1d8a187c35a86bb06be381c658837d072a32645c4813b0402103445c8845243e1ab430b828b1c2208f4a13908a9d8b1ad435d835f0fd61f9c1cb838107323f143568ec51c223e6c84e8c4704b63c3a762c44b1eaa14d421e4c7b863645022f8cc7b1d8a17c41a74fe9881a4f5445c45f18bd617c43f387ed045e0c6c629876f19be3c9c7e94fe78a7a2e1a7e3caa505ce2d927e2cb6505ca2dfa7d8d3b50eed3e6e100840d11723d048684f9983e641fc7c8c09f05993dde2978af29ecf07b40e0808b05993d0609e813b0a6a325279ec42d0a391dde5bf82e9154919e692b8af88c8f058409b813b06b6325a22fc64701aa03b424a849708f602442fc8679126e2304490877708bd3c9e1b78373195e43c45c34f158836081c0664f1190f62512784caf105d232a2762cc7b18de08bc3f385eb0be21fb43b78cdf1d4b18946294e6d8896403272dc58f0f8d31ee6378c7a9c0f32c41728c549bc332c464dc2e915f131ee117914118e931ce76280e31cb531be18d834e8f27072c0664747820a13da25dc45520ad0d3e2e087eb0fce31ec1a7874709760ae41538c731cda3cf47938f150bd2027c3e482c7059231bc3c982b9054e3c541638f0904ae3d9a639c2a705720aec3f384150b7a1fac3f685f10bd61f243b78fc51d4a3e64a0582c71eee095c6378c73045e488c1b28c6105ea501a639c22f18e531be20a8c6e89771f9c63d834f0e8e10543f58de1097632bc64d840b1e6217a43e494531e69326e3f38415195e1fac79e8f270bd21f247a08ce11936314c3198cdf06e21bfc5c38ccf025a0ce264dcf270fce1054657826d06da381c5c38171067112ee3f38747082a1fac64d84bb0bd21f247888cb308163ca27b5c23b06b53c462f4866b0f363dac79a44bb99361f9c3a384150fd63cc420584bb271632ca25dcf3108161f9c20a84ba99371f9c3a384150fd61fb479e8f270bd21f247888797196618cc671836506e2326c5c58f8d84764ed2788c5e91e223d026f0c7e7082a1fac3f685f10bd61f243b78de1195e338466f8f8d08161e6c7f44f8d8bd63f141b7822f18a537863f38de09ed7102c6524de1882a378411787969bc319ac1178de08e8f1d1c2f485f11e993d8e1738abc9c2f)))) (q (q (ReplayFast.packedGroup 6 0x447c1574ebb994e0ba45774df39d9637cc2258eba846b3f8411a5053858e3e827f0c7e71fb331140664e1f8c3e387a79ad0230d7a40d2788d2e510cd226e7888862846b04e411a889b056a1ab426886ad1e6a408a44dc23502720ad416f82e10d5a2c5425f85f189a2408a11ac0af067e04e41108691113601a411a8caf15ee080c3568cc701aa1304076882d11be125c2168cd5059614dc7f042cb82f609e42f8423591360cfc09c82210fda1ab411a8fe100fa509c7c684d10d5a41d403482211f320b2c14486170c6637847ec83651f993f663968ca70a6e32ac09f90569edb3db47ec904d8bfe4eca165cf9904fa39dc16582c700fa1ab483a803d049e17042ec8da3044a3784431861f06ca21ec8208faf194e10b48298cab24e608148814fe1807a1b7404184c300aa08f402b8289218217a419c42358d5a134411a45f1807a020c261805500ae49cc8f4820924f508d60bd8279050a1ab483a803d049e08842ec87eb0dba020c261804b00aa015c93991e9218206341e785f10076089c431886f1fc20cec1c582351bc2187c7c34fe1872e0c34842489b867e04e4110889b195e3f8414882870c2e18cc119823b19be325c3fc872d06ca25e45c3853719aa426c9554fe195ee02bc4a1c6ad198e32bc4a18395170d250e1af84c101aa080c03a80ed105e211490d908a91371ab426886ad20ea0cfc127813904421a447f08291050e185c2f4863304660b1c11d8de1209a3e643fb872d12f23e843bb82210b7e1764112886310f6414c843817d066a04dc0a082ef068a0c1444d83a512860a5432586bea10f04a48ea4fe1867e04e47f0839504420e5c14585e906fa42166f087770c3e1fdc1af8f990e5a04ec3a8895d12a6257c4248897117a486c1a08aeb05de0804a0b840d021e0f5419b4fe1872e37841198fe0a0eb132c25f8aeea09b08848268291050e185c319823b1bc21fdc7cc89790eee08140665053928a023405082970c96414a826c3971bc23f8630f87f706fa0e543bb89791f3332341748ae69ee7221c43282269ebb07f41f38958916f242445b41d9885a187c82641ad830a48ec93141ab835607640d64e958076089a740c773124d36ce29a8c4e867f04e47ae833f04a236cc15a907305660b1c7404db398de450474a8af70d5a331c06a859d18de1a446d98c0103f60e441c98b8719be42248934e95867e1ab4637914105b60b9c577859d04a21a443cb4db58a6e2bca3cbc39107260dec7e3867915ce1fdc203872d25262264893892707de0fec57487750f2d07860f081a69b6731bc3f38c4587f241d219fcc6f067e4502569c0b718910cfe7b38f730d5a31bc348839107260dec1f783fb060e0cfc6298c8317da322c6448c6118d60a842ce87f123fa101c3968c44867f1ab43488c7503ce0ad4150907305660b847aa8db51b660b1c74a8ae515a62b443fb8e81067e47f4622c7752545079e5678c4b0f2e31145b28c55188607ec2ce80d50fe610140c1877503cd3dce7b383f918dd3d9e8938c6e9ec713449214f5d98de180463787e71eb931d663a82db1ec531d655d82e117c531be4728c7518a6515c57b468f8882036c16643af80ca1ab4a13434f87de0a7a09cc139069e0ebc7f0822f166a0b1c14486170d1e4472222c10706690d3e1a78139075e31bc7f0822f007a1704222827d0dba3bfc7b38f991ee53c6616f82e1162d111635684d108893c3e16f82e1163d111614482c71e1e016435685bb1e321112838c2a71e253c6622084471e313d7e01e8f5f007a51541664fe198de0ebc09c87e7210a23927efc3b706693d5e13782571e193c563fc8fc498df0ebc09c8c6f22823c527aacae305c2322278ac8e5286e0b1c1178b3498df0ebc3f38f15075e04e463794371eae17ac1638f549eaf08bc1484e77a0e23f8435a8fde9c6301841264e159cee38c412d8e149cef09c412c8f6e98df239409c4b35966a39da1d7c3af1eae31ba347c2bb0d1d3ffe5ec842d17913f1610091a69eb3014ca0e4f559eb23d3a78ccf19054e3d527d8c0a101953e6e5a682dd1a891b76261803d0dba130c01e88bf24b13e467a782bb1cdd2396472897505be513a7b9c1f51ebf035c0654f59854e3c5a7a9c19907a53ce60608f4e9e1f3c3c7af4dff9bfe096c7074cd780c2335a637cc6f1f360d3a1d7cc6f02720ebc1a74f218e5a429c90d4e0387260e447a98b4c875f380c1d74e779e420a9473b4f0f854e3c7a734c0cb1c17035c7c8460187f203321d7c6011e1e0eba700c2a71c010ebe300838f075d2cd615d82a71cd111161638f38875f180420783af0d5a11147058b349ea73ec455a4e0b85b2130464144458b76382c7ac8f3908960b1c2228f529eb71fe41008ffe9e733d6c1538f1a8c030ebc3004f359e062cd659984b91651180647286010eda185c356835f07aa0df41ca8f47166a3c0c58e8b05156a1fe43968f2784023fa2781c2dd098234ba300c6ad051608f416394270c020a9c78f8f1b089a38021d7cf03075e3c3e3b6838f0c7d3c0e17082df0d5a2c5425f911b1eb5396e3f587e71cb53c0609e813b19fd3bfe0f88f0f05993af60318527088520ce03a8e44888b20cc2224e7b8882402a472cf3912ea2b82323c66f0176115475e44458d5a1114885801b1e6917c632385f090671ab429394270036036c73d46478d7a) (ReplayFast.packedGroup 6 0xb6c1708aa29e2704fc28d4e798f8a490a5f6ce0b23d12b2e5658bec9917322c16c8b4e9c071f9c3f683930edd3226034828a990708ec1444c6b9e460a9473c4acb98020b645654a5195b20b8462541398cf20b6c7aa40938272449c04986ad14a1318664482d9169925c61bd835f1c060b646418c8b18c231ac2ce87f1080e486c396877512e1380e1bd8ae1160a2d3c70186250fe209444bc4f0187f61a2a741cf011cd60a847414f0185660a947894ee3854a39ba528c68b0f8a3d8a526d1250d151466203872f24aa4aaa09cc13918dd0ec655a82dd175d0e862d581e90abd04e604985e70bda1f9c3f6909b0b763e4c1d881390d5a51cc1d080930bde179c2f687ed1f36293416e8ab516663e34582836502f605c429b853d05122d0c59d8233085a14647ee84ff1dc5293635686910fda2ebc6978b1d1f1a03542608ceb0e5a14dc69f842d027e25068f6849691c7159c371c455202904e6049910302720ec416e83a11f2601a404985ef0bce17b47cd86e311c63c5409d90a71609238e1f28faf169d1b8e853843186e20d8c681413987420ec47c980930bde179c2f687e70fda2c743568d2f02723e6c3b7838b0a6a0d7c6758f010dc634fa09cc6ad1a5e2c74781824f00d21a4447190a701672c7406a859d03fe2944526815519d604e4203813b24362104423889711be207c0a79439092a125c07b809701da10c482680b31029238e1af836b051208ec67543b1874232bc7c980930bde179c2f685d90b762bdc356947307621fb45c38f8d192e1ab4663853f11c60d9466f48e3970e05ec0b8853705123354119842d0a323f7479589511dc50ec63568cc70fce1fb41d8876f071614d41af8c971e823354371d21b085a1cbc9f143b18d5a331c34890a70761193609e8f89085f435c0b043b1995e337c1b887f9098203542ce82030806285c5098c970e5a04ec90d8841112e237c492881f0682125c24a864d076203dc371842f26d51afe1be8338874331bc7c980690126179c2f687e70fda1ab447182df05d23aec35f8de10ede0e2c29a835f07423e6457981dd0eed1afe47180930ff60b7c35686650d2241d430f86bf1282255c8628f991d870d9406248e38d5a3e4c03480930bce17b43f387ed11c61dbc1c5853506be0e8476182e1162a2aac57e81dd16313b0e3bb8ebb1f32077465548e38d5a024c2f3868b09a2471c06688e305c23c3c58a8b131582187c25f80bb1d85238e0669075194a2bac6f08bf50c3e02dc76141dd827610b4397851d12022414471884b235207740b0511b8aea3aba881c5e70bda1fb43f3909aa18b17bc2f390a784760df4144509b872e1dba7c9cf9318dd3e2609e8f88a1170bd49db50879e9a098c7235085827650e2829c2ef287141062b0855b032645627d7c7eb0fce0f541f187cb0b262b2a7d6cb0505ba33aa7c9c0930bde179c145823d0d5a509c22f4139963a33ac09c8bae9f1310b4395851c9f0f252c4aa4f858276057a7b6c57502223bc270fc7f71c3d3d662c285609d97167c3e54eb7913208da333c61f0ccd3a364ac91f724c53a1e2258f429cff4acc03d4e2381f6054a70bcfdf281531ce396836b0ea1250e2b987a891c3041c0fa48cb8e5a04ec85440938b86024a229c5ff08650cfe0b08235a14a1d32049c6ad0125084e1c78cae8273486c9309292812704e411a872909a2024a108c15106b5024e09c833f046a114c109863319be2bdc66384c10b76093c2ec87ed01260a1413e9473119608449a3886310ce21bc4448f6d05d60dc41b28b871f1a325a108c24f1d6e084473f48cb9f12410c108d0872099024e09c833f046a114c57b84c1049e08442ec869118e64e14113886310ce222449c82eb0ff2024c82994371286038c72040938c96024c33b421389a2084a3f0cde91d0e112c746421382720cfc11a88e108a62bdc66384c10b76093c11085d91c2e51cc465828906be3aac9a3886310f621bc3f0817b15ee1304a248691170e084c7ac8f7a8427130406a8f850426125a465c5bb28e6093c2ec82c7047609e464b8eab268e218c433886510f621bc4448817055e1f841758f9311963eb270bc33f049e04e411085d905220a2c1638943268e038c4318e2310f60aba4a1c38f128523862298af7198e13042f8421384262384422921a91970d942fc862688a74a5422947e18b7651cc82082af1f5e0b1c8268f868ccf1fdc4bc44538e521ab475d8667049e17642dd907528e6114c465827d1c2e4d1c431886f1d961f842688f7a9d971ab483a84d12009385e35690751d76385c218842f1d96421c11c4ecb89a239fa70bc6ad20ea134475b48cb88a61ad42dd86670d5a51cc83a8ebb049e176470b88cb268e218c43784d11f0e1f8482048cb8d6a1ab483a88ca9c2f1ad43569075049e0b1c76548cb89a23b0a229c6670d5a41d4034824f0bb21a4470b86170c6609f46f087f70d7e25044658453210a421e437930aa10b1ab483a8ebb0fc213447c44fe1a6be218a79ac01d0105385e35684d11e691f86218842f0471199e3338729856a0acc75946678d5a093c2de85d920ea4e14113886310f63f842688e170cce43dc33d846b011a035c14b905305991c9e1748aec812721ec2ce8945052e0a540068093080a1dd424a88e30fc21c9c39489209fc31ab483a85f09d9713447618faf268e)) (q (ReplayFast.packedGroup 6 0x167433683e903563c6438992a315fa101c396836b027629443c8840105fa1be427284e716321d4c58d4791a0021e447fe4a518b062c6c8df8b128f231cb420387eb0d221fb42b887911636249c273889920a61be20d5c7f70dfe06ac589497192e21a8c0588f551e5625c63518971228202c41c7813892e3450489380930d46211c52886ad01621a441fd83ef06360e3c04489709c3f1fc40fc811119171bfc7c54a518d4602c417082db0d5a1a449c5912722820d7c1c783fb14a22b4464584bf0cda387a9c5c37b2281477e0fc91dea6f70dac1b88ceaa51f0114045528da51e4a3276dc2b505423b6a9b7c3f31e114da6183830f0521418e17e93b69e130bf4831458b8b163c22937c2fd0df1293e4db836b143d263e4c789a305ba293a4c7c2df05c2263a63acc7514a60b744d24c7585be0b844c84c61843a086c10f926e959731d4565413982723182645cc8b05b60b845724ebb89723aea8d4d2ab0e5e46a444e532f87264502985c6030c754c1e7e68fcb08ea3a5a965c7bf0d1944968929024a5530e448a0525f824205f26d9c37f1b6525660fe83e712b24dbc0ee5227816e446a880c4b9202143460c2881e9f8b04f439582010ff20f9c4ac8fc5117223fc4ab93c090e716742a4877910e507860fc81e1081933366608cb708aa33327f3c11104020f9c2bb895903c322e445d884510aa07827edd4011f113e662978cd49f1704ec39690c49edb4da41f54e8185fa489a3a9c7531d013cf60f484189d7704447b6859f1dd928668399022942f04448624a158ca21a1a509c18d07e60bd41e7492b8436087c1ab41e183c2057a444d2cb0eea0f844b287a490e7242449543b387660f840c1925e908f180c31b47958ca21a2211ac6a9282102c6351879501623f9c35182350a76337a11ac6a315ee1ab466382350a5e3354326c1ff0c9902c6351879515ee02c4667449585fa0f3a1d6cc0107ce33820eec7f10dfe1d32058c6ad0d461e5466380d50126285450c914503ba1a443f683ad170e02c429a8cd5098225049518c96875b1ab43518cc701aa1a443f68f8d0a6e325c66a823789822502058c6a30f2a02c466f423586be0dc486840b183fe1ab43518795198e03542ce8093142a28648a28a171426077412786910fda130403a82351d76325c203836b0e5a04ec90d8841108e225c46f881f029e08dc1a08497092a025c076904d00a603dc43b887510e62074458888901620bac3fc8f15124a0eb41f54ebb8d46285450c91450fda4a8a11ac7f10dfe4a8c64b836b0e5a08d490d4e0f82a24c1c9444d778032009c06747a981f604d23cac1dd0f2a1ea43568ebb0d461aac83a84d10a6a10f46bb8e0e9e13139c83d4e5ba0fe44026f0d0352042167c817848308ee3ac487f901695d34aa42a0470f8e1e396a3cac1dd0d461aac35680930d221fb483a8637265e3aec6f0861f0f2a1ddc7c68f99072a14dc21e8ae915d62bcc1b2842d1fb52ba617480d5128232aa4c4c13f1e791e569978de10fee187c3568ebb0b3a024c35586a7131241d40ee86910fda4a8c94c8f9903ce101c09d872d1c3e0314332895d12a6257c4248897124a22f490d943915d62bcc177820109ca103478483ab0f2a4c2c5748f8b157a4d7e0c693b683cf079c7c4532fa52a0772985c72d02760dc410087fb08121fac3f38111282e211442488b912ba10343a683d507ce1bec3e48f8aa5470df495153078dee0d72972c23d00cd4b8603490aaa54708ec95144e58fd61fb427287130df14b2630f8ec2a55308ec954815128e60d7491e9288a5670c6ca2f52a984760df4147487190e20bca951c2f906ad383e65582e915e528163f387ed072e383a4c4c98905d2281450385d6a5334cbc970523d843e10a437b85d6a1430e0c91e823b214126c61c783fb082926be4d789b10bad498e29f8cdea1130be41ac4f2386fe475a0eec6a303ba31ba752c03d010d383e386876e8ea71cbc09f87eb0fda23fc44c87529b670be48eb41dda3da07723cbc4b91975079e39588fb26f5077635180930d5618ec35686911e4632548a0835f03ce0e1c3cb853503ba2bdc6638cd5192e36a626080d5128107761738aef15e607745734797992a314c5288c4303ba36ca0f3d141224e3c8c64a86790fa602246d486791e46079c3cb8af7198e07fc06a90888f2f36a417387970636094470741e798a60fec1f783f906f6079c63a47d38c3e3a923a9c51b0c82134c17786f88e9f1d4c3e9874e9313262c4c485d6a4b31a8c92bc6a701261a22791cf23170d19e633c8cdea4ab507ca2240938d46024a911c0bb2401487e0c781cea3ff0f6c3ba86ff0f4947b63f38f40a35310b409f9306928304fc4a0496f92de069a6bbc42d2009229e6ad84b91aed216e453885aa34f0f941b88958928310b43978940a34309941288e1aa32b03d48585125a06e111c807511f8a5e32aa786c27104b2098c786511da8862cd2712c2a11c4941ce2cf903092871fc437f8942835702ec1f4811103552cd68398b34890f15cc243510380b2020a6d1c3971b4516362c691c48c9b01d432650d7871e247a862d31f0e99426e39692ca8f530e748a041ab8ce615e40d5896f0f513f7626084c719693f1e17a90ba9f5f05441ae4f9387f248327b1c39108353d5655a82d9252a2dd27a0c39121e13cae94a8f239f8e) (q (ReplayFast.packedGroup 6 0x509aa3ac04128cd51c601f87a8a8df182c2529472a8d313fc75654678bde0342a32c5110f51518e415893d0b5d465e1b28c5ca08341049d0802322b2465a62dc61f08aa405a5b6cb6d18da0d8c62d41e182220782a2fcc4718aa0d946214c7d98fa31b41b28c5aa8af311c5b2837118a9514e28f810ca8a3305465751a1a32e4e82786c10522b137fe78691a11bfd208e4118222a89f2db463e837118d951361b783691919512619c928506610d1e19c8347066d51162ef85e3206950e62858ecea86f3f5c27f8fcea83f37ec72584ff1c85504636f8706a80f3d2476984ff1ea1500638c863ca7c7180c2f3863aa7bb1c7c3889172a7ab38d47fa844d1fdd3ffe37b8ffea7a3178c11453cf966a02c23cbd0750f2e331a94cd29916fd30de61b84c5097e309a61bcc2d097230da9e0c219045a00b26d2d2991b4a2e2242dc13d10b54ed67e684471f914ece6928d1d18362e9c6918ce50fee2d8608881f906d63e2a52aca5516c14e761ec83e3193d4dee1ee8d04a4bf04142784c15a4be30041eb8c1494ab0dc452a4a2f936628ba990c22f0d11293e1b28371171d26ce4d98371149d4c7e0378160a5c7179c344528581fe04d2937c7190edd497e1f183d91941496676786f8a4030df449593d09a330df44958151042242249e74c418ac213da606c775030625be4b787a696c330341b18b60945f28bc4e54c1798820f6c1f38c16988331041ec8d18a3db134489251bf957e2c8289fc5890f8d25a689f928512d2120c80c51b78b3e1b4a717ce9b01c638ba868c577236d415e03a84cb0c3e2c26395813d20ad2afe55f8ac107c22c2284dc58f0f95418e2c391c4a0a701d42cf8dfc9b2715e42b785751b252afe1ed83e7157d412e81290438b3e40ca800c7eb0fce38962c78e249a8304f46a04fff821613d27fec5850f8d3fa609491609f8b1cbc216813f27b9263e17a898f079d3eb639683651c21114e0298452960f00f40414aa7960e2a9c1b8836b15f92c1e58f8ab706c62c1a7cdc59123f53d560f485aa9e570f9c7084b55802e009406442f985f21be252acb5906ca2d524d9ca4f06ca26ca517ca5506c628ba793c5ed0d09238638882f90661040e08188e09e071fec2064ed58ff21032767c1010269389639087ca9c231fe47f44b97972e0d945d7443188624b8a707c7f91e4d33fe395872d19fd37860a692969a5f17a44234c758c1610f25f0c6ff20652f262f3884689d71fac3f685d30df213ac0164ba38cb211aa5afc61f205d2cce04e809b03e9113e0bd841a816702cc22786a3016247b44724b1b80be1102574ce251c21262605381f4889f1a8c058844f05be0b745a687ed01663e3458283650d5a2ccc35583950a6e2d0c21e842d1f91113e3f380b323c202c45748f0f0fda3e341708afd0e5a1ab458a8537097e187c58c842d13122404466844e95d302cc05886a30fce47843f68f8d1f5a2c743568d2f01aa1a4429b84c1128234fa528d07f24be00b2444c72b111128660bb81f4938f0814094839522de074403f807d0312062c0168219043e0cba4c7c1ef06b125d602180cf12e3008c09a47919a5212e468e470f86d6387a323c38f0c7917c61b88fc48b171fac3f684ed24dd12ee1b88fe686bb4344420430187f6449a0ecc38f082906ae76782a71da902ce05880930d4625c405983011392271c5ef8baf228a0b5c5ba835d0f2a2ef43878bd103562e5c1b284bb03b22d7a25dc7f907c607f42ba80bb081a22ec42a81a9240205fc8318ba286bb1a8c4e389c9228a1ab45e486ab0fd628545f0835d0a5e2ef47ff843d0ce612e4821859f209615e42b68b5f0b162f6a1aec6a30d5a2f245e8864717790c0605989710d461a9c35680b101260b7c5d88ba9108e187c25f87951bc22e9a0ecc59303b106ae35188470d4e1aac35687ed15d102ce35181ab0d5a02c44b88f9b097602cc16e8b3301261e5459484d10972471c81180cd05763aaa059c6a301621fb46378093131e31d48a285f112ea1aac35686911a5e2c7478180750c9a02cc69f823b02a2383c1ae844106021d4e00d80db23d1191e33985730972286225dc0930d4606ac4b886ad01621fb47cd8c6f18ea263c8a285f109760b741008b33169e469c45c88ff12ae3e245a1852f1676077439692a31f5917c6951937a89771ab435181ab12e234bc58e8d47012602c450a8d23097a19cc2f841d98e2250220d5c1ab016225c4351809318ea263c0ec87950e1d07664b880b105be0b8478786a30126263c63a91450d5a2c540d586a7162e0764560859324b25024375907d16362c4c233866f0ace12ea273c6a30f29076605882df05c22c5c04986a3131e31d48a287f70d5a2c5463786a70fd61f9c3f681f9022249640ec87c9281216143c98b131636119c32341d983b21bec3768f8b26422bf458c823b1f5d139698f875083b30dac9518afc8357024c3518a1501620b8416f89710d561ab47878b15164219b40d5852f108e2c6421e81d883571fac058897105be0b840d58b2101261a8c4c78c75228a139c2728b1289cf0f7c9b78b0889cb02c416f82e1162e2c8433686ad162a167404986a3131e31d48a28f0f0fee31bc3f586910fda250c4b292a326de2bf484d8b088357024c3518a1501620b8416f89710d5a1fac34887ed1e1e31bc63a898f162a2c8456087f7228a) (ReplayFast.packedGroup 6 0x224041824f005e00fc0208db71b7613fc26c9303121d02fe2f38dd5017e120423e84731b5a37442ec8dcaa17f071c0e58db7217e37122ecc0a10b7a4be46e791af11ea21b42f38dd50bd636ec2ec82b5123a36dc8708da7006a08aa8d7c6df0b32166c27080f51b6e437602192fc817f179c6ea85eb1b7602fc6e484491b4e46bc431886b10ce2304474893908b2372c97f8dad056a505426585af0f361e646e290dd1ba150562ce9504a5ff16740739504a35f179c6ea85eb1b7646bc8678daca35f179c6ea85eb1b76170c2e085bf0bb200f415a891d1b6e05c48708dd10552373c28581011d9e45640dd81af0a462ccc91642a98b32166c36f84fb0552505426c50e182e200f428881c7026a51fc1278224855316643cc84fb0af502fe2f38dd50bd636ec2ec95091b9e02fc6db84ff01ea136c01d88f511de20fc43688d5216e04649d8822908b206746d680791b9603968d78da6817f54246e785e71baa17ac6dd85d92a16369c01a80bf1b5a0aa40328dbd04a6438402186df0b32166c46088eb08b213646e584fb25fe374205fc0350dbe16642cd80e50582433c431886b11d620a4270800b017d0aa601a86df0b8617042ec80432a1e218ca86802d013e36fc154822aaa1b1b7c2cc859b01de03fc2708dc111ea23bc44a88d504560bcc22c82a9074a372c8a58dbeaa171b7c2f38dd50bd636ec2e185c10b32166c79d805b007e42f46d6950d005a03bc07e84e111de235422c8dcb094e542aa86c05b1e760364a86550f8b8617042cc859b118223ac22c84e11b9603bc050802ca17b00fc36f85990b360b0401c90cf10c621ac475882909b2138427c800b01de030c0b890bcaa13179c6ea85eb2a1236eaa86c09d2a17058c58355098b7e17642dd859925aa147c6db92f50886470401d8da7003a36f48ac825309f2141c1148dd110d61e6448c857aaa0f1e642bd55058d72133222cc59d0b32192422c426984d250f222dc09108b515f60d0857c89b716642cd80f509b5540e4608912aa03040401654ff86e24312178c6e505e153f64018414a9f71e6c2f08676a75f010402c93aea9f31cdc3f753d983fe01cc9ec54f78d46208a9cfc0ab273d41e635186d70daa181ca1491672122195c055846d0d4641e48b886f1299e1bcc39c87830df153a603294e8a9eb0ffc3e754f38c5e18a42eb54f18e6a1dbaa77cd5909962c8a748c80b0d4216ac0f684b298d731ac15982a11d2153b600b8025019553ae7ce8fa708963882743ce091d0e3d32a74c6130881539e29b87428c8f20343518647233a449c8a0837b071e0fec1f7931729be4fa4a7254d58d46427ca6a82cea47317142de863ca3a715248e9871ca3fb060c8fe92390e39191e32385bb0b7a18c489391410d460dec1f794df053e539616794e385a2538606d824ca9bf006c06b824d213d535e33d94d708d51bce37986ef0fdd534639c87ef0de614b2323d1410eda2034a68943b0c8d534689386a3228253443b694cb213e537606b94db877e499aa6cd3a10cf6535e06b82d0a9ab035c14f5429a2aa181c58d8065213d3dce0bd942885d73dcc1754fd9901a3f62a69c6090499534616782d100ba09ec30494cb070e0932a64c665299144e63b69138a99f1ba437387eea99b05ec13c8088a99709ec8ba54c98b3e438aa63c123025e463aa62c80521c52c365a383db1619530e2f38636a9831ccc39885d696172c2c16e8c9ea97f20241c99116a97b20148cc87310e161dba9cdc399072a18fa1c6c38d239923469cd88d108b952ee26786a12973202c36b526b83fe49aaa5bc7fd0f8d000e2d79213000552d6012846ca9670fcc6c34c75887a31d4a58c60f0fdd52bea1d8636a95b528431f4127a3820b4c3568c74823f049c08f918f03ea062c8f954aba58e00b48c7805905a53dbe81b91811de5094612882611edd4b9603e92e4a0bb15a426a905c8f471d2c7c387a2a95305140be54a7a15e044aa52c5d30baa0bfc01654a38dd613baa50c2870c1218da78cc5c70c6d34de78c8d3705d20b746674f199e322c5aa4fc7fb0ff22d365a682dd19bd3c6659d82df15e134de6548f191a6d35166588f0f1a8946ce10180ed23661032a4ec5c716354cae2dd932aa93715a45f0549980b60212a4bc6530d0d50161fc8391280952563f587e30da1524e3f587e3291a1b42a48c7eb0fc61b52a47c62f0c5208c2a46c62b0c6208c2411c635023b201436b411781ea4b5a03dc0e30566208c03d4005823a001408b548b84f63cfa9a3c263268d522607a80f31f75341e3019336983b307468383e11a614ed69da8fd2a17f178485f538d806e4e327acc77f1eb12f263608bc89e131e1478449b1900626c2844c73b21114a8e39d92a2a10b0dac8424e818f163a029a3c5e3268d36ce39d8db2a6df1e149b7458d8efe1632108c7410421126e32c849aa5b3177496c536b842e4daaa00c7eb0fce180c9f194010f9131f663e948b29123492a45c36106de33d2a44c36919c9500638f9400a90f0cbc3e08334a7c71b049f154818f8a1efc19c50f7a1ee51eea3d848108e63aa2a27d44f290e5204692548786de0dcc5d354859faa3f342408e96a8f31ab421394791745520e2398fcaa9030db45df547f802a0074043547d951a2a5426a8a82a73b32949ce8bf6a8f73acc23a9018a8f300948a2547780b6))))) (q (q (q (ReplayFast.packedGroup 6 0x167469f8d51165612dc2658d6d1d22202c83c4d3f884e16742cc84e506d60dc4a278d1b1a4233942318d7c944f12dc92180871ab62edc68e8371144e01d45914b438bca13ec3ce9410933b12dc04391af04ba490c96c8b25084e02fc6eb87df0b32077c2cd84c5098e34fc2d581e9041a082485e8b431682267458c8ab121e62b1c29d8e9108c6175c5a2860706e2377427281a31c2134fe3ef859903be166c403880b1002366c6ca8d3f1b1e3674231853d0d0a2f641b88e110f36377a592c59b1a3e355429d853d1ac62ee41b88a2700ea2c9296cd1af04ba109c0438dd70b32166c6e992d9267629846af8d6308c6201c3ac8b250996358435094f30f061fba99dc4f90b3612dc97b8541100e16ac10493038b36131c56385751ba14bde25b820d0a7e16ac40584c51b354b6627c84b70e8a1bfc2a0820d0b56202c4008d65098a36726efc79d1bbd46be2ce859b166335342cd859d098e2cc28abc37109c923a6213855309da23a2870c5011ba142a631f863d0c0e3a426bec7411a3113963ef81df03ca1f5c2724d0f8a6e14bc2cc8d91179e34d41b88a2700ea2ce2254c07906e6289a12ec25d0b32166c25486fd8dfa357a254c54f0a9a152c854825d0aca02fc6eb859d0b36160c2d185a10b0a161c68780e5095235cc6c084c50dfe35f46e48dcf1afe112427f86351b4e36dc8889156895309742a58583017e03946eb85650a9a16842c285871a1e168c2cd846321c21a8425488470d0a14fc8d784c51b1d46be6ea84811b9e36b427f8db700865192870c59b0fde1d6485e90bf898e2d1c37f8b44a17b131c59b4d0f884e16742cd8d4d14c235546b28c2b08c61bfc6b194c10a7e2ee40888d0f046a1fba687c1df0b361be417782fd0766343a854c25d0b32166c85490bd1abd42a685490bd8a9e153412e85a30b4231d425384a529623af40fa50a984ba35d62cc859b0dfb131c5a0425d810e02fc25b825d0dfa35d4233846d014a374c85484b30b4625c2854c7e70fd61a8429a94ae9aeb1bf412e8a85815211b2513c7df03be07943eb90a8937f1fb4252852c92e3149c25381f4926716742cc852f1ae923a6a1d85d68dfb15342a5825d084e021c05f8dd70dfa13e46e98dcf09fe36dc2d085370a6a161ca5788e708d61a843f78817002e00a409a48e7802625c2410c4491b91205e30287390bad1bf62a6854b04ba109c04380bf1bae14bc2d085370a6a374c6e794af2876136431e88f5049e208440b86fd0cea297435092110bad205e6e984270fae42e439c87410a4a175c5138dc9150a26fc82689788dfb12dc6ea84811b5a428c87f46758b3a14bc2c285351a9613366a986ff1aa10aa66c186ff1b09097607286590caa171405f84b70b4214d499d40e59ba6021e6eb825d129e0aa404384730902372c6d680a104aa03946e742558a3e141c2a5943f0b9a13ba072c0e5038e42fc6db894709fe46ba072c44d01c9021e154894f1bae09740438dad04aa372c050859d096e11346d3805b007a2c1c064817702ce471c0e581b703ea3714253879b1aa5095635985dd0cea11343cd8da71b8a016c01e81cb0106031c0bb81671665021e12e86b30b3a021c6e5845911a6239c26640878552253c6eb825d0d6617742ce844d1b4e016c12a8dbb0dfa021c6e1874904de189c474893284ab11346d388171b6e144485e82551b9d205e2268da721c20b0402d84250d6617749d8886710ca24e440b935d1b7e020ca4c821d01560554127802d25b203bc96b50e18d66167401f8db7276221ac474c8e9099b039c26642a9929e375c12e86b30cca177430b859b096e374423e82a90f32373c33a851f1b9611346d3946f1aca358440086ce929f111c6e44935808a031a498d3ed1b7524b611a84ad0966028406e802c921f194c32a855a8e0b19542eb464f8b3a166404c864f068515ee344868d0d421ffc3bf87ef0e724e8a12ecdd7088e11346ea8dc91b4e016c12e857b1b7609546e7870509fe4c446db425580b64bdc28f85c70c2613cc8af91591b7a37046db801501de095401d9379067a4d246e1457b80b6177425b86bd0dfa370c3a4826f0af6021c313892d111623ac4878dcf25ee147c2e3861309e645646de8dc101de4382487c5990b361b7c27f84e11b6e03e418a8dc0810f010402d85f50bf6110c6de82750a6e021a2bdc05b0dfa370c30b857b1b9e1b7c26c88eb128e4d3237ec17b261d15ee2cd92f70a3e182ca5c8d8e84bb111c2268dc91b4e016c6eb85dd09f24c0c6e785070a164bdc6e88db70bea184c3058dbd0af6370c3a4825d0d7a189c498893f0e121e3c98b457b817e375c2cc84b702f64c3c6dd803b04aa243c436891b126a253c9fc86fd0af615fc23f819d24fe36b237ec5f50b8a17743c786fd0d0a1abc31353f98b8a177430b87070f1e52e4342530f80824ffa981c4f900b61b7c26c88eb128e4c0c3828dbb269a370c13f93f88e0b4c0c26c88eb128e23d443686df00b61774382930f1b6d4c0e26c88eb128e23d443686df0bba00fc0208db70e0a36ea33ac64908b2423433a52ff88b2540c2ec470580761c1297ec01d026902fe05f8dd6a5f30afc6e251af91d6136222dc59d0b32116a870c33d280517662cc950689b316642cd86df09b102fe05f85bb0b32166c6e98447089a37246d3805b25ea147c6e786df0a6e) (ReplayFast.packedGroup 6 0x43141af837106d631cc67b8d27169242ea639cc3f07aa0f848948d04987f15dc91990d0981b1a9429a84b70b0a30342664b47822253fa3c3c6a50a6a12dc93c8787168e1614606c5ab03d2425c28f8c0c968f1a9425b92790f0e021c27c8535168e2c9ca6787230bda17a43678c291ada132c5954c2988fa3752606cb270965129629284a521d12d1e35284b724f21e1c29a8b27096614944284a938bda268ea67872290a31fbc2a68dd08f0f021c27c85350a6e12dc25884af099a1a8428f932904ba03942b289a300df2efc6178d7100de3442352c4b7168e16643c38851096212bc35286a1084a14d456480870a6a34bc2cc8c0d158e131454985d6981b16646e9861f1acd302e30f8dc690a3109c3c384b709f2021c42884f50a3e00a425982350bd2253a5ddc5e90e452d261078313082d2d1e35484350965214629a84b7164e12cc21a8850964f021c35084a5137f34bc4a7c94f1ba5214629a8427010e12dc25985250a4e21443f7865d137e374c2f492010c7926fe25b84b30a4a1fbc32e84370a6e11346e78da7164e2a144b84851896e12cc21b85370a6a21442268dcf1b4e26fc593c5a31ba2020c27e803f1b6d26fe25b84b30a4a1fbc32e86170a4e14dc3c384f9010e16642d5897126321eb43678dd50f1a1acc93d83c717b6367c61f8d011b4226fc70f4851896e12cc2928787010e374c42887ee960706cc09a48518cba109c2f488508f0f021c593870d010e1e1ca6785990d422b266cf84c51ad11e1e3eb81e503be16643ef80870dd61bb437d87870a6e533c35084a5251226fc8628b46937f2d241b58d0109962c0a3c3c0870dd61e1c0a389bf299d1e1e2cc80870dda1734564878696930d7c85d8b9506ca2eb448f8b479566132c5ed4ac9821e16640888ac906be0dc41b590bb19d2445c6054ac9810e1bec3ef859903ca1f5c3a6895d109249ac564820921ea41ac6e1831f03992c9e25b84b10a6a02ca382c4270bda1c12563c0870bda268e6ea899d88e6372a0c9c193005926660f884a70ac525be1b58f20925b48942064851a96a175a3c3cbbb098e2aca37ecd69098e2d2a33ac675169213145934675898e132c6b344e589ca166426284cb164d13962cc8d67098e2d22154c4ad095e1fb40f9852c84bb156c2ae87eb247d01be088806e81cb06648f1406f83c6077c0f287d707c2303403781a6817f31cc84c9084810f09742cd80bf01ca14ec15484e5010e13b685e8d5489cb12dc266859b1aca131c5a3408781ca201c25b82a924f214fc29d80bf04ba021c2ce859b09ca07a40f581ed0b46083c2b0855d1ba61fa43f584f30eda12c41ac8bc5186634ac67c83631fcd1396072853f017e166c2728bb9098e2ac2272c25d017e039440384b7055249e42d5858b0aca13b4272839307aa105a2c5c59b1856131c56344ed8aca02fc12e859b09ca0f9c68f84c71631139608887db03c6077c0f287d721a225bc037c851108a057403780791b9636dc6e2847308b20c9c46c8dbb10da4f42154c0bf0551133640084ec876711c46e840e5817e375c2cd80e5055216142c183b3217a375c2cd90be8767358c6b286ff1aa90aa62cc859b1aea357a072c0bf0b32166c37e825d096e0394920940e81cb46bc05fc53504ba02fc6eb84b70552471c40083b301ca133427284ed8b0a3d547ac44e58b3a16645338d4f14ca12b4292843504621fba266c59d0b32211c5e486a1281219d46a743b384ba021c6e98dcb07662f242398dd48767097404380bf1ba6372c239847508e237546d68dd10f6250ec3f794af16aa35dc39c9198855302fc496853504ba021c6eb859d096e0aa43f385a11016374c31b8607095a13342628d890ae63742154c92d0a6a14dc12e8087017e375c2ce859903be12dc154899924f213946a88bbf14da29bc6178d71022215dc3c387ed0fd608d42c584ed0df2344417783b28f0f12b4258851f086a07c43c1856289cb167437f8a711782354c61884a9022231fc272836b19ee05443a092010f0e1a943f749999ad21bfc6b542a9817e14bc496853504ba021c6eb859d0b3212dc6e98dcb08e611d42388dd51b5a37445e489990b2e071c6db84ff1b9e147c25682a8933314bc29b92790d1a25d43c38db70fde13fc2908dce925b30a449685a30a6a14dc2978087133a26645db84a918f20e3ca0c94ee933314bc49685a104ba14d469f80bf096e131c4d1852f0b3212b42128525086a2ce44cc87ef0f071e0c3c385d69a7f16746a584c7165d30a649685350a6e14bc0438d0f0b0a161c4ce8d3f144f1f7c0ef8bb71a3a35745138c289a7f14bc29a892d010e343c4ce85870b0a14dc3ef81df098e2c5c5578b3f158a289e1b88f2a9347021c05f87eb0d4252bc6e9499d9ab6131c59e492d8a5e14dc29a825d144e167425b84c5098e2cbc4d185ab03da2cec2bdc6a10961097604380bf096e09744ce852f248614dc29a80e50af624b4687859d096e13142638b2f11d3109c8548463134616ac0f48999167623a431590fb0abd268e4058b3a925b375c12e80bf133a14bc87085370a6a15ec25b8427098a131c6e88db709f611f423f8dcf1baa36b428f81010caa4c0402190ff09da3a444d1892c8af702fc6eb8a2721c234fc213859d0b322eec5da8bbf1372118c37f8bc110021dfc2bd87c69a7f12dc9218087017e)) (q (ReplayFast.packedGroup 6 0x16842d484b72482119412e87230bd2063c4b8894e84bb1c8c2f4859b1ac635846aa825d0f0e063c83d931522b24d640e7425d8b3635942bb861f1bb9057603784ed04ba203c376852f0a7a0572376c06f101e2004405825d06be13b43a284c5010e166439185ed0bd2168425288510a6e23dc47490bb1f8e3ffc1898d210b320dc44cc8bdd17b60f6c60546bd810e1bec3ef87d70e99097603785990b36202c12e86bd00de200440584ed0e8a131404386ed0a5e1c8a376c0870df61f7c2cc81df03ca1f5c2f484a70a6e01a419f8bda8d7b01bc40084ed0e8a1314043852f0e4617b42f486b90d7a378a276c06f100e16644058ac8898b01bc2cc84ed100e202c56480870df601bc37684ed100e200440788210a6e1664262835f217623a6474837106ca2e52474cbad06d633a2262c06f1002201c04386fb0dda13b440788210a5e23dc40585c70b7e18dc29b85a10b3223a46a184c51a4123a63758599158636844748bdc95871f7c3eb86fb0e9a257c45e81df1daa0f54375859912b20f941ed89991e122ffa4ccc5991742345c474c61f22ae376c27e8ddc90431f943ef859903be1f5c2cd8d991a7a365c410937f0b36166469e835f02ba0d948eb8cfc904316642cd83d507ce0f6c61e90651a29162e3d291f71da913b603784b70fc61f9c04386eb0b1613b4958907b11d216fc3f287df03be201c4058801101e4b9c25288210a6e26646188c2d16b6304460d8c2f0c3e0dc41ed8e109333171c2df8637010e208437685d30b9a266485d8d1906be2b0c5858d5b177e3f9c6924b0b810e1bec3ef81df0fae1d344af88bd16162ef45d393bb1e052c2e04386fb0fbe077c0f287d7067e01a42534ac3978235c42548c7e9333021c37d81df0fae4ecc4cc8d5d178235c467b811106e23e2a4ccc0870df61f6c0f181df0fae0f9c4cc8ac31ab630fc5df4ac38fbe2674513499999e233d425d8b8e90431f7c2cd8d551aca358c6158d1f104226746d98cf291d31c4c043458b895a266425844ed8b4201ba1d9d2bf007603cc899406f810e0ecc287859b00de13b447484cb098e14d404383b30a1e01bc2cc84b71aae162c6ac48e98766021c287806f0b3223a459c48f78b3214d46c88537179e021c37d87df03be07943eb8d3511ee343a474c06f11d22c8a254c6250951289e5db80870df61f7c0ef81e50fae347451388f786e2113419f48e9810e0ecc2c2853500de12dc26288e909ca2cea474c4c50d422cea1d9c06f010e1bec3ef859903be07943eb84b70b56490c10688f70a5e14d45618b39155e2cf458b837116460cfc25283b3098a01a42f684a711d2372a561c4b70b5623dc29a852f041a490c0378ab1810e1bec3ef81df03ca1f5c2638bb71a3a356c03a8ab091ef12dc2d5820d248601bc04386fb0fbe16640ef81e50fae166c47b8b411a7a2f5c6c6853b00ea2ac46cb48f7896e16ac10681e9248601bc04386fb0fbe077c0f287d70b3623dc2638d551a3e2ee403a853b1ac62ac61b8833e91ef12dc92180870df61f7c0ef81e50fae166c59b8b19156214ec2848b45212e4ac41b88b0d18f105762cc859b1a7a0dc45eb406f82ba12dc037874509f223dc4dfc5ab041a150247bc8f700de021c2cc859b096e16143df8d5f214613146ca48f7810e13e40ae874511ee1c8c37386e90d5a1fba4cec36512b123e60888c3f218a0f541af912891ef01bc428c0870bd216ec25392f5129d208668f8d6509762ee23c3c59b1855141637486eb20f51396a6784e50e45140e0cc878b079d057603784f9010e166c25b850302ba14142a08d6325ee13146cd858b8d4243aca6785e90b0a1c8a282c06f010e166c25b853f0ec62ee426290eb17b10576037808709f212dc93c81550a821d8c4a784a725ea1aa42c584b7010e1d5c37e90e90ec6129c03492790df6077c0f2811102ba210c47b87870aca14123c3c1e503be021c3b184a700d204440ae8843109e166c25b92432606347c5858d650aee461237ec77f0fdd1a961f38c3e8ceb181c97a450380de16642cd8d970b3201bc2cd84b7010e1d8c875825d9b2a13146af406f8b3201bc12e85350df913962f685e90d9d097633a84b704ba07b42d585650a6e1d1406e81f3010e1bec3ef87d709ca185c3a5895d11f220842f486fb0a06369c26980830a5a0aa400b87e90dce1cf438290a3295d139625b806f21d6139233ac25d03da12dc2d5874500de13e4043859909561494a6787ef26321eb439185e90d9e19d2253c6a51ba501be12e81ed09f2021c37d87df0fb6078c0ef81e50fae12dc3c394cf24f214dc29a85ab0b0a159498c87230bd21b3c25384ad158e14948748ac300dd129e253894e8f0f097404384ab0f0e1d8c4a7478784ba12ac04386a1137d1a962268da6894b30a46e8425d8d4a13e404384b70a6a303412e84a5164e12cc2928a9318522142252c4b70962267456386a1142a375212ec087181a1e1c29b86a5096e49e437d87df0fb6078c0ef81e50fae129425884af0d42147c12e80e50aca2b0e5cf8b49185a132c5614b9f97822e7c5ad8bbd07c2187c89d8f870e95129629a8c0d0f0e1a9429b84b724f22c9c2598525094a31cc6808bc116b615dc4284d01810e1bec3ef87db03c6077c0f287d7169230c46088c1b06e20f6c63cc33f089a383a639d2430a9a1fba5a4c6fb0222) (q (ReplayFast.packedGroup 6 0x343c68b8d1b8cae3f1c14f4d17a8e653349254d15840a487a688d1c124964f0a687c01329310d3e0448c6f069e492c83b837f22810d3e02d844129d2509c2e28d05059e035c6378391069e4ad2682d24b284e0b4a2a9c7ef0aa633e2680c7bb0f621fba67ec5ed187d33e637984f499e7183c3a092f499e31a244b44ce98f664c5a227c80f089d326e1ed92c099034c5c2204c178c1e1cd497a425184a23d5c60b4c798d4251da613c6510ca61fba605cc27083119e63518c0a827304e433c4c738fca106a61fd1450bae195c1684c3d963e2b8c16b8af88be71c6c2f94c35a4962e8c61a4c37a9b610443f7442f8e5e04f421791d8986b19ec1674663814602943314c33a88a3d3c2ed8f4c8e2b1c2c38a85d6985f07b41684c2da86649ca5a6cd45169a3c3c64d4297a49619ea003c2a70c9650740038296810f20140434c2b85a6427c614c0931429309e0f682d2983b50cc0654c1784a23c1c12d8f30981b1b4c059868d18171ffc36b4bdf989232941718aec84a309941284bab95aa0d945684b25964a2eaa5eec7e50fda1b5a5edc3a726e60a625ecd3e901460b4a5ebc13d085e4ada5e8c08300820a225e7c65728152f360a28e3097972f2c567807915492f2e03b807516c92f1e3a08fae910f152c7ff487d841652a2176c87d110e0bb25e2c17709852f0e5df8fb482eb07d41ac81750111153632e854d08d92efe24c94e8977b171c2df86369773120c7de84810b3e3ee25dbc49908812ed611d82d2871b1cdc1c64bb183060f840d441ad8ae206b2061c091034a11e40614ba98b9a13d2227c20b089d2e862e385bf0c792e7e1f781d8956f2adc5c482e105ba2f7c3238bb0972b1bc41824b918b3e073a5adc5bf0d092d262f68688968f17bc1484b4187720c1259dc5e527592ce68a0944b08312cde13e8bc905a52cc62188bde965f00fca804b2783de0f3a592c64717a22abc94a82e716dd2c364068414892b1e1424a4b0ba65618e2564c0a313112906a1b8ee09377290c520802c937326ec4dc802c958f24cc40a4ac388fe11f475942f181f20bc2558c5df0449289e32a846c942f12fc34b8940941318b431985d69333388c0fa49719a4a33941b58ba68f4b1e9494c4959843a2cd4504494f8ba2170c34249338b9e170434249098b8a16f431b48fd90161a8c3f748f98e6e0d6247bc2f706a923a63f583ce914f48740e64851a2e61b42410c4cf23f5205687b859f12d11f7e40a82388fb700dc0cf80c28faf323c652836519791e962048da48f231d8c8d8467d8c9619f23c3c04722191bf610a808f10211bb6364868a8d7b027ca2146a58bca4fdca0845a981ea13fc2c5c6df09bd160e70682968a8f3f841134505901a1b42254c0df29d112960c782090b0e07421aec56912e507962b5854683c7242447e41df86ba057a0cbc6ab0fdd021e8b986d680df12dc2cd87d703ca077c0f185990b3a1f6c3ef80870df601bc0cb8d7b126614dc29a8bc71b06129461a8a1706be0dc4696924311f244a43e18d84894b16740cb806f0b32166c6bd85351b0614dc5e384a91902129469684ed87f2129e1c79128894b166c2cc806f0b3a065c6bd8535096e471c6c28d830a6e2f1c0ef83710d7a257c45e91a719890e86303843c832f065c29784ec832f065c253806f010e12dc1d08209238e49e40c785050fc6158439185bd21fe48a419581ce8743065c25384b7248601bc04386fb0fbe16740ef81e50fae0e84400877f099a16ac21381e9041a157c37585830b1612942f687c120824e8432a8521004a02842eb87a50dfa371434f8c370aea36e40cf8dae8b17239c19593a10f99160e6138bb51a96346c5a38d508743065c25384b7248601bc04386fb0fb616740f181df0fae13b429b83a1094a16a21d0c5ed26521c8c40586e90dd60e82276c06f235d129e037859d0b3614d4598419780de021c0cb85350ec6253c9e184a6832f021c2c1859d00de161c2c285a1032e309c3c387230166533a0cbc5830b0e16143768537010e16743ef806f032e13b4a06858b17862f345e58ba912b226741af90bb1721162e04385850b061f5c0f281df03c616743ed87df0df601bc2c386ed0a6e065c27687230aca20843528791114e0f9c1b8858a8d4b1a9461f83d51d023072410cd791b162d1c69847a580de16745588b2e832f1bb429b80870fae07940ef81e30b3a1f6c3ef86fb00de1e943c387230b9a065a3d2cbb51a96354c47c8d50832f1a3406681968ddb021c2cd87d703be078c2ce87db00de168c2d08c331a9a15043c387230dda3d8c69544ed80de021c37d87db0b3a078c0ef87d70b0613b43c3c0870bda16f40378ac721fe065a376cd811ae61bec2bb86a507ce2f1429f8d7f1b66162c1b28cf88b53309c276cd1b1aa62ed43528d4a898b161484b4197898a37520c9c197032513162408dac88cb1f043464463862e0f3a12ec7830e0a15820aed23b0f4901be0ae806f010e12dc40588010b4249042318f27094a01bc407880b100e166c12e84f90a5e2c946b1861f1ac109760ae806f096e168492084650b52203c400880b100e13143f180870df61f6c0f181df0fae1c8c2f4825d0a6e13b44a7851f25621e1c51386ed1ade348c61684bb17791e1e6b88bbf1a4a356c60b8c3f185d1bb630f8dd289db021c03787e3098a0574403880b1002) (ReplayFast.packedGroup 6 0x359e2978d7d1af636043f984f90852359c4e589eb134e04c40ff85450a291fce3f987f1153515166b08545084a109c6c581f11b221a4425a8a79137a265c53a8a7b0c3e01d48558d9586e2031a6c8cd610ee6284c4da85450df6363c6c493df1b22187c4d24d919aae031c1748a789b1f355c53d482d905a03b26c4c0210032020ca1885d30b82173c2e484270e5627044cf8a8d1ab636226c5c209004e006406581ce9adb0fcc9244a138806031a4dac59b0b322a2a3b9c7710eea1dcc6b68a13136a268454a8a97145a361630f896e8a8b008400c8083286210942148d851ab610b46c58d8d1b1e01d44d28545134d363e2128429139627242a2c61f16be15148234d8d884a10a472885451c9d362e4d08a95138a415c54b4d5b8ba617042e785c908522704547899f151a2a2c03a861f1ab62d7a6c2c5d30b82173c2e484271b0a10b44e08a8f133e2a346c4c0750c3e39526c2c425084e400a6c0c425084e273c6c08983132e35842c8852f134226546c2899e9b03273c2e9802b0042170401385cf0b92006421284271b0226ac4de852f1ac216444e089c51372361621684550ada40f26c0c9cf09f2008400c80831b0235a44f08d6100ea296c53b856d1c89360621280751b02360e2168e3c9b0314bc21389e51ac216445458a6308aa15b47294d7d9af6008400c8425084e10a44e68a9f13da358409885911532145437d852f152235f454e89cf14fa26a40418a71085a01d46bfc4551c9935f639587f70c3e1d2c4ae89031f12355c53e4d7b833a35ec6bc8a70958f109c5634d7b9af614bc0158021004e006453789b914c617c406349b5884e10a44da4d7b833a35e62e085cf084e1a346bacd77102935ce2128429144a4a2453a49f5884a10a44fa4a498e5a29224c8c42508521cac39689909adf1e043e54d6d8eea1dcc51d4d6b81aa294a6b4ca730b2227826b3ca870b2227aa696c02b0042009c00c89b890ff07f40c281a685e71cdc1ab4095874e0bcc43f913680a3025402844e18b3616642704375880e100c1ba4c7385d2031a5d8c80908292ce64ff842d13f12c9e17a835706aa1fa45934a578d2e294e6ab8a5a94971fa43e44a4994624a245484a07884a109c6a849cf884a109c35084cf0959053e2c288da818f053c5038647018e4a844f4929505ce273a523c3f907224522522c34d0499290e103929a9467082c1c2814518e60d624dac9c501ca26d2503ca07029d287e9448a22940f067406380270032191c06485c10b9e109c3448a07102a282a503c42705c2205453540c7901e191c0638c451305031e89380c707f626a2063c02700320674063898b224e17042e7878f0d0e0fbc407820f004e173c59c829f231a2cd24fac98d2512267a4edc1e9082d26de1fd94fc87fb081c1fe915a9323275c94489e4921b1fdc31093d891b7109c21493a890a7200c1f88f3d22b912166a589e2829f053c3518a52829f355c522814f1466290c214842701ca292c22a88531321053e4c88d57148a290c0a7848513b63584525845510a734b450384271d51121652189910042009c00c819d016e032488d8a470a7a26dc04180751bdd053e4c88d57148a290c25e8a53084e121452b814f03f6276c6b08a4b08aa167c80844859322290c0138019084e164c2c289db0192292c05b84551d51053e2b284051aae291425e80d50b3a109421384290eea12144ed80b703060f848fe8bb10526213442988a5120e207c0a78549026e03b452591b5059e158c3f4852d149204fc50f823b00ee27d2242c5651016355c52284bd1ac2292c22a8549121a236ca648484976302dc5d84a078172281a6b1c1310a29294e529899105c2281a6b0c5871041357e1f092c09ab7151472f4d578d5a109421380df096935560f781eb03a1354e214902709fe3bc26a8c6a10959352e4d580210032260c0418d4a9a9b29fc01580210032030c4c18d4d13ca14dc04189ab026a352e03a8d4b1c8a353e27e8dfa9a9b202c0138019084a109c6a6820d0b56133c4ef80c913c210b4753900908f2400a6a6c9830ba600ac01085c10032109c2148083135604d403a941f1a9613544f3855b0efe27b4391876313be15cc6a14d4b8852390a4ddc4d5204d030e69680c29043063c92640c3a3f620841048021084e41bc0ea90692452453498880c3137620543648d431a8b15cc2b38a989a87109469fd02f1c8a33c62259008937700ac01080270032299c5388a370ad23fcc1ed920b1375030e3578425084e10a43c78cf112d248545338a5b0a5a298c26a842d1ff6411475c90492076393c01882c30b5e484c0614cf1804e173c361829f05a129fe4f18a7f03d233c44cd920b148e34f616e8a0e99e334b42e085cf084e33c452f4a7f9a5a29fa698d3b70f020c643e54d2f81be1f42696c0270032032a53fc20903a528a6514928914fd34ae1c384149a4f0e1c39b835903d643f2690c5bb0b8e18a44284d178312048c0e84cf387b61dd48da434f9fbe0ce20bac34f1a2e41dc679817511f931e6102927a82eb41dc6798c791a42197c0ba4d25a8d63d3a68bcd17069e492c79d8d11901646720bacc791a4205d46884d21a1aa343e25482d082eb12a483b81511a1e0a7c1e283c902e9345e1a78c791a2e1714307861329aa437c98b4d1f97ea0b8c55e4d17a8e6459c92590771a22)))) (q (q (ReplayFast.packedGroup 6 0x840138019010626e409a811120a5135e0d38489026e07940f0441d8fee3612172c13b06d648dc90d41e582be297c4ef859309a20ffc06141a794a604de0f081371aae134209bc13713ae078432380270032067406489cf0ade057c21480c707b20b940d381e5132e29d405b84d51d5907962b784550b3e0792172c56f030e29cc8e9899a826f275c0af81370ace283c06382dd133504de1728137018d0b960af89e30b260ffc53f4137899210244eb80210032109421482e50b2622ac20e891112be22ec2a48973026e1234944853713661f7c45c884509ae13243fc8425137a35cc100816119e203123efc4c90ff2057c3ef89bd1ae608049648ed514f20f546a647df8042006426b441d8042006442b8927026e107426bc9cf010650c46a1441d88121324212842902be150494489b30a2e212c44f841d084e238c80a902720123f444bf89bd1ae6115c26b83a30402058498f9293049e013c2ff87de924f212c44f84c90812057c20e8425084e10a42a08517251214b44d987ed096a238c80a902720123f444bf89bd1ae6115c26b83a304024a4c09d824f0bfe014c98f87de915722ac4eb48bb8b2613243fc840913ae2004212842912be123494485370a5a26cc39287e90e9a1bec9e648ab8b260824400885703e607c420484c902be10942148541251214b44d987e91fa20ffc0e883250f95215e29b848d8992057c21488e3204e135453a89cf28fa50c45af42e583c2275c0af842905ca14dc4f284d50b3e409a172c02b003204d42cf8d4a83cb109c80a41e193ae20040af80270032109421391c703ca16ac06381ed041a032425782e503c2278c4f089830ace115425e905083c3490c0af856f03c2266c53980b7097a3b020f0c0c707b215bc26485d30b82173c2e481a703c2270449389bc83c31fe40f042e589921fe40af802b0042009c00c8a5f13be26e42b583d903c30dc40f041e583ca031c4ca82dd1415079642b82e50aca471c4eb87790b321014264815f084a109c2148d57018e10243fc81e513d229e40d384550a922a34a3e88b30e5640ec827848d1251079606388570aca471c4eb815f0ba6009c00c84270d46032487b87c5263234040f2898305ba27520f2c3a5004e173c14f84c9018e10246ab85d30b9207f41ec81a703ca1d0c45d8ed506be0dbc917887393de0b744c341a7818e0f640fe84c90ff2061c2128429251214dc517840d1176215445981a70a9204444de485785ca15948e389d702be2a0c52f89e3139e29cc2a4891110ae031c9118a0e85cb15944eb84c902be109421387f705ca22ac43986910d2e12b453948ab8992057c2128429138921ce52f840510e6355c53942e589921fdc2b291c713ae1de42cc8405084a109c21482e513be2644455892910e622cc4f0897305522792455c425084e1a4434b84ad13c10b9617280c6876b1fdc212842914ae24a4395872d143e298a172c4c90aca471c4eb81870ef2057c2e980270032109c0fe83d9019227ac87b87c52632079445588bb076a3b5414982e905ca0d7c1b28987245e26320f2c3d90ef207924f5c2e91329079642a88b3230a079427f8ff893b31a5c43949d79422268416e80c69397135478949c58e561cb451444c9899229ba4d3c425084e10a477d8efd09163be22cac5370269132626489cf14f6057c5438595134e358454b859f11c5269e0af8a870b2a269c013801913d603244ddc0b71357167c88d45958992273c53d89a7097a009c00c84272022115454b8d6113d603244dd44c9804e006454d859514de26ac54f91c713d6269c06484c9137702dc75549ab8f1e24cc5378a9b0cd616544d384c92045249e213842920a916560af8a870ba61704a1889270e462a7c2ca8a971ac227ac2bb859f005600648198d53026a05c46a14927829e165454b48e3884e238a2cad43102be2a1c0108019085229bc2b38589010614dc2cf89bb151d16262cf8d428a8b2004712415f82be363c0af89a70a7a272c2a28589152e008400c8425084e163c2978a8f010601d42168d8d1c99123e03a898c82bf057c2a285890ba600842e085cf0b920064213853d0a5e2a2c4e0848f139e267c0418a7500ea298c22a8e3e891f173c2e4815f0a7a17042e9852f13822a3430f848f00420064041448f8a8a14f42c7852f28621624213899f1ab601d472a415f8a7a057c2ca89ab0a8a16244e2802b0042009c00c858f137215bc4c080c9016e3aba0afc5950a8a1624214813d0e42123c4f381f9124e21042c78515021e36540af49278a8a162424788fb1f12355c53b448f8a8a1c8409e85950e56166c212842713b226d406384030ff20dc478a816117ae0f544208845112e20042c790010f961dc43c0892713ae207c069848f096a28e41ec89e093af06144eb49d993b22104424895d11f64adc39580c70ff20dc49df49d98a8a04f4063872108520dc4a0b810f0b1e14524ebc17f030e27649db908b05de42144eb45898b12236a2cac5450b2a10a43908d62936b07e40ff89828fe71094214872b1491151629e85448ee7203488b45459af635f46c08021003250c40418d670a8a26ac4c189e90c3e01d472345459ace14bc6bd8d7d1b0250c43f984291ac204c42c88773136a14545098d890df615146c581ff134a26845af856d1329362e4e489c50c3e2d7c9ef856d14ad) (ReplayFast.packedGroup 6 0x57c0a78723096e281c264848b084e406c37f84b914f9122e0a7815f02ba069c06185d30b821c8c25b8a070992173c23985670dfe1a3481c414f818612f4213814f0ee251ea0a7c425084e053c80184292026030c25b91c7097a05740af85d30056006498c901b09fe3bac09a8171089238fa0a7c0c3096e471c0a784bd034e281c0ae815f0ba600ac00c8425084e10a423a877128f63a9c756931909163ad453b84ff09aa399c2ca8a74897b12f406184b7004e0064213913d238e032475740c3818612f421385890b3e40522c4c4272021030e0ae81370992057c2e985c1084e10a425e80c301ca053c3918589147d030e25e81a7139e0574264815f0ba6170406187230ace162637f904a8acf2a6422a8a7c818704dc0d389cf0ace030c2c987710e9611544f3858914211dc62c98d768e97069c4e7859313c228342c4c0bb0b3e3aaa2b3ca3b08aa28e2061c3f5097a009c00c81a702be057406180c9139e35342b38455244e265a2b3c9a1142202dc75183e3018d030e1fb80c2897b069c0ae813702be15942b38575097a353446d8a3b07ee279a246c72d06ca1d320d3c74b0852109c09b81a7147a03940ae84c902be174c2e0858928fa12348e38723153a1bfc816448d8852109c09b81a7147a03942c4815d152a159c2cf848c8b13069c3b88a7902ba10a42138137147a039454a8567004200642128537055250c404185888ee3069c2148427026e28f40728a9502ba1154213877911c51d2e0ae81a70852109c09b8a3d01ca2a540af84250e9629e422a877128fa2a34216903a8ee327a401580190a6e04d475d89c88e97069c2148427026e28f4072815d02be27a40138019085203244d280b722361d2ca3e8eac8e97109421384290b3e0aa225ec4bd0ae620844f6471d861a1f2a2a8c17306610d763f487ca834f069c49980c705be174c2e0815f0e4605742648a1d0dfe19ac81c41a7826e053c0d38a3b026e13242138d572862316c51c41a78f02069c1ae43b5a05e3ac423c901686bb20042e080270b9e006421386890f9a20542c980ce834f17042e7842707ee1a246ba415d818e057c69e899a826f057c0d3835d076a15441ae81a7076a057c0ae84c90fe204dc2e080270b9e0064213871d0d1a032c4b4471d93c63584540856d0eea1c748e7890712ca326c063471d93c6358454084551aae35a22a8c673141d152681c901b08f63ad21dac4c9026e069c1ae85491af235842e985c102be1c8c2a883b5018d15462b986ff084a109c214872b0e5a28ac819859f22a60aa46b943b58ae61bfc3f8840923fe25ac4ab81dd06ca26cc5168537076a28aa2a4c35d034e15cc26486ff0ba617040af81370e4640cc38e8549084a10a4944835d034e15cc26486ff0fe21dd40ae85d30b82057c09b8723080a35844f2859b0aa224943488425084e167c256915313c11c762a484c902ba35844c8454986ba069c2b984c90dfe174c2e0815f026e1c8c819842508524a240d384c90dfe0d742e985c102be04dc39185970a922b1c0e58ff907b6031a2a4c9cf0a92275a2a8c7f10aa115262b986ff0fe20ed453a8549120e15464b2871c876b10a426a902c86bb13240d387f10eea174c2e0815f026e1c8c2028425085215446b08a5f14ce1bfc2cc85690ee24a24531872b20ba0d7448589071166167c2d0895712ca0ed4494874b0f4229ac34886170cca1b3a3b8c15f14be069c2a884c91ac2299c511872d09ae298c29b85690fe234b41b581dd12aa252c38ed1ff018d15460ae89de89af272c0f1835c834f04dc5388137084a10a42a892891522166c0ae89ed034e13243f9815f15121014213882110962a644b984d5121622cc47f92a7139a1c7426b8a9d0fee1dc44948a7d0d22167c256484b826e05746b089ec904315944108d448aa3057409b89ed02be2a246b08a711a8a04dc0ae89ed1ac22a64264815f1aae29f453884550aa20f543f984270ee22a746a687798b3e44023b8c4050fee27622a8c13702ba27b46b081371462057c54484c9153215442b38a708aa32a642a887f9018d15466ab80c714fa0d942a888b5081a080c4d44551920e152453841a7884e10a43b88779272e2a620aec19d0ba617040af81370e4613240ae85970aa2069c533949b14bd154609b85508e3b057c54488571531057609b815d0eea15460d38a7089af14dc5488425139e29f425c842d0b3e401225ec4bd0af215d454444bd94e215dc52f415d884e10a426b84bd0fd205742ad44d7884e10a43f185a10ab512f626b815d2499069e0ce81371af105760ce85d30b82057c09b87230992009c00c8425084e03240ae8ac7139e069c4cd89a9132e1bfc2cf9152834f04dc56389cf0b3e02dc2b2818302be04dc264842721ee19940d3871d10aa25b425e8a890fe2357a25ec42721ee19944a18a7d097a3aaa0aec5650306174c2e0815f026e1c8c2648a7114be26543f883e10dfe07ec0ae859f01ce409226bc5d30b82057c09b87230992135c2a88a7114be15dc5f04551804e00640ce80c90b82173c213868d12d1135e0ce8425085207bc29681370aca15443f786911af204dc264815f14e2297c53187f10dfe166c44441e1a8263fda0d3c3d9018d04de0a789d703c204dc0d384d702be297c2b5842508521f7c29b8a6309aa10b42cf90448fbf265452f819d0056)) (q (ReplayFast.packedGroup 6 0x648f94965803243ba4b0c0192289257e00c927692b300649164955803231624a1c019233124f600c91729267006486449298032451a493c01912c11da600c8768924b006485a4231803208c248ec0192101244600c907e829700640a5402d803200b22ebc0190bad242e30f92bc920f241c1508e88920f3c6c1528e7291ef0064a198e5b24e5238e16393ce90572ddc3cc8827105624fc49e87070b6e25ea46dd0cb0b5e406c3cc9014917711ec7bc48b3843e086c1c082f29157087c10d837f1bf1228607986e126d522263f586d690ff1dfc89f487d81b64b92439c5e91a0d21964048d2a90bb1a8c5da4857820e2d0242ac03916750e161c2887c84d3177c134484b829223da423c4cf1d21208604f94da80df01bc6e647f38032007c8c744eb8baa13aa3efc40914a91e861b88e0e8a33166c28c4779a88e3d1a3b8c3711e291d2e10a91228d230dac90d45d386c63d6a2e8c7f91d85173e09881ce8b932ee474945c3899e471a2e0c20d0b55165640092028b1315ac43f456988ee391226bc1eb082d08de10d821d21a900965e38540803f086c10e92c7249643541668569003e009410c8593129e53b44ac402583da1f9c932401f8436009461a92c70436492c10e90d5059a07b43f3801f24c9078e0f18972803f4b1c10d924b043a435416680d30fda31842b4823703e21fac2b2801e80531cbc26b401f843e08741e98029003e009400b8a5913ba28d44c98a69144216740c181fb0b12298429a853714da10744dc4589843e08741e98a35080a29742ea80290a2e04fc8ac885d0ac624444b98a64846f1a4400f82190b86086c00b853b0a7a14bc42380831bfe0a2c4fe89f7130a08dc4f845698b86086c925821d21aa4b1c2ea94790ad22d542ca858921ed16562e185d10d11162610d924b043a435496387e7059a07b42cf92648ad313448e3894f29da43da2b3c77f0f951356292844289931fa43f283ef13b60f3a25ec42d2431122e28f91c0890b1d5c3b087ee885f02848ea4429809e17fc12c938282d74c440b5805700aa4302212c6c30d96533a1fbc1ed03e2164c1fb81d08553247401d94a6818f1ccc30a40c380321e143c494f28057179c34240279c6a112c7fa40198032009c639898a804f006416f80c68043112c7e440198056355c0138425018600841cb8fc900320aa453c842d0a6a2a32154c0c30b82173c402918a8057009c21280c300420e5c7e480191fa617e42148fcf049e1d143c787191fae1b7c2ee93c90e01006606180210c6a0aa40618021072e009c2148fcf0ec618d427c8a410a7e030c0158019026a14d46b0947c855314ec541402180420aa406382d713150aa601082e3018d00862428021140627cc4c3802701860aa44d681ff0a6a273c4ff8b39085d1216061853f09090086061838100411216242848b1359121603c8075130d008601080c70552109421492891aae1212245c077130112168b58027084a12144d689871672122a242c027084a0b8c4cf8981090a265a247d4db0661121603c848480430084061873723e1122e03a8e2c80430aa401080190106269415489c9004e01d47154485885a38b2213c72f1395009e06380c3004e109c16e853f1301109e01380c30ba617042e785c90a7e26ba154c53f0185077e40286350edd069e3fe926e829f202420a830f1a4d009e01380c706da21ca013c14f06be030c01380c706c6077c0d3848e83bf030c0ef89f50a6a030c515873723e231cc54641df9aae008400c8155010610940ef8d831449077e0618027034f08ec09b81f323d1057e450886482bb1fac3e5414f818e0d8c0a78429084e039451681550186008400c8425084e355c5128535091e28ac0418a23085a35fa0a7c14f018610942149289018e0db421380e502aa0d7c0ae848905ea0bcc11d8a0113fe45ac29d89fb167201d426a8e4e82bb031c1b6835f0186355c4fc823b05ea0bca0a7c0c706da0d7c06182f505e608ec4c341378e6e0d6a061c0c300560084013801902ba14dc4dc842508520574944814f018613240af81370b26297c2458a23132a26d44ef8599080e04ec1b58d6b0222077a09bc15d0a6e008400c8083034e053c061813702be00ac51b8a5f132a079403a81350552353c0888dfc855300ac00c81350909069e0ae8537029e030c09b815f146e297c24581a703ca277c2b587de83cb1e0440083f70b264d7c104818d0f960c640e841a782ba14dc0a780c3084a109c21491c7055212f452d415d81861094214815d14c6069c0f28a5b085a40fc2608994897b030c4ef815f14be00ac0108027003226e409a8111134d07960ae80c3034e273c5358995099210a430f84cb2862416a0aec0c314a605740d3c0c302be069c52f415d818605742168a6282bb12240a780c302be1094214859f208a297c245856b03c9053e0618a71029e05742b4848a829f057426486ff0ba617040af8723208613240ae86ff029e174c2e0815f0e464092245c0c3026e109c2148a3701ca299a0d3c1a720cd053e061815f14be030c09b84270852053c06184c9091612dc2e985c102be1c8c0618425084e10a48a9902d097a135452d82a914c512f60618a6689171bfc53841a7818604dc2138429029f039451b40c3826e109c21481a7018612dc503814f01ca12e451c414f82ba069c06185d30b82) (q (ReplayFast.packedGroup 6 0xcdc1e287ef031a483c98b83470022093419c83970e860824294927a966323dc36c925728662cbe34584d101960334104859322ce037c0218d5524f62f3a563c5250fdd1b6647b86d9158e1a8c5484ac78db223dc92b8a9094f31fa43f1876e8db323dc59485e70c121b6436382b1019a2b1c1628a788db32ca430485e724ae249c36c4b2985623d1c704844d1e992a760e181b703e92a3654682d705b22a72563c6a3003e45a44dc8bcf031a483a560cac107ca0f8c61d4ac19a760fa460f4a9f96520b7c5894a81813e2a048ea4a9d95820fa45904a89a2ee2a2254cc7ed0fce024c0598651142a1c543b74a91a866510a546d46107c60f945f84a7ba99e1bc419b48f7856229ec47b49b58bda26d45438686949b179c32b8a4c91ef0ac479b471d8cf21a32040c03d04fa016493988f701010ac6158871d056a3fda47bc20511ed2a0604f90c1037601844b24a758ba62c1238ec01f1502195c38e86a314ea2f3c54685e70d8e2a4484f8a7f83e229fa548c6c70bce2f3c3518657003e18242eb920f031a0332546ca8114ea1c745488a8d019a51540218a98953717b49654a99a13e2a560f88a94951b007c54086570e3a2a4453a8a97058a0ac404f9443151a3fd42ef8ff9004e3fac3098ebd091603348608ff1033a3b9c27f9194952f17b4547868c952b082499a4a91950229d415886bd27a92a3e34187ff084a1eac5334a4d8d0e0b1c3048a4c951b09941318e3a8e3b2a0432b82b114ea1c7492584d10d7a4b8c9ea471d9502195c00f82c70e3a179c3048687149b18dc488c9950ed11c7653a8a81179e027c1628a4d003e31bc11e891105221a2c06687810b264d7c400871c922300f45839273122231e2545d3e311ca200c6054a898a2a34da543c7b5299d2a0e20994fd03da30aa540c2a105623e5a53fd20f0bae181486f868c87a3007c1e84a7d8a4e10fa53dc2b71cdd29e679b82a31e2d29de98b947294eb0ac41598e9e949b03349068a4c9433179c9d2495f82ce28621e8c95f07a129ce32986d894e3179c992863694df1c344de4a6d82ce29ae59980ca94d320143c08683132a1fbc85c869f132d299e8b185d694cb2f142618a6382ce07d2530c9a103e9297e07f802c93ff1e0c4ff4a5da7fa4afa52dcaeb15ce0d9457c4a59829614b252bc1930abd29563d9943a8ab71e0c2ad4a538fca1fb436a4a51803a04340a08b06949300dc41e882928b928fe51e8057028a020a218c431172e2cc251ec13706b6181431b4a3b856a0a9c78e4a3981620b4a51bc5e5287928d640586d4946320347a0438da39a0e34302863c8b9f173c20049ff8cba11ba2abc5570fdd25061e4829e880f035420349058f061582061c0c30fdd227e07a81a1006e27fc41b811a8d3739ac79781a11da106560ca8699832200b230dc36306e233d21a0c22f0d1905260a4810c81ef1cac3fc8941080e47741b2813f0d361a6448288fb113e22f44a983411daa4a1c3a886e101ee0ea430d936a945f07b48f34a2d900a18d48ce4a2b8c0e3af208fc147040a047c497817d00fe2682514c12102561fca512c37f1fd1132617a83ef0991288e13182651cc1101e2ce84071f890ebe1d78d0e94433bc477784fb1ded287e38989b4943b0d341a58989186d26061be8980942711ac234865d0abd249e2f38927292d109e69394f90de2109a508c723141e1b9c37486c50d9a1fba507cf190e4528362f18224925b07f41ec892d23091d1e379874694171ffc31a8719034e1fa439989970f9128260318440940f0edc1684a018bfe248210ac4950bad023e0478215009a2802501c023053d280644182ae93ff2304475934285e30cf417849fd8c1218ea4fdc5e527b527e61b7931c93ef00f406589f5803602124f9c5cd0b7e1a224f8c3ff03a127be008935693db13d4375877b0f9521c6400878103c51d7e0ff875e8a3b1cbc32084d70a3a1b94438904c93d708042e98fad027608cc30b8c890ee127a69dd8b5707b62d624f3d0a704764a8c116822f1096263e4b089ae89af1cbc78944c986f613244c783590fc6135a4f2c03d2455118e19484628e1b1c6c38685d693c708043fc88ca93c3070404549df97a202224eec6e10bc21e6c3258707128e21ec4458bda93b7110c80549d988ba423486549d78eca0a220c2c571030927561ca8082939f0df419a406380c650924e6c1990f164ac427983ce939725640e749c99342073a4e3d30108da19743e649c581ba00b24e0c3d3058a07d245bc7f50ce60f947464185830a44b445b8f5c80030004004811885db0a9417682ae89bf03d426f41db8ff217441b2872d03b526f63f687e70edd20b62eb89670c6d1d7e06a813d00ea12f4416460b8c12086c2f4875f0eaa533c213c65f0bad078e30594b0810f078c21340198032021a4dcc019187d26d600c8cfc8e2b006438a49b3803234824d7c019249d26b600c8b2e93530064504425d803209723c1c0190f05205e00c881690a3006442841938032064a453c019114d269e00c94aa934b0064a4949a1803248724cfc0192919266e00c948e932f0064a5e4995803253024c9c019298d047e00c811e932300648f2498d803253ca4c5c01927b9261e00c9200930b006468c498380324f024c0c0191bc125fe00c8a5092f700644e34235803208d24b9c019285525b600c929692d7) (ReplayFast.packedGroup 6 0x33ac67e4c5ba2ce53a462d4cfd8d161ecc1584ceb858e1ab4a138c5b9d0e0a84a754c2f85220d7c145823b04662d3453a8395076129d653a8a8d0cce4a4c09d8b1d113a21249354b7797b20b3a597c6570bad2c9ea6c9306960b0b1443293e903ea008c0a94afd9e3e0a9473a4a8d95fa0b846754a8b8a023aba53ac21507aa0b7416f8a74950707d42a0899902a6041428a4a698fde0f4c378874290cb0ef405393e88dd307d42948152892b08541ea82dd05be27ac58242b983e207cc3f9945322150ade3d987bd0fdd0ac63ae876b0fdd0a8e1fa868a842b0a8c1588215056e17ac8838d60856f0ae41518b2f003e0ac410a82b70dd2492c15c91070b76024c1698b1b004d0ade15c82a3165e0ac49d782b708331a8c24a42b785720a8c1588215003e0adc67e802700ca41dc8e08741165e011404f837b12d90ae61588215003e106415c86e98082034404989af0993007404242b98832492c15c82a3056208546a28d53220e16ec0498b1b05a5106620c82a30d460ac46a28495808a307220cc2b1275e0adc15c82a3056208546a28d53220e41dca7485bd0992502c8b342b7842a31ba151c2a305620854a33801128ea10643648495056e1ba4925915510a73fbc71a84491fd51ba62f784a90dd112562f78a8310ca461a15bc2b7042a0ac4151841927c6519c0239475234a007c42986e9059e427c5ec865703e228bc59384951d2e26344b146e98d8e4f8ca3380470bde007c8ba91870c121cdc59d94f90ed2309c06183330f061ba43c64853842a0ac42f782a308324f8c8d283091ac612a68ba8381230d10661518215056217bc31d860915164caa151c41905620854a33801300220a8c5418b0d24160c241bd81ed049a45a49f48853262d0a8e20c86a305620854a338013002251d415184a9004e4f5436583af24960b3c5ec844103c61e0498b43af875e41dc68d91c089530a8c20c86a305620854a33804728ea469400f82b71d2e12a468c82cf213e2f6432b8a8d145e2c9c534896289530a8c20c82b1042a519c02380150bde46945bb8c2e8547106435182b1042a519c00980110bde51d400f83090546009c9ea86cb09520b3c84f8bd90cae07c462d44a9948a0ebc25486130fde4fa43c289b885470ac410a841906121a8c8d282a31ac70b3c84f8bd903e22ebc9db8a8c85470ac410a841928ce00448d28a45054630be5468c2f175e195c8b442a388321a8c158821528ce004ca3a91a50bde1ffc86f87ef27d2270c1514c2f856217bc34644198562085400f8419153230bc63744198562085447284191505342e6b194c2985f53f46174215842a342c59782151a1635126b4c99f0f99359e0f681f3145205f2615c6a712c24dbc14f4215856230ac13b8d670d8218ac116801f21aa427c4d780a30429359e1588c2b04ee08b4117801f0f2a30fa6b1ca7316a9342e1588c2b04ee08b47344c2198420f746854a63978a298a6b0cd45165d29b68888a6d0105357e06680cb013a026c261820514c5356e10480cc9aaf466c08d4d53a06a353e7368e489a9b1a343bd85d69a47110421f85c50a3e348a6a5c4d1153e30d487b4d23853e0bec0864c2b9a4630ac5978d231856351615c82b71d6534b640586d0985730ac1584d239a46007c158822f11ee0b4c16781f117b208b44d782fb0cae316a691cd23056230ac13a823f1a5a45a48b38b1b0fc3009c151c2a3056e1f82696c2b11a4608fc139801f045e195c6968d43900a1c3469ec9950edd34b600f82b1045e08fc16289b91a46195c60686cb084a195c00f868d04623b2a695c16502da07d2691c01f056208bc47b822d1a4630fa617c413172e30ba691c2b104ea348c22fd16729d2117a013c0271fd5348e158822f2749348625894e9201530ae116801f14fe307220ac413082a07b49034a8395060c241c980b305a60b3c60581f118562f6268cc01f175e0b4c84f8a989a1f1f2c3f486150461341e6138d010d1933f67cb82a71fed33d633d90f6993701148724bd197a23a82640cb0506c62c72594cb290fd2069a639d0f7153f2a7c16e82e11a45318605493a098b74edc3464c59953230fe16989af03e20b3c5cb8bd905f64eda54cc6ab153130de3a18c2690cb0dec4328b0d1c7130ae3f183ce97c326f49614bd78e6e1dba5e8c0e701c638da5dcccef06d62eca5d7c01f03e207b44c981cc972f17bc95d4419a8ce0044009830907260dec059824d2656200c429841927d230ba5bbc6a3003e1a0433c87ff152e0ccc37885d70c22092486f8b9496bf0b7416c80b517cd29163088a4496ab24443434215a7d2064410a43b196aa0b7c1d84b579442056ca0f4b5595560b845d74b4188620b845534b3b8de20d4459ccc270bad2cbe7fb82bb1d3d2ca638c87fd0f9129fe04988f7816628144b04215853a007c11782148db300744d343f7a4720a7a158c3f705623d947a743f791ee0ac436c924b1c163d7c53f8b2f0196033436490d5213e00440218bcf07ee32047434a7f8db223dc00f8b290bce2ce435186c721aa427c32b8a7f179d2ce659485e70db22864598c795059d2a560f881ed03a11b6647b86d91662033435194330196010c59c8a9522d12ce647b86d9019a1b2c351801f179e06349078b3921be18444a14b398db223dc35186cb019a50cc0658043058a2f3c00f8657152e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34a46998c1f164a347405d875e94d32c5c55783631601101e55382dd140e1b2c2cf87ef14d2148429788f7080d2c161e983350bda227a541c3951acd298e04580e521aa08fc8b4805d01ae07c400f8215143e17bc1878b4f1305287e04580e5136b316c86a489f8ca60ae63c285d681cb022c07287ff233a195c10a88650572227ca6a82c527d208f453193e90026020a44fc21507ea039236cc0110db1039604586a301ca141415c821507de195c85094d527d208fc9f98bc528311046908873d0bad0396072808b045e4e9c68840e58116039468842b38b9a0a7a072d0a701161a8c10a80e508220e540968289058a0aca208c0e5214e0ae410a841105120e5c15c808b042a429c07286a30986536c32b93170d1a16fca5c86cb0fde14bc3a14411847a007c11f93f3058a287c67e40e5842a219485382b901161a8c072839505120b140b182b3a74e16fc2f6841081cb0ae404586a3042a130c9f494db01ca20141cb87ef05121ccc11e93111369039610a82b909864fa4a6d86570d1a16fc2f680e5051208f467e40e5a62e08541f990a701161a8c61684c304f20c7461a94b90d961fbc3a1821507aa14842cf80e511ee227c1598eaf160a364c5418b22960b2d7461c8c1f13d6302244fced31e9639bc7a2889f1e912a2e195925893632ee46a4440799ce2c941b58d388573022c15c840713621a8c5458504880f022c61787ff233a0ae410a8b050bde195c00f86a30f661fbc4ca86bd0f821f14193831b07ea0ffc1478a2f22962f3c11f89b90de6484428a91c10fa231ac672840718b13396a0f8f6f1903112c803900f09f64022635c215063630fc635840785ba307c6848ce71a5234cc0fd8183080d31ae5628b2301763a5a582c7ff233a17bc32b801f0d461ecc3f786bd0cf20c6c1fa828f058a08fc11e89b92422169c5824c2f811630bc6884c59962e2cf41b28b0095ff2cac5568b130ba62bfa617c2b9151717bc9d342b98116344415c821507e62f3c148831d10ca022c351880b04122e4436b4a8385ba347247bd17714420acc5458eb48573022c68882150522219418f8395072e0a2c162823d0476022c35182b910161b5c22fc5a70b3e14bc54142b98522085415c8865072a0e5c14582c501161a8c40588fd0dae15042d3852903e90ae63d983bf28950a8e379851481170a8c0458a7f08be007c10a8327061e08bc11688f7059e0b4411f82b916af53ac1538d5294ff007c13a8a7f059d2d3e18183d30f12175a54fc5c50735022e94a808a8cdb0114a2a411fa496352a045c2a3042a08b408f83ff01160fd48a5845f102a2a7a30dceb50e923ac2274c61b09d114ce086898289d30dac672411f842a0a8c194831b003e08bc47b822d061e0c9c22f811f04ea492c77f89af05a6008c00e81f305be277c0868d2309d2167c28391251a6e1bfc29f8b4c89d300744ef924b0a6634dc27493d728aa30ba299d24b0a7e2d3437f91ec823f007c10a82a30636279c1478233169e047c336839d0a66051a336c531028f47045ab411f842a0a8c00f831b051e2d3c16f89e706520c9c22f8d370cda33b45ab91c109160b1411e831b061e0c9c00f811f028e1004086829b130519b61d8866d09162d5e2cf900a8cdb507c520807502b632043368ef4969f0854151831b051e08f400f822f11ee08b422f8b4f16ae085418d822d185e02ac106897e96af007ca1989e112fd2d3e10a82a306360a3c119801f13ce0e7429d8b57042a0a8c18d801f051e0ec411f822f11ee117c5a78c2f091645c480585a50de52d5e10a82a30636007c4f3828f04660e741d882c5047a08bc47b822d286627844c181050a762d3e10a832906360c9c69b8b57187d2a2692393d685bf2a2416e82df169d30fe7708fd10a023f5a54cc1e308812a467798dfb08963ba222fc2a3153217bc00f822d11ee30fc548845e9533007c020827504fe3162548c2a311c717bc9d246bd8e7e1cec2eb42a3854645041c782a2888b1af416742cb8f06064c2b041ab9db606aa151c2a315322a441658b3518d60a2411f823b047a238c162801f042a346c03f817102ce05dc0fa80a729b600b424284449a370854261808329b6005401f8485136a0cd468cc29f0b9a0c12635c39715210b2e5488a9905960a2411e853f160d197632e87ee85970b2c54c4c2f92d22a7a548c2a30e5202cc5488a9985220e5c6174a8996420b846a347298e523e424dac01f076e0a743868334873717343a142ff8a0240c2151c2ff0546450217fc2ff05460a2411e823b047e007c54c839b042a26d429f801f153208540418b07007e201c29d90d315122bf6386865309092a2669b8c6b066a53c42798a8914420a8415985011d15281e5038a7585420acc7424a078ef22bf24dac01f0cae0b144da8cfd14ea281a67ec4c301064fa401f8fde99d73a6c1598f2c85ff0a8c144823b047e08cc1cd839d00fe08cc1ce801f15321a2c10a87bd0f661fbc53a82d103e207cc3f98a290a6e0bfc3a14a7587ea1ef443282c527d2058c0118b95290d281e00f865710ca0b1495d89b502c616fc208c335140e0c1401193e8873b2d341d88b4114e90a8e1cb839b04f202cc10a82a316ed0e6e10a8ceb05220e74059839b081e1044145823d0476316c43282c503ea1a2c3d983f10fde14a45824ceb851608f41488c2f042a) (ReplayFast.packedGroup 6 0x2c82150c08b042a0a8437487290eeb09dc1938a2f213d1ba615087290116085413b909f03e61ba418783548dd3202c87184cf011609dc86a867b0542191c31a8815057619ce55382dd12e10a86045880b0c6a02cc315821528664fec0658045050e08ec1508537145e45a441087ef0e86533c5dc42a19016022c31a80b32866032c02282870476033410a8011036a07049ad93fb0c8e185c1ea86e915be0a8455b8aa705ba0fcc1ff8b9d171a2e9c4d88b950eea1cb433987f1066a1bec3d146e990420b1437487ee856b381415a8e328547533c1514c398fe225ba617c173050d30b6318862b0fd2267c55084008ea3022c30b821507aa1e843f886730ea2079c4ae8b1911ba14bc2438b1696170fcc066463996161ef431c4a55814e0a7a31ccb0b14aa18e2614d175255d024e049930a981318a4061876908012fb62f392390c7a29543464bc5811644247528ade97731bc419a4b758bd21ebca574b5f82ca033a5aecc270d112d5e2f394c326561ef43d994ae969f1e5433f4b0590420b1c33f4ae9904219fa56fc1ad0542056c0d54ab58e8226023c4c7850f1226a2550c7ef057343b415c4a7fa0460ad47a3489f913e484253ac125005928ee3c283d285773a5c15d8fd49467202c29f80b30dad28763ff87390fdd281e974851493cb1e2c7a947798ef23d324dac8030d150a864da8f9505423cca4dac2b520e1267601e8a1b13c9033e59980ce911302cc696473983c6110c39c894281cb29d4072460d8de64562227ca9919d211021ddc7e311110b860088a1b1cc90a96396899c835b2ba415a8e008117113c323821501160a9422781ad21aa4ebc35186d9010a00f459a801522d2035c0f981ed03e205d450382e1011205ec4da801f0b3e272c20083bb0c190b8622781ad054a43549d7808b0d461b64042803d166a08544da82e0889f022c1528a7f089e02224dac7ff143a1ecc84e42e1a62e4592152c2e1042a0fec1528a7e85c30b84152c1ad22ce4354a74808b146626d48d294eb054a260a4dac1ad13690b860d68a7f0d1628cc16782e1016528ce0d6916729d22d5a50fc1ed145221e250ec6a3003e270634087ff0d061ecc353c6bd0fdd0eee3f483bb06b1183617a89c0870b08541c288030f66141616782d100ba298a1c2d32b18525392170c01f253a07b416682d10c1a1a9c3868e02835b0e145508505073e02cc36c81ad0116021401e80410e510b6e17082d905b62ad236cc01b0db114160458089070b2a8410a8505143a28cc1888384943b2a8450e81ad0a0a0e7c059820b0116085450f808b042a28ec83b924b1dfe018c29b843e943f0c9c56f83ef24fa0b4c0a1824d0b7617149f280d0943b2a84282808b042a027c9fd839107de49f4517940b160a2fb2282caa127162a845a781ad011608542828a1d143e260a50ed07707de1d4c94e81ed1a09141605985050272287494590950c4a187c170807515c1287663d8214881f103c50e4b4f954203341fc8214960b17147184adf94520c6c5174aa194fe06b46884a7f811631ba51dd28b212a287c2258df3056a39c250fc2bb1aa50b8655182e116e9173e5a78aa286a71a8c00f8805132a1fba0d6c2150cae022c0d683f50f7a1ecc1fd93e9003631bc00f86a30d06287ca6a41ad8d16191c98b868b042a219404581ad06a60fcc10293e901ae423ca6f4353835a195c34685bf0d161a8c10a931710ca10041db83bf160a1b2c3f7820d0a7e14dc3a1837f211e0b146fc41ad8cae1a342f68215262e1a2c432808b035a0fcc9f48bcf29aa035ca6f8b010d96022c10a820903ea335c1a981510b3e1dbc2e78540835b022c044821508020efc34586a3160a1b2c3f786570d1a17bc04581ad14fe37fa0d6c68b160a0854200866501160f5451d84cf0cf62d7416e8aa10fea2aec56b80bb035a2b7c2cf91b896bb03346368ad517ce2dac2bc8b5f00ea167c6f84b4f86c62b42582c68b16031a8ca5c4a7fa4aa0d3415883a294d30d8c6324a63a2c6093251dcc7705ba2b9250fc7ef22c61af412649839d4e3ac42258dee81cb3b8c78b408b8116191c07244079e9614047a840e581160394688410d821a140481c82b51ea1043651d82ff20bd039604580e521aa08fc8b480d703e607c4351801f1306287c03f89a7080e1ffc4a186f30de205c408644079306022c35180e522d2035c50f807f080e07b40f88215080228a45314a1f8116039486a823b047e260c9f98a7f22d20174351801f042a287c3ff87c112861bc49888334943f022c07290d5130629fc203916900ba07b40f89167003e08542008993042a1004a748b07039e167c50349838116039486a823f22d2017406b81f303e21a8c00f821526d2287c3ff894307fe03343798a69021a1fcc4c1804894d30c9c18e8290943f085404580e522d2101c06b81ed03e2007c2008993143e08b43518a6390161b5c0658b9091ef039c0758de7054237a2203c08b01ca45a406b840711ee29fc88e48f7811603948b481f1080e46743f183d326d20852203c08b01ca435411d823f22d2035c3518a6314fe4fcc203807f134e07c400f8a2905f62c12203ca630116039486a823b047e4fcc53f86a3042a0fcc6168e8322d2017406b81f122ce007c04194e9007e2c1418983bb2742101ca7b880529e212dc2cf85610a763ffc47b8a6905ba)) (q (ReplayFast.packedGroup 6 0x30b4a68855f0a824f5c27c868d0f1e0aec67593071bd62bfa15dc08b0c6a093c03c821502a60c9c04986c9154e19cc05c84c71d6a39cc75f93850d490a8636c925c82a70a8403c808b0d821b1c2f3801f042a0aec0a9916921aa07cc06d860922ea534c59d839911f10aee150808b057645a486a81ed03e609ec8fa42bb842a022c15082bb0c5601e436086c70bce007c32b85d70de2533c16bc39506690aee18d92cd0ee90a86049807901161b0436385e7003e0854150815322d243540f980db0c1245d4a698b3b01ca0c6c47c41538d821b1c2f38657056a536c1df801316ee054c886860922ea182c59d838106690ad636385e706a650ec8bf42a181260a84072808b0c5618d403c86c10d8e1b242f3801f042a195c2eb82a7029e0a8c2a085ab03d65342153c6c10d8e1b242f3942901be491444f81268543022c31580790d821b1c36485e7003e085413b8b77213e435414e81ed0bae053c2d541ad8bce1a320d5d04b23863bb20cbcee902f313fc803414f8b9a179c9a840818c0a18240408196823f05c46174093811601e436486c7042a1e4c2d581c10199020641090d480f3022c08f8079010223941cf863e810301e4518809300f2047c00f808b042a1a8c0408629100a18bc0a78b350eb219fc1538c0929b62f3416282051311053e351943327f61db4222814f160a45a2040c0930e52020403c8179023e022c10a81ab05c20dfca6941ab823e022c5d08079010205ec10a909f21aa2084405853711fa50ec50f87428103024c10a808b023e01e40408b3503560b1491c81e71a56257c0d641e7814e3b120d6c08b023e182403c8bcd041a05f20d5c11f213e08540458079010228a410a808b023e48e4a6a83f501262cd41db8ba100f20cd42f481878a7a1c8a040c6a3003e50cc9fd814f213e18240408bcd22c203320a7c0db08c228ba049c079023e022c10a831b0bd64b348868327145e004c04988e5073e0fbc71c91e881274b3418d8327221a004c51786a322d2427ca6d867f226901e60458079042a047c04981870e52202418d910d08360fbc0a7801303da461c8f44187823e022c31f86470125054e14f94d50c12537a049c0790e52024c08f8c6f0d46022c10a831b221a0c3c00982a70cfe461ca6d88f9021b07cc8b4409380f21ca410a811f01160c3c2f5831b18de01e431e91750c0a04344b182ba80f3022c03c876d00f2022c08f9109042a054c404841b03560b6c0d693fb030e2b7c3ac882101261fba0d6c11f042a022c03c81531012106c0d582db03da006c04f8e0b178a42b41888d26835707b4404801f0c5e18a43519169213e109c4f0801129a5054e03c808b023e442410a8c6f02a61a8c044943327f62ba456f40798116047c31f8fd900f10436936909e80f3047c10a82a1063e0d7c059943327f6054c637808b0112442430b82b522ce06b40d5807500f230f456a8ad90ff2079c56e880b0a5e1b5456d859f02190ad691c8b0b28150a8610a808b023e022488480b328664fec0a98adf104231bc91c8ba128160ef41db82a12176150440586d52876133c2cf87910a2a4d6ca6b8c408543047c0a9808b0c2e08541ea8963056a01d403c8c3d15aa2b441008fac830f22fc4ce415382a60b7416c8b6a82a72aac16b8aa2823f0e7429f808b073a1db408f8729073a054c52180cc82a7047c10a808b073a1b74143818707622c1456f93fb038a14ec473411fa282007c045839d0c66085413b82a1030e0a9c4b08eff254614d408f801b0046035c0a982cd03ea02ac2d38c72823f061c08f42a785a60b3ca6e867e854308540458277073a18cc19392cd030e007c7058329008a326c150830f07fe072c1f983b105be1d4c2228961185613ac69b8c3f054e125477887991de912560ad85011c890a9e24a8edd054e3c1224ac15b1c95111657482ce873b0e741ca839d088a02cc04582150e524b3413b8327145e0b4a222c39d0166061c04584f7072a022c0599433042a4fec48484450c1209f431b8a2f0bd2385c168439d873a1ca410a80b3011609dc16981f3063645042f5839d030e28f45a082ba873b4a54045839d04f6492c0c384d10166022c1ce827b059e061c484940b24960ec45a684f714fe022c30b821506fa0fd424a82df151a1fc44b78b15097e2c721cec187042a022c36e80b309ee0a1c119823b073913de13b804528aa0b3a222c445050d0a861fc8c9a830f022c0c392cd04fa427c06b94430e51061e150839501160a8414086350c5618c413d87290166202c10a90d5213e035ca6d87ef0e4a438c267867b0526034c1af84b70c8e007c05780cd27f61e4c9ad90630dd21d0435e873b0a8213dc14e85150df6061c0458617042a0f5455b874f12a622943a882dd175a47445ce47519566474455441878116185c10a83d5030e0b7403a81ff01da20bc422895724d61d3c6a041878ea22c7c5a58b45161e100c100859923a2061c42d47518f421d3c58a8fdb16311ba640590e3019a08543c990d5213e035ca6d84cf0cf6418c9fd80b30fde1c941af84b70c8e0c7c1f983ff29aa17343a1852f0a421ba455b875105ba2eb45d9949b16491d465578ab929362aca374c08b0c2e1ba416e8075283e339c69c8c391a751ba63748b1f167a2d2c5a88b2b040215cc45b46e9842a02bc045861707aa1e845898b150ea2) (q (ReplayFast.packedGroup 6 0x874581870c95c72eac5714989931207d25d6cdeb1c5d2e6ea1d85d686b7084421e942f0c1e0d6a55dc0bb01722aea16ac6ad05a92e3e35e8aa085ab037c16a4b7da40a175a1f2c60929c50f5e1f283d717492d3e3f781e30e850d5e35e83569607196c32f875495ff07c416a4ac382060c12384c19b00c51c0e38485b10e0529d602380d08d3304cc53a447f88fe3f32256c51116050f3e11a84ac879b0f341e7829b0d310f865618aff1a760f846844a4996fa110a4bbc1a114911ca6394897695872bfc1f383d91a251ca6561903109023aba238c471169e1ca2560cac119a632a41f38bfa971b2e3475781a31ccd2e360d2819f1de12df689881e296f74e7c8484a2583de28925b7c7af28752db60e081b503e92dae60a8c2128a129fe39083389443427c6374997932e28842808a7e924b1eac8b1892496c7399c77a847b1dd52d7632c84669313155c4c44b5b8cb211b256ec7fd0edd197656e8ef28cb3196432e482b8a0220aa5a8c54b09e12d3e755847920212d2ea7c8a62968b007c3b44a4380f2290a5a0c737184d2cf68368e9696631c842088540917722ec73e4b218ffa34f258fd12707450db63fe87ca86c30db41b08b9a963b491c67a4b198a064e7a518cb15044506ae0d5901d09f640922a6c54d0fdd24ae51886dc920f459c8a58d2e8eeb1cdc495436786ce1dd2001c79f034a000a1b3c907191a0d9c5bf4b15807200ec7334b0f80b64c3a521caed18920b9c65d46738ce6290c673836716492c2e6348c7107b6321a582cc71190e0f9c5f54a8ba50a2a2a3b0c7570ec2309c7934a4f949e2db257fcc1318760f6c60f4ae98bce18ec2e292e295bf313462b8b6518aa310c3878be295bb40dc280902e95b717b43da8b5c95b317345ad4ad180f22f7a55bcf451e9611e47374a2583d60732061c8050185282e1cb8a0a93c70dc44f149e786fa279a3afc4c10ebd014620f805093731fc455b49af803e26e2453c01f114d01ee131807a88e312dc238448d8ff21232485c7f71215269696389ae846f08dc4d249858e822612494c07925bd1e1600f892885fb1e1417e487d828a289237ac14310f9041e37a810695731a0c340801f0bad2ade1b58c8a85d701e4175407b806a01ea214c079085125b61fa8d30925724ac4b64ab38a124baa058c07901612abe6548c4d05c62bc2555c0790f471e8ca2b4a7d94fa3f424fcd3bd221d0da64fc8ce706d234e2554c80d21e127d600989f4949f439c527447188e21ca2551cc290c792a369b6867694ff13f48164a7d9f9a11f47ea4a6f8492427a4c8c92b132111fe7e8847f1d2d29a6642919718e119ce3398b6e949f2e9c1b08b8e94870db41b08b92947b20143b746dd8dba2eca518ca6916f1278617d83ca85fb0bf41e649b588f238fa4d9ca07066d26c62e6865f133b0d4c3f7455b8de6156a4cbd033230628824c4c10519f125fe1ea89ea92871a0c3ff89430462484238ac63527721d449dc87ff0e29259e36b897f0da51c5695c89b317c2259c38a497f8d3e007c4cb4971a7e2006216cc7ff04360b62208c4110fdd23964728b7e92af02a4234491d900a01e405886d6920f0db41b08b7a91fb0f6465148f78fd61f32472cb8b07b62df245bc123025e00b225ec7f90fea338a0b0c13d02c212f4420489f89fe3fc242dc12b024200b2422c7ab0d1920be2248f4290135134658836119311e8e3d18cb106da2e223d1c36f06e62dfa3bacc4716ca0d8c6214751932e1ccc0d3469d8d3a1a7c537474f8b8a17343a190ec8e53407c89e8eae8dd324448bf43e383de02b448e43c787ae0f8c6084107878e041c18244f78f1613da36ecc7706ce33ba00cc80517ba00642f6876e8ce731c41b18c5c88e311fc2388ea887830f04200818f225d18e620082f51e45182e39e861489ef15842b1850722b113ae4ca80c289d30bdc0a444bf806a39fa24acbef17ca0d945f344619f9a38ac2268fd287a7100417a83d285c316ec2e3872285b70b6c1708c0f07be3092222c46b21ed109e32f87ee877f030c33f865f28150ec640289b325721b443b7869d0e190e760318a7d03e90e663a0815106b60c245e3438788f63fb21c2c43d087e16ec99643538c0a1d0a170c3d707ca306216fc9e916c50b6e1f183e907ba343216cc24304290a8637a8330842b1a0434182310d4d054e3d986530d19024e10c8395045a25fa045d3090116293c5d3408b89d24c1203cc215011601e42f380930542239431c815305b20e1c3ca838485b3054c1508093042a022c03c863911ca202420d81ed27c60b42150c08b00f2024c150827d0bce054c59842bb96664fea153c9b508350a860a98093011601e42f382a104f62cc2150c08b042a024c03c8b570542179c1438927169d0a860a98079011609dc04985e71661054e03c808b1432024e0498153042a022c03c86c70eda2fb2049c093071e054e8a08092829f1af48eb40e582764bbc949409380f208540a983270126022c0a780e50bce195c15a87b3274d053e03c821502a60c9c049808b0d9218d40a7916921aa241c13d827d04763a0c47b8a29154d053e10a8153063a085403c886502a60c9c0a781711a560b14143414f811618d403c86c102a60a8410a8327050e08cc11d801f0bce18ac32b85d7029e1b2415392470d8e1bcca67886501260f542d591fb03d6) (ReplayFast.packedGroup 6 0x7b40e64c238fe60b4260fc0a527412716725844d206d036606c89c4983712cc06c8a2682bb1f9c0ae49fba70a179411592cf13f51cbe9e5833686bb1f941ae460b99fe340c3978d9a886b46849e241bf886a182a0d9c1bf036607d2562d3c5158a4e8258bc6051a012b1691488e687cf2c5c59f83e7158902b6056814a804b00941d14475a02e11d47584c1984621f2a5f8cb8d1fe52fb62f285df206d2fa655b93850456177c1da4be18de6457a2bbcbe10aee15d463f4be197e215cc5f44bd1a05213ec81b4bb99c8613ec7254affa31227b21e5c01f05fa0f2c4b08afe974f004497e4b9da77a165a4fcc3370a2a27e44d94b7d8fd21fb42084a858caa2a125bcc37f01112b8e0dd8a6a955339242418dee94d3007c501c69d023921c6725900f089640da105c0a7128102d632f83c514062e52014c0b50a7e00a205ac029016a04a401480b5145e21c4105828f1441082e1fc820a931b399c24ad4691d690da61b48a68816b2aa406688710052007c5bc8b9d0d061a044b885370a7a2634267828f16fa2b8c63e8a69016a26ac24a4b9d90e22aa45ce8871236d2e763ff801f292a1b444c590da878f0f1c9bd8c1a971f006c9f444f7a77a3a0433d81990a060bec27b4aa990e20a3c0148aa9019a263429b880b099e2b8c5be919d262e10f44c18a21143e02d25bec28f0042288406d843e95c72ee470a498d90e20a3c0148aa917ba11848e6898c8e13292400d801d0e1102d64048ae3016a12525bccaa900512dce24c8020941312845044b6f96de1e423c5d2e90f163ffa593c4cf08792ab64cb8aa180f220ca527ce3501c63a7a4c6c0791011259e11887c890e321c44b38029045a26340908baa941b2f4407380eb1bd90b763ff82dc931b00a45178a3890e3259c2f5802914ea28bc43849718d7a47324b3c02912ce04840958baa92cf00a4517828710e32aa45104833992633441b28ca8905f483c5be47698b5e436450642cb905e382209bcb3323a900a609b80290ed23064014813710660a3c8a086c310161da416588710ede0d9e39b807906cd21c698b801f0bda1d5c5508b76906700a43b488331016259a419c0290ed204dc00f89708ed300a41478768897732945c08bf7197e32dc25d8cbc902f14945a747698596450455546739aa6260c2418d3e8b9f10f421f85c5270d0d8629a843e859704dc01484610042133c3619141051e28845bb8b1b10e24c5a0e3cc1f1a6a15c469d41379a2200a60148137050e18d48a08aac805300a409b82870c5618d42f386c10d92202c00f81c7175a01e4576847f260e19540d6858f0a82205c68341c78bce1b04364880b019a4d6c165866d1f36471c8fd81cb038e17345dd854117da0ccc1088b94826f04dc00f802910161b0431487590bce263209bc137005245042f386c11016258c5c7860523dd04de01491410d821b241b0813681bb0e84221801b01ba289c258436186c200a42f386c10d92202c06691fb0eb2341a1b0c02922820d8436086c9026d0d8691c80290d920b2e06691c7035904de568924b164d00a6405801f22820b2c31a86290c5e14d429d875916e62d9c362859f018600a409b94f880531d6400f8673149e2ee433f87690b9e1e0c1b080290ae620ca09bc01f026d2dce16586351c5601e45e542dd803e35a2165c2dd059645042a0821116e128e603c8a3896d308442a04b2b99f60d8c69c474786d60dc467342dd96560b745ce8747173a0114065859f01422f9a16ec28705ba1d1ca4242dd9016033416e927921462f82595c2cb2282185c2a0821100f232945768b81197a323c03a89e29627267c86d45538a42154a584c0e31c890b7626792390b3e43fc5f342cb96ce45045b4828705960b743a38aad80f21e94116884b17551d1e2cf8be485bb2d9c8a084cf096e185c3a3808b04222ab416e807500f232e465e8b0919690b765c082dd174d2ab65958b1306e22ab23a3c52f00f232e45768b81197a193465a42cb96ce45045b482870c5618c4362880b003e033402285910a5e082409880cb0036027404d80a10596074419487470a292dc603c87a496d31b1426792390b3e2b445b494d710292da691c90ff15562f9a2f8cbf7194a2e0465e85f1197d2d9e40590e280532de45b38b6916e600a45b84c218a1e2f3260cc01f0ea10f3e25883cf01ba110a60acb5306c62fca56acad5154914ae1e2852a95ab4ce45754abb95762fa405a8ad68b9f173c56a4c078cb243d24c6c769184e06b209bc2f3026e1bc40f781eb03e6263432f921685430a845e24b8f92c6435400f8657171e2f62572c79f15c9109e213940a96b302d43efc7df180e2d641b58c2280433f4c0108e2a9827029423643e383e60f8a608caeb15f20dc45524c0f814a07d2604cbf5016e2baa5f7ce0717092f9e5f38fd497db007c55087e91b0d2ece288850f06712e76a4289e907bf01147d843d787ae2ecc1ef8b9c97d707c40334be79fa211dc7e54be59faa3f442418e9697c3521488289e897bf1bcc2774bcda99e2eea5e2c33126460ce25dcc25704da38625d5c6a313492e96788822693d33f54a418fcc85bf27a416f8bb307b22e92495c04728cd2026404945e901b188c66f46dda2e2483c8a5415f86f2057c11443618dba0d84495452b8cbe1e3220bc52b1e190d6ea74835a8417082c40684169607)))) (q (q (ReplayFast.packedGroup 6 0x3e4c905831b07f637fc1f3807915bd0f9e297822580f2089462443e187b2007c2cf85a505160c6c2f78c1887b33d9c7808c6e86171f845488983004e067c5fd42df90e22a442808d3e857b0cdc53d8305105e453c98b424b952e184463b422597c62d945678c4b189e02dc3af41339a3e2f8a086c337068e0bdc5d5402f805e010ca2a831d15c64d9c7d8810d03e61344345932702ba2032017c133005e459c26841338b4a167c2d3817306160c7432b9283026605743e5878114aa0a7c00d88e70146117c0fa834b191504ce345802f8d861b2c0b9830b063a167c267802f0f96159c3bd8ab9278a04cc03c912b044a279c29d853517962f845668c4d18fa2e12112c31d224e05cc19083a3047e0a2a099c59f0d961f2c3bd8ab90efa1e042d386c325060a7c5ec8a55058a29bc125845f11cd00be26786c30b3e0c742d386cb02e60c8498b82df0b7a00bc1cb8381056214d429d8be1167214d421e853b224e4a0c5d3824d1bfe0af4112402f8d961b0c2cf84cf05be16f498b831d224e169c0b98321061600bc1d1813300f22f2c1ec83e70a810f669f8852f0e822f1c0a88ac529d214b48b6922909762fa4710889b1c7d04ce18e912702e60e8c18583d90a8204940998bab19ae0d344aa894103e90f6629783d9178d00be36586c30b3e133c16f85bd063a0c840b9830b06fa0a2ca7494d9005e0f841f3c1250266308a1f0c079224e0f8407dc4bb0e1e260c07189b51c8900be3619317099e5364a7493f10b3e169c36582c5250600bc2a087430fde082c2d38e6508bd00be16280fb224e14bc4c488e7026a4fa401783a5057a2fb425d802707ce3a1a16fd3f1262e0c740b9830b0d1a2a5c3299093184e0ac416f834d21a90b7e98b93f1152e1a3461391270e86205c297852105be0f86091812f1845089629a874517da0f84914914d0f1a317436d80271d0e21c41128b0b0f3a2cba1f0cba706c2009c5828577165d0f66a748541058a262494442df804e0b7c1ec83e1190301d456643e793060ed468980e319020f9a689c9b51c524ddc72e42af855e3e92686c01f1002259a684d0750972331a672cce51f71341601182fb27d10eb61d68cae9a07148c786452b8de214ac3f74cffa5e232ca2c1c19f1d65014e029858299fb1f9c3f587c899f7078c2214197888e065c8924559815215643f74b5f80862d7a678c021004e21c49b08d5287931fbc1e4842699df4e3c8594ceb843601940164941814e25043f7466f8cde3b22674c5ef0d1115662ac846c87870d946534103814e040c1e18d188bbb317461d45db8bb640dc2f090348bb7176c2ee903885fb424c17e4ce79faa3f5c3cc8fd099cb389c2268fbe99c7281c199480d9d7a12d23e9d4590fa6203215ece8713060af40134cd398f20c1c0e8818906fe0c1260cc68b264e306217ec2fd0bad20ae2f0882a953f062c8358a9f16b5333661790868ad339242b48e3e9977392471f847b1bdd32de06681c314d52ed60588bb4994708ec9254c4381621fba615c9eb170d021e6558c8d195a021c64e4ae3819a010c5714beb942615725e8d2ab24c2472259cd16929c20b3a578ca7b0e862ce2387caf1157a2b9c57d8af90e1e2a9240bc653102e309a5bcc049285a073c5f589c8869327941a490e888eb11d4810414f829e25c2073c0e71885053e4e3814e96eb265451e4b3b97a240ba513c8e71d9e425c51347618ec24ca2597cacd19e240ba056c0ad0a5913ae31784ea94231a04508425b843a30aa003c25b000d0b2e1658f46895b03f4256477587021dd2505c8012135279e00f8a0a93bb007c4f346a9855a27720dfc6a9037d2c3e0bd8b0e94bf0df45bc421f843e297a54bc21d165d117e29d845e8a3b04fc28e46e9a7c61ba239cc7e50e7126c610d8a968cb7196c4d844eb900a13aa10ac7ff0429006600c86d2951f1ee45ba4a1184362a3a4e3c21f1675023e2f48a10806300c404746958142271a12ec5ed04b91a4e349869512411c0e49f8702993732cc7b88ce0815b07bc0f980ac87c71af41f14c9982ba2852645c2d316ee07c48ae4b0996123aba643c9a103a532167b581f324e9039e07580e71be1229e10488a6878f0f1c9ce43e387c60d62393cca50e4e32ea63ecccd15e201cc71f4c7b81622dda63bc0b50fdd2dee5bd82d498e702c41674c0f8f761ec440b8d008acf20042c28566950b2a146078a2697730e24a544211847608425bec7f312c20b42588c7e516f92b365dc8e44957f05144c3c6bd130d0f668df8abf16220f64566455b8b8e156a257c4b1095e1aa42214c71a0ee34ba11ac0d9046a12c251dc8010462426a166c785059a07c451d41bd837a06c4888416f807e05bc0414c6d802a3cd25f6cbed1ea217747a649898a4614844c444b381b212ca635c72d02760cfa634c17b18d10896976822496631eac5984c69872e0222063c0c7168931963b694c28e5f14bc39749c5938a4092347d1670d1d317609380db01be10fa181c78506063162616d39f1a411a3e61694e90b761a3a62dc52f24a51ed63d587b5295d288e5118f6104e2384a62cc7f3059926ce12d82711c391cbe4d991b90e5d310e76080e31cb131062cf89968a9b16842a64c3ba2ce4e7c6974c3989e62f8419b41b383662e9a617c26504e23822616d16729d21e14a4e82cc985308ec1454c2583e2) (ReplayFast.packedGroup 6 0x2d4c9628bf50ffe02c44e885d117e60e2411d8f8d10ba1cec39f8ab90da218c44258a1f00fe263a179d15117e9083e39b923082c31b840798d56827b04f493540ad815a083c5fa8155016227440b0835f06e23054601823b0e6e201c95182f30fde321417a865f053e26a4261876f062e0a320b0c38317fa02b455e820f17ea04f4058926b108223ec1748c0118ba0584411924718063e245fc4161841e2fd455e838317fa0ba46008075040212dc2678bf901aa0582056c0ad041f2af43238c01041e300c1c18bfd121a2f8c850841d17e5083e323820f25362b2a1c1c3830a6a300a1c1c39918020e0c5fa83bb85d22af21c1c20f101e106c6008abd159610741c18bf28733202c1cc84cf0b3e191c0668bf701622fd4056837107764674a6c816f16790eee1b880cd17ee2af403a86170d92278c5f2837d17e50e6655e807510160e4c05886d70c2e0e645fa80ad13c62fcc3a0837d24610e66107841b1ee639021c9cabd098e2fda1c2c53717f90e062608abc86ff19545a442998c960a621b0ca1514e600aa1a6c0b116a90d2e39a8a5886931c8443f40538bfe014a185d023202211dc80f42eb8bd2283a158c7e711ed08963038bb6844700fc88141d98c6a18ac36386c9003e17b454b8ab90e461c140ec862b157218d42f686c91f361c8a0ecc01f0c5607640668225061a0a1417e807904462bb41e38a0c844b18d4112824b84ee0a0c0144225819a01e40ec8bb30a7a14bc23885f11971088e2878470838f0b145404197a74e1ecc3de93a50cae0874350841118ba34ba0c2c763011d05e632b817928ce004c9f488e30bde0c24012871d0d46007c27594cb191606b20bcc5ef274a09cc1408657213e53540f8802507764aca0b7c16f072e0df401281530d1620044f980b120163174607868f0a4a16ac15b8adb02f207b42b38c2c82df0e541c7839706fa00940a98279049e1a2c400816f02f331ec3c08c4282df27cc993874324961fb4993942128e61484297877900f234dc36c82cf02de4e9451885ed10c644947be8f6f10de065c82681791dd9054e5808025804a1b2457480250d920e5c538410d802a1322012c025021a00f44f789d513ed0436086801f004a05ec63684c30b4e167c4e581f1299a06348f441339686404a086c025299a492c268802502f602241cb859f0b4a007c361810d0d061a0459894cd16ee0fd46b7410d804a05ec04483972842297c00f810d063e0c94099410d899e00940bd80890d864fc426193a1071e0e5ca108c6d0b3e533452f8bab16ee00fc8dc8c5b09ea3104560810d00f233445c289eb192505263489261210900be4f785ed09a21a2c9938adb0f2a135425a4025804a17b41928323063e007c3b285a5005e0df409987110f560a2c50891630f2a13443448705102e34ba099c5a50bda052421286c30e464c5c09941498bda4ca450a932b026714bc578402f804a0c7c186802f224e31bc3618a11191500be012831f0b4a1d942f6830d224e1a2c21286c30e464c5c34682b1152e424c613834d16ed00960178025019a06744f780af096e0d7c2d285a70b3e31146b68bcf020e0f5418d830707fe1a2c98b86c3099e110498d813306fe0df41c0916901a601e45e58ccd188e2b3c25e91b282672ce4127813300f221c45488e8729d614048cf901482672fb403c887115223a1ca7590b1233e03cc7db4107819a167c2d38d6d0b4a31149ad89ef003e07440f889a1008a0cdc083837d068e2882083c305020e1f2c9f8410d838e34d468e86e31a5102b603c8132804b04343618025005e167c26794e90292093c1ca837d072e0e3c1398df7015a0f54a6c807901f62a444c18e8705be038c111886b1a7e26d44bb40fb95d62b9c57c89eb154902b626794e90d86167c36581d514f60cdc024807902a61504a6c801f01f61a0c3e5835d04961e2c05641538a5e1cbc33d89f88293009408684cf0d86167c2d386cb0d5e00bc1af801f044a0c6c1838df700922fb4323815313820d341a5931727e2309c3f785d70782073c0fa94d908020b144aa83490292134c03c8ad1076a2adc61782eb17c631440c28c5682a753a42cf82b100f233340a942b18a7614f41d14225805e009408684cf29d21b0c2cf85a70d96482c0ea82250bde519c0088013002a291461387ef0d1a159c3c0877b27d2316c4f68c4106150896a74834729b21cbc03c8ad1076a2adc132815385be3132086c025005e0f641be8397071e09cc08685a50d1627cc99387b318861d0c290852f188234da086c5a50b3e0cdc34584d102ba1f2c05a9166804b00bc1f08025072a0df41cb838f05160c6c184828b0d861b2c2cf81d5021a01e4645834127e2195440b80fa821b14bc1518c8b06824c5c61b40c7837e250a012c3e10d8600bc2d3859f099e0e4c063831b1bfe0434012853700f2313462e82de804b0c1c012875d056214d415b81530782073c112410d9bfe007c29d852f0a7a0e8c4e09317087a2de411240c787260f8436184cf0b3e1b2c017801f021a17bca33801107ce031c1cc8537070a343c98b93f1152e4352063c75d06c2309c063868c87330e8c1cc854087cf519c00a852f0546316c27b8b76821b00bc1f083930d861b2c6ff810d0a7a14dc61c8c4100f23132086c049066e04341d1875d18ee0b3a1c9c3e1099e169c1c8837b0726)) (q (ReplayFast.packedGroup 6 0x27f226ac5e9266d134e31f9175005113262f2803504ce08a2260c03f02e250e225ec0cd03cf079c34544b382da2d7a254c73715b9125e1b29262892701e464d44898a964e7a243c5eb050244e222fc2812211115613f91ca887742bc00240a9815229920cbc1c114122db203bc79f206501c64e28871049e288c10c843b29d2184c83b8bbf2382054434780710cae17bc2eb819702f24222038c871087601c404f804526b633aa038c871087653a424489c5177e01e42a4845520c2398482c8ecd00ee01c4468445580f209c430e86231cc6395c4ec8df4887726cc633443790061ffc63744179cca534a20ac5e90ec6143c1bf8bba87d74b6c1d3888111620faa1fecb5b004633e21f0d1951f9d0f263fe892516410f1600f87fd0c5a18cc4b343858fca292a1bfc7b70f5a533c5cd424b8e8613bc27441d18502092a06cd175011200a2017c1e70d46471c01780d90b4e20042c983ff03aa074490a81f1079245a216ac5e31749005600f8015003a4d6c4e441e781b2164c0f383ff03a90ac66ac8b2305d234720f3c593005e0ffc15881e701b2471c40085a703a248541e49166820f502c08342459dea3bc423b8eea83cf13448e3415d8e4205720c5c5a7007a29b2076c7c701da1df43bd89a8805f0ffc017410783ce073a017c0d9238e169c2c981d51aaa07440c59443005e1a045358045020e26c4012802883a701e41e2402fa38e134406c91c70b4e164c1ff81d103e207546aa85c303a600bc5358045020f041c19c42379a5e0b543568ac72381074e06c91c70b4e164c32a906b13e1036606c91c7048a195483585a70b2608dc98d81d2846f09142e189f301b2471c24e85c3048a0dfc06c91c7048a195483581310b4e164c0fa8d0320fa08dc0e9c3ff03a50db668181f4848b2004122836d0a1a0ffc87c436d81b220042c9907d06da071434a436da0fa03648e385a71002164c1ff81d3242a062c5ad42458b2653d211bd301038a1f3a0d8c289011103b653c87c681b3164c09483ff0262036407687cf02bb1c642a040ed825204c406c83ff238e164c0d885410e320db453c877d266503662c983ff01da057400f812f238e169c68b84d101b212d4293843715c6321a0aec7ed02ba2b6c15840ed8b1a0ffc8e385a70b26345c20a85c3036207941fe80ec83cb0d6c94440ed836214d41ff8593026204a440080ed0f9a079411b896283cb1f3415892150f9e2f9c00f9495070a2b42076c1b107fe007c8e3812901da200436186810d062c440f287ef07c20a820d8d1c70b260c9401294f481db0ffc0d8832d238e169c400859303a605743e5835d0f02109c07641b1808e0cb410c91c71002164c0d889a10f9e05743e5835d184e24ac19085ef04624ccc99082451a1e170c014843b2785105640085930a16143457f43e7a9b60b243f743e18a261eac20884850a810f6696e92130cf90f2e8828957039d0f163d2802085f72f1419882fb078a24ca1e0c41703e90eee3df8a92875f1ffc2f487ab0d021b045438b9a870b17a43f7899f13450e0e020828329310e063569091273e0b42181c4cf2145034618185ef14ea0b3406891870c124f8c31d87910d8e271c19940d1859a0c0c2f780d100260ebca3a900a86070b342f7802504e605e4a3a916729d2402c13984a8859b17bc16684e716ed0b362f7830300820e0418d830f07ea00a45cb82cc87030c0c1168041070200a420a8c6e870317bc184817907950c0e2f783030cae0e043518688870317bc181865728ce26940c88d05276e0d0207bc04528aa01142f7935b09ce308a076c04528660b44611893503da0ffc68b40ad815a2d4c1ec8bf7015a2d4c1e08bf9070203dc076838308a103b60568b5307822fe40768383885a0e12076c8cd12b6233c41a88c91296231c46f8abd07822fe406a83bb18020e0407b8493092e11543ea87dd0fb22ffc3238bf504060b8c0768be308f611e41f0840b07061e9c60243e1957a080c466895b119e22f41798bfb081a1d340ee83d50df6159c60243c1957a2fdc26380ad16a60eec600880b099e14dc07b80b10dae390433a924687772af41dd82e917e90eee0568b530d5e47ac56543938466492a07bc0f705e702b429e8b5281ef02b45a9838501ee30045fd839305e62af41dd8c03180a1bfc485895d11ba2fdc33580e3090d0eee056853f16a50bce07b8c01015a2d4c1dd82f281ef0e4c0348abd00ee2f8c1e08c0507ce03dc38a8c0281ef0f8407b8bf300d22fec40580ad16a62af403b8be307260f0460283e1016208341f394a917c205144e8839908be28d42cf84b306320cac90a91d68967202c2cf87c7133e2cea22fc0ad16a605141068069295204dc40580b10c2e112c36784cf0b3e2fdc1ad8d4f1306120c80440f797fa02b45a98abd00ee2f8c9628bf504060e4c4e980e101ee31745fc84cf248d0f9e056839516a50f86056853716a50f060568b530a6e02b45a983c107b314fc60143c197f602b45a98bfd258a2fd43c78abd0406274c37f839507822fe406a80f707122fca1e0c745015a2d4c405820d0162274426785c107822fcc1b284e51fc50f06a548121025603642598d2b0af647042a78df905ea1c221c4c389047621744258a1f00fe1fca1ccc6810d06261a1c1c35f0e2a300c0568b53258a2fd41c1861706ca27745f94383815a) (q (ReplayFast.packedGroup 6 0x280230ac32106363b9a309ce35055a38822f2caa91c89170624580268b6b10cc2da897c897f099c96b4009a5ae002425f4473a02e11dc239902e8b2703cc37093d288e711cc80b409581e61b8404a447388e6167c81044c79166131a2a9c8ab157d0be639d82f8816b1f8c05a42dd80ce0b72001c4830005139640084e48607202c18141918322278228ec51d255515462a9860c89d31ee45b741ab988206aa10ec21d14990dae00f8b7c81cb0dac07240b58fd602d21e6c01f0799000e161800289cb1dfc7fe44c78e6e260225dc6d700ce1b5225cc6d7004a1b42231c635072e1a72040c6a301022ce220dcabb015a2b4c56743d78f020fd423187ca87a7149462e43d1a5c60a421e7d4a105210ad632b821d0bce019c36086e9056a18243c08b76877739e489443b9840a27221ccc079155d0bce7a385df20410af619c885b24b90ade4008d010b550a864ef828e846b0cd41a792e883d717ac27240bb81761e92042c04101621b6404241df8c7e14fc04441d9807a3ec20e9c5e7179218dc58b932a8373019c012801f05164fc498b85ef068208b432a816f26b627bc11a8e7a825b07c483584ae81f7163c07d80dd00ce05ba063c01f018d03ee03381d90d8603ec3d987ab0f0204b414482d9054104b607d877b0f021eac3d98683003e08c43f481d90d861a0403381b904ea185402d89df0b2604b467141b981f61ecc00f86830d02076436187810f5608c448f81b900ce00a416c861319c604b40e940fb8e42077c00f87ff0d021a0c0ec86c30f960c9c07d82cc83bf076436187ff00ce0a44144916315724d0415141d98d021a0c0dc8067181906e600f89950e2e077a07dc7c50f660a8c53340dd805e0332033c0dd01f6019c2c880cc81f7019c06e81d126ce1e4c31a862b0bce1b04363801f077603ec2a089431a0e03349ad868d0e8206dc32b82bc81f7019c360943301ba019c07d81c303a24d9c31a862b0bce1b0436381b91a0e032c01e8bb929cd06e69b3879314f503ee066806781ba019c28881d10c6a18ac2f386c10d8e007c07d86f101fe2a5c55c8d0709ce06e418294b306222e720dcc74106a2047c2a040fb8c6a1b0436380dd00ce14441dd81d10c56179c00f80fb0bae2a5c55c81b903b20cc4a658b7683b3072417941b9a126279486640fb8c6a1b0436380dd00ce14441dd81d1056e03ec2a8854081f7007c31586c112864fc2033c1d10d821b1c0dc8a7b0372007c36386c90d82179c31580dd03a203ec03c86350bae2a5c55c81d91a0e449c19b83390d7e3dcca658395102e1d0c024852910a607ac0f481f11586019c0ca41eb8092007c1e882bd07ae00740f588a7288106e636386c10bce03740e8863527561f1461081b9066a532c16741b98d8e18d406e85e70d820adc364801f0c56175c32a80fb1a0e01e40dc8307188a4c1c1dc83990e850ee606e85e727560c1c91741f789722bba0dcc0dd0f8a1b24363801f056e18ac2f3863503a21b0461085d70caa06e417980fb00f22e7c18382f503ee4c1c1ccc5370f490bce86b8400837307a40dc82f30772215c1be841b08010bce0dc82f328960cd2179c1990b2e14bc4e7874e856f4d4c06e41eb80ea131c72040fb81ba074436086c700f203ec9a98a7a81f703740e886350c56179c36086c90d8e2a5c07d807903d61f14610861715da32f465f87f1056e0b5c19a8b8106fa25bc64742b785de0c1c9178cbd191e05245c08fcd23c21f5a0f5c01f09d22bb465e833706721afc1778395191e05245c040fb81ba18ac2f386c10d921b1c00f85d71a0e2bb432a8fdd079e14946a840dd8c6a18ac2f386c10d921b1c00f85c101ba15044a193710d9247ec06686c90d821b1c00f862b23f618d42e080dd0a82250c921847100f212ea073c5e709cd037636486c70b5607b40f4924323f6170431a86c10c2e14bc06e80fb07aa07dc1cc82b703d61c9459b80e700f20bca1ccc6c90d8e16ac8fd924303d214bc07d93f103ed0bce57c8aa50f422baa0fbc6350c56179c363801f0bae2ae41e98c2681f71b1c31585e70d82007c0fb94cf14764fc206ec01f0c6a17943f480dd01f64fc40fbc6c90d8e16ac0f6862b0bce26ba07dc3af1415037631580fb0a5e1b2436385ab03d2179c360801f0caa175c87980dc81f7179429786c90d8e16ac0f4924323f618d431585e701f60f4a0f5d3ef054503ee29785e501f61b2436086c70b5607b425887e903d215841ea872503d607dc92191fb0b8218d430b801f07320bcc03c87a5196232ac5bf864d194d0bce03c82f30f4a384465e856f19b503ee36486c70b5607a41ea81eb248647ec2e086350c56179c00f83d30732074403c80fa87a71fa49f893a707a61d0a2f2c01f0d8e1b043f785e70bc918761c7837d072a03ea2f8d1410f49179631584e68ba307cc1ac94e0837706ec06645c39fae3f4427d8fce87af0f5c47241bb803e06ec0d7899302460c5419380430b8625940588c228b8739943a988e9134904d663681348b27175c2c1c24312e115ee583805903610ebe2f683af0f690d862f3932b06c115dea058a5503990f9e05183e68a9f3174923452da05640e427f8ef48a4f1e9459e450d8b063bd227bc79b07d513ae1e48684878b0f1459444e98f7e143c54d93f1262e194457e931881bb037460d93c489cf194c6a644e584ee) (ReplayFast.packedGroup 6 0x956007800701a20e9c0dcc66d1f5105e602286e1006603cc41b894702361c1c0ce83e9251e3ea48d6817880e30344038800308aa025401890351d66354c22690230372167c17f41b98006003c0cf8031012a00cc00380f3042e03440dc861502363ea419d883b25f61c1480c8f8108420244026881880e3003c018879b01a20c8c2ed800700060c840388eb1033e0b0c1ec83eb04b2460432e8fa70912405a038c00f00621e6c06883230bb6001c04a8003063601c412a8e851d1e1aa41d3864b0d2a140438789371d5e53ec359859f05f909563cd819f05864e341ec83eb0a023e8c7d282551f3e096623d870884ab032422583de8193147c12a4071801e00c43cd8007000601c40cf82c30e1e0e948a580d100e2003c01880030586025412c80c904e61ad41388d1118a5096606883230bb6003c018879b00e20b0c12c8095009a097ca0e4387926e53ea12cc0030062003c003819f0e1e0e943708095006603cc18d832110ee21d441e8829127e224445881130e02516c1f681550e8a0cec20483a304e602b461291e9011a038c05e40c991761c247bc4071801e00c406883230bb6001c3708003012a085c190835f00e214044c68eaf09123aa421086490192248c49c80790d7d03262fc85fb1d4e122c73e40718f361b8401980f3042e05842c98707171a055c4a389491b5a36ac445893928b651b41d583dd00e23ab42448ea908421924a7d89210d621a4c2fb85fb272501c647586e1042e108c2c592d10a864e7c754864929f6248435886930bf61462035cb19229500c601880d1064640e2018c06b0eda17ac1408031001e0254068831b0646086431f9175174224f403882591f0501c651a859f0f9e2b94819406b80621154191807100d61ad481b406b80f20344035839711122bda035cd1115c100c604a832301c63ad402287170cda01140078003012a00cc00380f3042e115418d8323064201ac43889c51f56032480d84210dc60264441400f86460c6c7fc80950006001c07984550636003c057847308563fac013841f050217ac3b691751eea293c01882591f2e2b5c14b838688570c6c0018455001e034423980af06120c8421585c91fde111c0d0859f17e1111e22380af0b3e1b6c7f9447381a20c6c7fb400f863603447fb84550636003c9ea86130c961784239400f8bc2184c325845506360c8474f804508e6009c00780c91fd9003e18d8455004e3fd400386e10006025401980f3042e108404c86911eea09cc2e091c1001e3fc428b88f509fe4b42064c0a10932032425284688d23108404c885e88e7001c3708095042e0c6c14085eb0eda11cc8ba85f50c0e3dd47f5841f10c208e2309c31b1d3e19b47cb45c9812a0c6c2268feb090e3fd204ac455063638d438e8003000e115418d83230b92392c3cd86e101e6388430983a7012a450c3878e3f1bde067434845c98e3a000c22a831b06120c8c19086cf1c96178439185c91c8a1b6e0ea86da8e4706749478de48d9f11541918e4b0e3a115406880030cda37bc9c686cf1c851c7622a80d11c911b3e2448cbb0e1238fa31dc3a70e1d17263cd85e1000e1154068800306360c2472285010d52388422f863b0ad21b3a1ecc037033e0582003c4550612389c2e4871d000e0c241918fc30006117c1ec45c986360c247d943d980f21e6c01985e11d2617240cf938d01c60f643848fbb10563e3c7db84891f7908e602785ff04b208e238ec30901a23f0238bc2812219001e38b859f06120c6c7d987170612034422a83231f863efc38e831b1c4e3f047de84770b923edc31d8f8f00f21ad432594fb126e21ec43780071ed2112c5e1471d86123ef418483231f860c6c06887cf000614043ce8d5d0e3a14ec6b8471d8c4a31fc1be8395165a33dc0a48bc08e2f0c2422a8ce484ab141c5a8802304a91c3e7b6946c8e130b0c32480912242484c3ed470584e641da374c0eb15ed1b8e15683a701320a622d7c79b0dc21c1c4a38949111624e4a3683dd0b5d003e0798217112a003ca2d804f067641dc7f546db8a0215543cc81611f663a4c16180ac8d9f058437080330e0e392471f8e471292192449c89288d8f03d467746158dc2468a2aac037006637ba27bc98d033e227c7fc42078dfe2bea0e6c2070399111e2f08ff687bf40347ce84f71d4d0bf6755819f1fdd09fe0c48555175241aa0dcc19f006e03cc37083a72232046a0bcc6a9012a4062068c0d104fe51d2068c0250bde0c6c184821901a209cc0bc82fd016212ec3ff81b885fb0bf463d40d1804a0c6c0684179863605e2001c32100060f7c77a42fda2f64cac17e43df88aa0f7c19080251de6185477643df8eda0a04001832107be18fc3648ef487bf0c847b984871dda3ba42248dfa8007000c19083df1ccd000e19086c71de6000c77684471dd22c3c30ac44d1bf5000e19086c71de6185422a8dfb01c61ad4001859f1de11b1e19082810bd63dcc3b684871bf63ba431f86af22ea038c2148ed68cfb452c2818a8888e70a0491043df88be0f7c19183211dee185403c83090cfa11cc76f866d0dc21e6c2f08eeb1db223c41d386950e9624dc4a3939129f51afe35a94fa8cfb0c8c1908ef70c2a01e4184866d1db23b7c3cd85e10c9619f449b869590f6222c3708bda8d2301148d6466b8bc22a34383463b8cc22c64a054623883e))))) (q (q (q (ReplayFast.packedGroup 6 0xa763f7877f16b90a6600f83ae84ff178c8dd427381620b42138c7a516b22a9a137c6ab05a109b66588b7f195e1074646425f815a07f40fd8aea84b31b6404142578ffe1dfca1d425597422eea128c2ef013108665c4861f170d061e16d8186842f09d41664203a5562274481884923b6112c8e441cd85c62bea0cfd3bd0b2a48a40c3c0ad11fa33fa0bfd2090c4d05e63f482b882af07e47c2410582f204140ab8397020a05fc0a9888882ff01e4576817f191e04140ab86170c6a32f43238ca50ff225bc1ca8b8082ff067c0824161859e1ffc86f8bd9233904160588157020a083c082807902c22e040588157003e323c0c386350e2a53dc5169317096e052439a8cb900f22bb40ff86472976329465a836324a1052657e8a3c820b061c03c8cbd02ae073408289dd191d041603c8161170204ec65e872d228232941b887f90806073457681ff02ae52ec4448cb50b3a035403a8149020a1dc419f82ef02fe0f541d486fb193e45748bc83410661073603c816117022bb40ff861700ea07348a08ca4839b01e40b08b8102ae1fe41b889e32156323c1088cb88387421424682ef0df602620cfc37d02ad05e60c38157071e05e20c3d14102f105860ab8187033e0a1c11d823302c20a4431a8067258a01e464787d70a6e0c0c65c91a91969067e0ab818702c2067c0338c8300d201e46478b01297614dc25b8cb5197210b48ee8901119a11420cfc15702c228b40cf827d111106e61028a60833f061c0ab828902c218c43158617213e035c0f981f121aa28b403f807d258a007c03c8aed194a32f4a2a82030712216ca528c8f0bae3eb414e83d5175e0f1a0c3c16102ae07440c38275059a28b444441878a7e055c0b081d1051e08ec96280790fae0084a5d94e882c305840bcc0790e4d05868f581579486191c5684113841a21e2082c1ff05c90346a1d9163051d032624c85ce817b14fc0c34085849e02f4044817b04a2093c04280bd9bfe032413780bc819303246ff8e1b04ae02f2064cdff04da02f60018e1481330cdc0018332812f1b24685409580fa05f2046c6df09fe03d426e40718f8a53f2036c9731379014603e807f032900c613b9108801f003c3a38b9306ca2c92007cb2b17a5003603e807f0059001e28f933e800702640688051001e00c4001879d20e5000e028800d050200c40078003012a00cc00380f3042e03441908071012e117c0468eb320321084048807901c602f44128827102220ec036811281330144006809501a2408c22484872019025e7d483a70e1e0aac8848e8e811b00342f5828104324e7c055867b186a18243c1875a80e344242864051801a0a0402886af1e7d0146018800f000e0144156864b0d2a0e1a028c003000e025401885e1001e1e6c0198179001a185c37080f306be01c42438051033e0b0c9c682590e1e10141d58097009e02340aa8113106e20e441e8813111622bc49c894d28b60fb433b87010ff216cc322872d26fa166c2ce8432812f40248018489200d02360018031000e00343b6828106360234445945b06762c7a046c095009e107c0018031001e1e6c003870f074a00343b685e1050200cc0798217115a24dc1f686770812190c1d1833b2806224c40e808d053d014600683210646000c003800f006202542f0879b08be121c019817901e60d7c7578dad1b563a9c064804f033a058427c898d01323aa43248105022605640ab8051126e01e433b4051883e1b8407982171116204402889210c46516c04b88590bfa3ada082c5e10dc2085c41b888b0c46516c73e833b230d0326006845f001e00c43cd85e10bd6001c3708003012a00cc079821701a20c6c18483230642121c06484f90a0e0f640b087070b5e3ab475389470846013c47588110b16150c22b939f1d5103263cd85e10066167c0648161163a16ba064c79b09fe041424480c921ee165c618850302220f1c1c88bc0820b13dc24a901d05864a4424094628193122487b8cfd0b424e5468687810c12302c1e340718006001c04a8033001e00c40bc879b0bc2034418d83231f4a01c4742938d04b20f647d18f9f09f2152c04c85970b4233f41c283fc813300343b685eb05020c6c1848321144a309413f9399039a2a8c1d1407188be003600380310dc2003c0018095006601c404c85e10f3605e4064800d020a0584383819d128e4a3c44588eb1f4a51b41ee86b50cd6190c47890f5014250fc2a185a91f4500363cd85e10dc20ab41d3864b28da1a544478937128e20c433b87010532186400688a0820b04140ce80cd00e104160dc800300620254003800f013200cc0bc82551f4a041403c80ac820b06e4001803109fe3e8c27c8071008a04140f98cb6820b01c40e18a9d020a148c2c384f084ab1e6c156863a837319b403841798f36178428081a302c103260078031013201c40038003019251b444788310f3601e4387819d251e3e9c3258294819301c40078007074e19b47d3409981a20c8c2ed8071000e00c4370821700060c8481a825528da224c448817905fe14b404c81b901420324a1f900d0c8617e420f85b88373000c04a8033000e03cc10b80d12032108440e804d009e3e04245900c81330c8419180d10a5a00c400182ff012a39b406880c9203202640dc4179800600c4003807104aa51b444580d10646176c00781790129) (ReplayFast.packedGroup 6 0x16742cd804f04c610cc2d9827e8153012c6ea409789061762048cdbf0c9e372a025c06f1bae063413780a91b5a02446db859f1ba211e422d88d911ae234c43688c3122e223400f804b1b9e13ec26c404b85fe01bc1588dc91ba20b94025809685ff179c2f78dd31b7600e442a93e105fb371418e8dc2812f142c08084f500de0ac46e485d70f0619448e2809709820bae6e9844b1b4d012e2ce859b0bea10cc025804f2622369a172c59905ca369c260819d26c61602172c5bf0b9a171c037844b1ba61b241a68bbc8563040428592d50a3e171c2df85d5087a13c424f85a50ab509be0c68dca812306346e58dd70152063403780910a0206b62cf8dd0812306b46d6809100de16742cc826f10d2235c22d864f068611e46df864305ca3742137c06f1b5a06b4048859d0b3224fc13788d9068616dc9a680251b8509be48b826f1ba221b4158865705cb0b946e288551b7617bc0c542e5a75617bc49842b1910a36fc03c894484df166423c857c835b01bc0d682b11b6106b613781ad1bb20ac636485e726664c9c3ca8a7284df14046e98dd10bce1b240e983610eb24c9c3ca8b44835b02446e986c90b3a166437693330f1e190c48483430e8a1c0c46b418d80de19540c5938900f216742cc818d187633120c6c65503164e2405880790b360634345877f0b4a167c2b387ef035a09bc5798cd505d232ac1f8890684df02c43bf85a50fde167c290824ba562241a0d6c59d0b36330c2908434831b195403c859d0b36133c2cf85a715de330c630846b183e24bc0fa852f00be2e0c2918c811981062e05880790b3a166c344868d0d96007c0c5877f0822133c661418b8b3a16642678cc48283147c064411390da246a054c4bd00f201bc267931b1bae16742cc859b019a3314661858d0a5e14d46658cc10dfe3322040c07904c6089a02fc0a5015100c691c8ba1003e2eec2f4940106fd00ae32f867e802b291c0158031040a14dc2d280150b3e017c094853f0102073c0f88113153e1f42089c1290056167c0408205039e07c4a168031099e044c0dc8c6e8103081404081451666510c43e408180be00c4015853f0a6e169400a80df1a5e4e7c87a8c0704de0e6a018c141005613443518081002a16942cf81290a6e14fc29e820505a2427c0188145211e31e40c58865179e07520c5c0810056134435182050a7a14fc29b81290b3e169400a814105a2427c018814518f2423c8ce923914a900c626886a30c8e0f2c018802f0316467420b917517420634897899c8317134401786c9152631041b48d6d09722f3c0b4cb3d0209050601584d10102081429b85a50b3e04a429f801f10ba45a40a0897b1ada041a0a0c5bd0b9a195c32d8850810304a4015859f152a08140f881cf03e62ccc26885a50a7e062c8b081131ada0e5435184b907ee0202018d25f17be128c35184d0802b00ac2d2859f025214dc29e8205031e3454018814102d24e6459981ad002a18320d6c55d093a2faa0a0c02b0252167c68a8031094a14f40c785a50a6e062c9ad8a2f0c1a157c410827280631fac24d9062805704a4102802b02ce00c42c382fd1a2900c60158167040a0bf40a08a4718de0504017802b00fe04a403e868b003e0ee42d08167037207c429e85370a7e00c42e285cd020a205432c80a5049600b2018c68b182604b2015c10500620ac40a0853f035a00bc484802b00be205492384668063050429f81ad0a7a00bc175812905ca072c9cd8a2f067200c451c42e58562050429f81ad0a7a2ef429b84ef025200bc1759243132e34da158c53d035a050429f8bbd025208142c3818f24f21f8c2af836d273628ba0d6c05f2015050602f81412016202c29f802f036e48e40d690e2836f019c8714141901614fc1028a3305b650d48fd802f13ea06dc91c846d035a04b2031c74926264f8202fc2050a6e017c2d0802f0b0e167c8e08b7b00c504b640a810480c70b9421e8c75031a44c202fc537040a017c03181f109420b92031c53700be03242d281290a7a00bc102812d03ea0e740318141093e18342ae8d6d149104b602f85a50a6e00bc0c6818f025a10f48988c74825b04a40f7820500be169429b802f031a063c524805b02fa14f492f80c90a7e133c09685cd26ca265c17f940505610bfe017868b040a04a44b48cd305fd04b602f85a50a6e00bc0c6818f149210e424f84cf025207bc102853d24be032429f801f025a175c34289a30de2265c17f81d512d20fe415842ff82522db404c412d80be127c2d28537005e06340c78a4900b614fc2df912f10fa2d3a02fc05f025214dc10282ff02ce016c97a93c30b8a04b40e782fd807a29aa02fd1fb248604a429b853d040a05a402f81d5039e345417e81f124be0ac418f899680bf05a410285ab0fce04a429f853d005e0c24031805f036a0c84258906b0b9a4d9418d43218a7a0c2402f8537040a018c0da8169025214fc017843d0b8e0b8418dccd301310c2629b843f088617140968537087e05a410280df03e90ac629e82b085ff08142d587e3025214dc29e817d145e33b40a18ebd285a50bc2e285c7095e340c2af90f485fb1ca45428470845700eca53822a836f00f40db917c85532d8c69282a90a9106e600f807f00fa06e2172c063087d0b6e05984ba8587167c59e42b98cbe1212156cc9306c62e12155c9690209)) (q (ReplayFast.packedGroup 6 0x1a6a131c7630166098c1958ee484c701e43b1826304ce09ae4058bcc84cf00bc05642639fca06740d080cd1d3900c6287876300621edc2cf84ba834738d472281a31bf5094e7788ef50906399a11bc23709a1093600f8960844b03d411540018002207a0f0c7b90f5e1fba0ecc28926820a420b1c16307a1073e10281cf285a07c40dc8cec81db1ff407641c597ca04120cbc06714e1062e05193e8829718441268b8f0a09050699385e71a15044e273867e81cf085ca3a40c98bda119204fc55f03de33b404a807f14ad02460588c6f086e12e2046c509267d01be048808d00de007c3b18a0281231d94037408d8d8601bc2f684850ca62112037c06f13de1b2436180f70136009453c880505222d2c014406f923a1b0433f801f0c52039a01cc607164e1b1436685250fde147c0898665000e00e406480790c92027c7a5810512d201bc2f181d91c8a098c1138867127221a449f886b107a218c4758607003e0234054865f0d1d023681385e31d7a1abc81994fb1fe602448ea8ef10a2a0232089c665000e04144b486071d7a356c59940c9822600e204fc383090e07442f584d28073199400382ab0cca001c3038105013e3d1401c824f04c605d42b4409f8c2e420c0e8863c807300e43328007020a01e480a86071d7a1b14366801f0d5e178c037822705aa21a4321893f013e0784054901b1686404c28f8b26815317a4a6785d6813f0334048c1b5032d01be01a803b0ad24d3c12240398cca001c08290150c0e1e3c33885730af21e643cf901b03c21e440c283290626093c28985091e8a3edc775901301f242c200ec79915f601d45c540078d9a089424c801b074214940e240018072001c2f480010c0e1d8c03786372662167c36686c51baa374400f94cf0bae041423b8dcb0cb21494064400180023722003c0011b9201bc00e809100d202a401c859b0b3e374c6dd8dc31ba209ac04f8dcf0a12147c003848b09e60a346de925b1b820cf462f409f9ba602440548dbb04d6177c00e8dc30212374c04880a91b764c3443188eb013e0b92084c15b01ea13f496b401d812202a401c876500de374c6dd859f064a37446db801d1b9e0ac447a886d261900762cf80390dd6142428f8007028213bc00e810923560b842214091815200040c58da71b9236ec02d814b01224c440bd88d91b6e370c43682691ba502a613380a9057e369a054c0390652371403782530b3e37440d18dc3015201a40ad8079081602b48a4916f16fd0afe0c580451abd076604b81d884cf0c8c01c4253815236da0ecc1d9029502460c5814b0122076600a92728297016c583404b8096052c00f89728097253c995804a82970a643d58754809725cc2f494c30096175a04ec03504a6089a000c0011b9601bc04e82bf1baa167c6e8811388ee041204ec18b01360baa000c00100de027417580390a12061406e818a813b07640c540018002373a04dd443012f026c04e8a64800300e40008db70a26052a000c09701ea136c47a88ed107e22340898dbd0b3a166c1608dd304ce17e40aa800108650b0603780390bd21d8ca1182bf299645d46d38dd51b8609dc0ad8dbb0bc612fa133c1131b7a062c6e9844b1b4e318ca66857a812f13e40a58db709fa025c6e8414b83160b0404f88f511da23bc436888d11aa044c0488dbd04ce052c9a08da68297044c6de821b031601bc9b38043007216742cd804f089610cc6e985f50f2217a43b181850c6e150416e85a702960aea133c18b0b3a166c0b881730376369c6e18dbb009e099c01a84330b5a08a2160c2c100710b9601c8db705830c646e042bf80721d8c364829906c1071632c846a831736b404b8dd1038a01bc01c85ed012e37446d6810508f2372c32a818a856313f426d427f8bd21b343aa943b0c7909be2c3818f0412073a0e2cdd509060412054c32d0071027e37280f909c1012e3298754807300e40258dd7012e02a404f8dad1baa37442808db7037636ec0e2886309920afc17e41c5918206b46e5847708b106b60218fb0831b4d54002409f812e00e40258dd70b3236b46ea8dd10f32027c489818c813f00e46d68dd70096375404b8dd10f32166404f818da6aa15fa04fcdd70096375404b8dd1031a372c01c8dad0152246c48c886d129a06b40dd842f038a027a0d6cdd711d613646e7881300de012c6ea80971ba206346e580a91b6e06b40a08dc8835b16742cd804f0b6902a604b80390096375c6d68dd51ba2369c054818d03b2372a0c6c47725fd02a66d380971ba200e46d68dd70a0213ec6db8dcf2622130402b8055218d027e97c8dba8123028404f8090812f167c037403980de375c0548039031a373c26c88ef122a025c0d6418d831a372c01c80a90096375c2cd859f1ba21e6424185d9122e24ec9a28dbf273e13946ae84e31ac90636054847b0209044e2ce859b08a500e60d684f91bae13ec2808dcf0152120c6eb87990072012c2cd8dc91b6e147c9e384e51ac900e624187990aca02bc2ce85991b6e00e46dd818d0b02244c48b8813118224ec9a28dbf022611746e541138202044c6d384c102e202ac193808920d209d4117825b05a506360d283271b89044e027859d0b36112c2198dd30bfe36f40f586c50d9a154201cc4830f3200e416081131b4e4d1c462818c8227120c2cc84c1033a160408990ce831b) (q (ReplayFast.packedGroup 6 0x3f447948fd7187e1e6401d8e9505aa01de43485b7103501760db80c100fa00a400e81d10c6a038448f805d080e05b202ec0e100ce0744060911500fa00a40828635016601e400e810f036e18c4315824f003e1abc01d8e9510d224fc02e8077132e122c04f85732836112480f83350d9a042c12a409f836e265c0e886310c56093c35782d50c8648f419a4077803a1abc127807d036e01e4060806703a2445474a8869127e01740ad886b107a038400f8b13020a02bc08786310c5601dc9fa8009000a03d40759027203a40b43cc8d930b4e2f543c1809e80bb00ec02e40e180ce0744060911500fa00a40828635016602bc03c801d021e06dc318862b049e1abc27c8515021200ec74a8869127e01dc02ece4b00ba391203bce9510ce24e443488a3127e21ac41e803b02b64fd41d9800906ea0014078818101d20384000884d022e19a42bc80770351045e16a85b70c861c1c91e8fc2821306dc087851509f2019c0e8911500fa18c431a862b1e96382479c8f5108fa00cc0ad87991e8e164c3668f25054648f432c852106a20d4a060c0dd020a18d4059801d036e074403e863100ce2acc04e84f9018216c42f18e091e723ca47a4803302b603d408c883711d6137c2a18303220903060db81d101823f440478f28818318ac31a80b3003e030436680a90c8618c4559810500f200740db81d100fa1abc0848f4b1c123d24019815b01ea046441b883911d624e433b879f0ada3cdc9ba83131e49042631a8631156601e400e81b700fa093c01d8e95011e21ac7229027107a4cf2060c6310c6a2acc082801d036e074403e8067049e29f4060847d1e963914813815b022d03060db81d1203e023c7a3409d8c6a09aa047c01d049e01e474a886b107a00ec318863515660414059807d0c56007c357847d011e40747218fcf0d9a06140ad80a909f20014321815c811f041400e824f00f23a5443188eb007618d405981b700ce18ac00f86af09fa03d40478a7d0d9a02a4321815d2161023e07a84fd021e06dc03e824f021242c40d1856f06264dd4713405d8f3225f42db82d4803b017403c801c80bb06dc0e880671e963b4c7a781050182120c0d68e6e803b06dc0e8807d0c6218d4033862b003e202c181808f00ba047c01483251626445400e90311c9240e47c080b3013a21a449f831d1fee2d0c815850b0202095200ed1150052093c3578133270a089c431886710f624e400e867b12d2236a00ec253020a120c554801d1d69094e1578eae848b1e643cf8ff88267010c18e9115049e007c35780b3020a3ec4a098569006a089c4348867127e24e403b86430c92175c80a901b0de604ca03bc2d529f601da047c0670606202c0db807d0c6218d412786af1de237ec77a810505b600d42f18253048a001c11390ff1dd2218c32185cd10de08e416a8ed70f1e1e6404780bd1ded09be812900f0892392a131c3030d6d095e19a83f31729071601d81c484ab15443068cf9120a14842ab4207966a2bb457d85790ada02b41378af483df07140718a3710d224fc763879912fa16dc03c82d4838b28dc435883d10c623ac35285a90ae242da0cfc79b15f501f603e8635014101f604d819f0a6e18ac03386310d9a1b140cf807f00fa003c141817105ae0a1437883890672215c4af81c501de055403c801f0bae4b1431a81ef06a6067432c82a9020907be00f862b0c62175c31a874f06a620b420041c5803e1bc42eb802d172a05e4331419f898609f4033859f013630d4155410d860619ea047c6310c6a09f4a65808f0143202c16d408f805208ec357824f00ce18d431894cb011e01e4086859f020a17c47e88fd517ce178c050846b1dc2190c01d82d50f1e339c2b9857915660f820aec57905a904360ae86350c62532c033859f228204320aec59f011e09f431a86312996019c1558a2f0cf645a2047c635016601742cf803080bb019c31a86312996057402e8165096e4b1400f80150a7a023c5898079020a2f94056816d0aea446c05b904b040e2be20b6c079047620ca0b2c7290209023e31a808f06560b7202ec15d02ca05b4599801f0966430402e896a82bb18d40ae8043016630720aec6350c62532c033914110160b6c2cf810d820a2f9403c809784761e92018c80b0975003e0188f73012e2c34033800f0a26143ca1187630136075403c81c5015a0aac082805f052e14f41818c1108d202dc0cf8e9e81b3019c31585e90e5225a405986cd299e45c204bc03100ce003c28985090a1e3dcc3b18097228214f40e28b711ee6003c287803100ce14242898097284614f418184c306260d540f78a130555025e00f803d012e286c45f9111005a0c4c52840318ec617a40078f730a7a0362007d4231ee61d8c2f4800f26961e445d080d913ea043412a869f0c0a095c1c6817709d2437c182832f002a01040cd917c801f1d8c405800f051a2f32007c1b700ce0c0c79d94231ee61d8c16e831304c61b9c52982b102ba1484007803084c718ac00f87630bd21c4441641b79016167c0db41e5812e49ca018c03104c5003e3b186c9242a0c4c7b989b7005e508c42380cd056205740f28271001e022c88d87de856337e429b8352851b18d40594031803e262c3ff806700620a3416e40318f8600c2146c7630bd2268c19583ff019a2f943c781d1049e1abc94682670ed2) (ReplayFast.packedGroup 6 0x2c403c84cf020a167c29f8089179637bc72285e529b226d2047c06f096e01e405084f9011e32c46598c470dfe027c5bf8015020a033405685751812189482581851d61027e03c808f196202845758c4702aa01cc04f408f814201bc03c808f18ae02bc0598089020a15cc2cf8e44816701bc03c8015020a033420d80b2815f01e40478acf014201bc07180af16ca005408280cd016726ac05640af80f23252047c079015e2f2c04780a1015e027e044809f0dfe13e403784b7020a15cc312904b030a391a057c08f06de0b8c04f80791b6a1cac03c8015015a097c3128f2a8143028429e8398814301e43d1839900de31bc0508acf18aa2d94267852f1896193462740a180f22f2c3d18399011e189404f87f101422bac5bf93d9223d02863f8862500f20b8c552820121563dda04fc079039a32ca047c079187a0b8c658406f98de2d9c04f8c6f00de023c33c406fa62e027c0378c6e813f31bc00f80b1023a18bc3148113298902762228104811f1a0c15a917517421e12037d17f1601012687b8104803b33d4082401999922e0c1b88ca68017007400589dd06be1dcc5b88019003e0d7c00585bf0b9a171c6a140198032012401793168033002c024801f06be00643618149003a201404787370eae02742f78a97045a01bc1b58189135e07b45c8409d85220ce46368256811f0d7c005801d0092007c0478a3d0e661cc40ec85ef132626ba047c35f00160074196828904460a42024c00b003e0d7c1d8401d86be002c00f801d07620074402800b003e0d7c024869d011e2d0461386530cae52cc0a5408f803a002c1af8773011e0d9c51e408f801600741af8a6913620126044835f0051002e003801d000e02241af80290c12007c3ac808f0d46007c003808906be00a4304862f100a53e43c18759001600bc04e86f1138e14ac17b836b29220b4401c8baf061e012204ec00706be1d6400f80c3100a53e4317800b011200a4304802f11f21744168865f281650b49d3859f2921023e35183e529be19fc06192668017001c005801d9f262aaa005c00701120d7c014860900161a8c1f294df16061e1c33f80b5091d002e097800701120d7c014860902462554402862f003e00bc39b87870ec61a8c00e8c230fde02ac3c1852b066207249d3800b055501f64cd867e80cf34ac3d4405d87ea0f5c53f405582e2015402b81b280a7098495f402b805626a201dc7e70fda309c971403980de28b4019c805003e14ec066935b297e00e4314862f0d8a19fc3b18783006633e4611804318820e6201cc80500de4672019c01f0fd205e4213401d848e1dd2005c805003e1a8c8ce83bf05a1001e01c801d00fa002c2aa8079021e06dc0e8863100ce18ac127801f0d5e0414155803b162644540038aa9090600cc7378eb51d2a14040f7879910d227ec49f8116800f019c0e8803b003e06dc589800b020a1ca431a82ab000e00e403c801d00fa3d2c7228eaf20662c24804819f009e01ec0ad861d17c900ee00581b7020a18d401c807d049e1abc06c803b1d5e2c241768fa4807718ac31a80b3003e002c03381b7020a1ca436680a90c8600e400e807d0aaa01e40e8824f0d5e120c73785e305aa1e3c3cf808f063e3a7a01cc00b00f2007408781b703a201f403390311c923acc15580e30342099c019c10d040d002e03c801d036e0744033824f00163d3c8188033222a40e474a850110d620f40c6801d0016019c0db803303a2445481890390a023d3c12781c5205601e474a886310de00e4033807d1c92056c7ea827b1f02019c03e8e490c56098c11c900c8073019c03e8e49036e07447a78635016618c4315824f007205540ad85411faa147c13d900d04723e0201cc01f25ae03bc40582548067019c03e800b1c9207447a78635016601e400e824f00663f540ad803901ba027201cc4f90a12297407a902a8067007403381d100163d3c01d81b72062041431a80b300f2093c019830d09f214247e0948920564afc431886b11d620f49ba856f0235002e31a80b300ba027c0198509049e18ac03c809f0016007401d863501660174019830d09f2178c74a886b107a218c4458105036e18c400f86af00720c7c389811b0bae190c16a8579204e3ef47f986e527d500e61869488806706dc04e831f05b9002e04f805d04f6041431a80b300f2007408781b703a201f431880670c56093c00f86af1e96382479c8f0b08fa00cc7a386cd007202a4a678f430c86198478b82390852014c43b800b107a23cc03a80c122ee02bc08a85b10af20282060c01f1566142401792f304a902be7a5810f1e9245dc26f856f0229027e02e827b020a18d40598079003a043c0db81d100fa18c4033862b003e2c4c88a809f1e96101c7048f391ea23c2c23e80330f323d1c36680391e8602842e682a30de643d459f8f490a8601d436340a1803e1abc2eb86430cee430c11c409f836e18d4059801d021e18c4315809f132e202c27c801f26b6095204fc01d049e019c0e8911500f23a54431886f00ba09ec0db809f015e3dfc82681b700ce18d4a0d8039014102be082806703a2445400e824f0f3209142bc90b101e60c1c7e1409f803a093c03381d1222a01e474a8869127e00ec02e827b0d5e0b542db86490c961c1c80d82971f55017603c801d021e06dc0e88067049e1abc060911500ba)))) (q (q (ReplayFast.packedGroup 6 0xcc98880590362001c5ab401b8272006c099812e803705c492e801b065a00cc117805700b6015464c868b065a00cc141822f2682007c4008d0e80374d0402b801b027200fc0b881b118da04d42f38a3f06c2144c19891911415015e0b88223027200cc586800702e2021c144401b82e24974091805500ae006c09c802f003e05c41048959031e06bc345820900162a140b4413980663dcc0b5816e826704cc07386a3058e0b243f587ed003e00fc0b8803303624c4443985e7166e25cc02a8c9904b614ec545413382e2130a097c6d9262104b617a8354824b284454940d581aa1a2a090c0b10022269407f8c8a81ab04b401780110162035461192f3024a00cc639823b047e459c139812100f2041460f812f18ca05ba097d4490e321efc29340d5805e00cc05880110cae48d434489f325c61c7c4ee816f01aa1b6417d4121806602c4008801f02420e545148c23134a195c11e885b014e058a096c0b1002217bc0968121274a308a096c5ef274a021e00181bb010e04b40829307000604140dd82c2825b021c058892b0bde000c1968047003e1954096868d0caa00bc03e80fb0ffe0d742ac8a26825b1954058827318e61a1c8b38c2303e2035c11f807d046211bc080855e810f02c403c892b0bde0c54001832d003e021c32a812d18e61a1c917823f12221e92096c655016201e42f7801f000e2dd43d2835705b21a32043c1bb00f224ac2f7831500060cb4023801f010e002c003812d0d02424c0c389dd020a002c0dd807915aa01c474f4087837602c403c8003065a011c00f811304e631cc8b3823d245e308c5d781f101ae09dc11f80b70f4a04940808191015a0d8c53c8ca90ac61104656834b0ad6021a096c3e316ea1e92095c53913b5046e805859f0ce503164038bd6802f19840244011823605cc1af810b006601e400b80130022043c1be88b7072e02b40958617000e2d3408980b7017203148528156825700cc08d80b1008e00fc1458233025a00cc08d839706fa042c5a6812b016d04b640584b88257042c03c801700260044087885b116e044c12f80e4823700fc023803305220a1c30480070162010c00b8013023618cc084867f22ce249c4ff812c823700cc01f80470522001c0858287047602dc119861700f22d3405c89790256044a08cc7e906220d6208bc0df070100de58a8e6f006e3b4a08ac01f002650cc4e440b780f202dc573411380f21ddc5c3410d8b3e2f9a085c0af2281042605492670cfd03d63b380a90eb2109a070c397006502e63fc87f7195d02de64682e9192d02ce0038888815f0e3c01940858522001c3b185e929590156288805480e717ac30380b280e302dc05c80ac80771ec40388197000e00ea038c0852902085c03e807100e61eec3df828f16e253c40a3408580fa00bc0388073003e1eec3d8808501aa0a3c5b88715034e0f249d283d30caa08dc8054085a4ba14445d340738f8a1efc03980850bce17bc05780d4810b038404240af8986007c0d882410579021604280730f8a007c3dd87b10d4e02bc99088e0815f1af40a689730bae090c150408580e600bc3e2801f0f761ec43df86830d0203ec353893d130a238417c822d015d01ce03987c50f7e021407a810905120a441209311068d04262f380b281eb1eec3df84a91682179c2a9408580e617bc00f87bb010a053c070c657245d02162f786510aa501f63dd87b100fa02142f380e0810b167c2c7802f0f761ec49da846103c64bd4a3985a30a6e149415b8c270d4212ac3449471010901f63df807d15ba03d42cf8c1708c101f600f87b100761b0403e403b807619fa07ac59f2769012e0258bbd0e162b62078c0ad03423b82075c5c50b7a02ca074d13128750386a1d80b281bb041406cc0791a1103562f38b468187359c16940c193d20412059c63d000e18da057cecf09e60262054c7890cfd028603c86b90dd1027e13285df02fd02461488032811f181c03740858bde5202039c01f0b7617142c1406f89aa001c3c8403380664cbc042807300de0b9c019914100f20e44552408580e601bc1738033224e45041af86af00f204e43fb862107f20dec0568ae703f205545e588ca80df00cc8a0912700e61abc03c8c55010a315c0378089011e313437f831f0c7e1f4c5e58e60811f01e4037807318aa1fdc019914106be1abc5b28acf03fe315429787d3179642ac6274085860200ca039c079000200cc3238c52800300cc00083ef224e00ca000c03300f2000495080ac8003067406680010c8e00ca000c07900022e1c037d2a90065000603c8af703f632840c18033265e04e40aa837300e602240429245175a331c06a807919421014037800127cd021601980b124d20b44169914b2282449c2078c7109a101be09d837b192d00ce058801f18de01bc0198437010a023c91c809f0d92024204fc0a904fe18243c094d4812300bc267859f09ca033423382aa810b00cc21b8c6f003e02c436886810d06021410a82490d7a0582042c08f0066024403c880918de10dc05886d1020a0374017801f013e250c62e808522ca0082042cc5d00f2492c04280a0813f10dc05886d10d02037403c802f013e492c0b080850e7a183c050c6bb08363a6204fd07722c61e043d8890729ae2cf2047c033086e31bc00f80b100fa1b4425c8750806701bc637808f0066) (q (ReplayFast.packedGroup 6 0x224443180531dda004401189ad1f720bc480e40f1806603948118025059a0a22061c0070bd631cc06193a52045030e07282770cca03c414182770502001c7e680b101864a3c0dd84ed0276044a072c66520421b4c07240f1852e0122074c129039d012e5f2847f167a1954999804b011f2f9459e806f17ca023c267847e811f3f4474b81e7003601e4078406f80be4e82025cb3d08fe012c0148bbf0041012e5b984d0804703fc084821e801f1d8c025831f001e0ca42f480232959012e047806f0c06172c3b180eb0b8e1054074804b001e202c01286d48097012c087c0cd02c903a60378609020e49c2047c76300de00bc30185cb01d6171c20a814703aa050404784a5041243d46b684b501d2202c2d2804b01ba043a0a3c513005e0b820a0c06f0c06172c3b180eb0b8e10540f9906915c62a52007c06f0c12003a09dce4102b63bb2007c00f0051040e6d1824c804b00cc012800702a50096012868b005e03342f3816f00650096012868b10024e9408187bf0275040e345802f019a05044008103003e4c9c27387950fde00cc3ae81d302dd050634593a510021f14012813b8b5607b413941318efa1dec4d48a788243028c05584b481a7001c011409d800e012a011c1df04fa034c106816700fe027401181099592316204ec0d30a7e03ac13e809b00aa0272069c27d0136015426180d309a230d402440d384fa492a04ed24b09a2027202ac01f0bce1e540a0403180aa4c42000d2470002005e019801f101604ec0184001828e000480580330212005c16382c5003e034c0b3817700fe257c56492a50265034e06981472016042402c9311006609e49da80790002005c11d823f0262007c26187a5053e1c341a7410981a600cc090828881a700040a3900b275e0b3458e81048003402c00093af18e5000603c900b000205c40bd93b50ef2051c01b81550066093c09880870f2e28c41798869114604243a2853902be0ddc13982e901a62bbc50b8af28213021c9178a5b02121a5c29b80b705d236a4655410999220f0c664400182124ed400093b5006604c49178b708213402ca668c72800300cc1af922f026201e400080b715aa0ba408486971b5214d465541478136402a09ecab1257e3bca09dc46305b504c68a081218162402c0bd84c318da491c00f8089299a04cc167803d002e0274805817b0986022400f8c6d026600f40b7410f86160412084c07905d2329a07cc65f0415039635a80ae81a34b0c05940af80f2021e0008033010e035c5da408780660344116808719be0004019837d228232bc0578b8706e2080405c89dd042208ec30b8cd525c20a1a068c08719be0004019837d228232bc0578b8706e2007c55a8cd515ee2ed432680df198d02be019837d01622ed406b8a1f047601fc42589a6810f000401980b10716083a016c8e70022131a000c03300020e5c016802f015a02bc8938caf03fa2004000835f192e00cc66f87f9010e1e041ca8b87027615146678b610222477c07286fb1082212411987c9112e257409081c2810f00b401780af224e32bc5b58086815f0004019821307aa021e0008c9700660e5c1ca80031856337a016c001192e00cc0578caf072e0e540018cdf170e25fc0438209006600041ca8b87072e337c00180af195e00b464b80d1029227aa068d14d008635b2016c0010066084c000802d170e080467087f5010e1644667835f192e00cc05883970006337c39689b90dfe07744f5810f18d6254c1ea814900d2225c949908504660bbc145809920ca2f32043c087015f02bc0004087992e00040168b87006632bc1d68397000627ac66f402d872a00ca000cc97228232bc0168b87092e4504657802d170e021c0568c97000200cc29e85370a7e333c66a8c5d19be182ca4f86f5054a338440080f900660f545b587811886051c37383530e86034411f807f05120c5c1e640f9827e07f42069381117223fc44c851b01f213ec27f892c805b021c0569141195e325c00f815506c6042466781111dc2055c7f388e7174e0044767821f10863384016884f01fa13149db8cd916d61622084c0ad1f32450465781fd0a76337c65787f906c62bdc4b7864d04060e4c6634087a2822bdc6578c97002a2e1c1b18201005e33843fa82090162042466f813d199e16440988d6d1942052420685d3116a08cc4528c7319e60a4c043914b23a2197c2b08cd8827b45046578015170e0d8c100802f19c21fd437f807518d5042657b8c97002a2e1c8a08caf06c6007c0a58109046614d466a92ab113a212409e4109806602c41478c7305a6035c084414ba28232bc64b8015170e0d8c10080330162007c36c814b18e60b4c06b8109054200ca0a5c069170e325c119853517a2335207cc64109ae03e428e414988122dac650802f07b633820a3c7c900fa1f2a0a1c0cd08e104e62ca831f09c904d61898a068087010c571945503e609ca099c02d047a2692097c107291649c2083c0070065005e32b8016812b050c04a405380f2014a040c035010100fe0f8803e8003093c0004103803e3062043c1070aed01b63f4873880af1bbc1e0403f83d2040a00dc171003600fc0de925c807f05c402b803f0269015e285801b06220cac1938139003e05c40198057262201640d880070bce0d843ac862d0f662d1437c806c80af006c193813902e2) (ReplayFast.packedGroup 6 0x1e406681cb008607044f780b1010e045400a85ab2886032c089812f008a30a414580b704660e5c3338b4c812b134406c8004803f007c078408f803e04c2046c01f0265022600f80a88057007c0154083803e03b2028c01f00a1020600f819480ff007c55a4071803e1a62037c01f1a79019600f870c80c7007c12e405b803e1e0a02cc01f0325010600f8992807b007c118402980361d82011c089003a007c403800f0eca1d5c011800b005217b461384ea8053007404480230a6a47043b2800b18da02343ab859f005200f440384c309a20aac1258b5a80530074044808300b2008e00789d6803b010400e808300b602241418001003a508400593af24e1007601193af0052026c639924b042e167c00e402982f6002c04d80790052008c9668171275e021c6398217055614dc29e853f273e452c69b8b4d139a187c194865c805347ac011c17b00164b349d792710051005e33a91c10511004e00d84bc8017005c267800b020a202c29f801b00c6004c01e80231029018e00584cf020a059c405853f002a169c00d80cf102a017c011c46b174603ac368400b8016022400384c30b3e133c405801b0da215ec5d182aa8017022400384c30b3e133c8a0880b003e006c02093af25721b444c88ba30046002c93f881508c6022a014c1750001009e345801b820e006c25b80268037006c2678107004f00a4000401b8052006c01980070001006e01386c900521abc01280330036026c2cf824f00de01fc1448037020a023c1da8ab700ca01e42ef9141015a02048048eaf0bf201c4604809f00c60dc48258aa50bda109450880bc81032e3403c86c9076a1b2c36180290d5e15e42b780811d4e3a7c2fc809f0e8a186c0928a11019214244878cdc810311e40d08eea80ff039c013407d80960412013c029004a00cc003807d052210644c1802100f2167c03280ad1a7e06840d28a91064e009a03ec0290066001c805406d82b60684280843b146d0196074800a8053009403694e9005201b40328a7680db00cc00394ba80cb007c012868300fa1a84036802900ca270c50e406d80fa1a843ff8683003e009402d8033000e03ec0368a1d0ea234044e180c7099e26fa03ec7ff003e0094a7480291e76016c019809b0ea24c4422780fb00da2a64a13835b27862c343d887ab053a147c556816880f7093c019405380fa012a027c0bb0fbd01363fd80b9196100d608d810480472f9c082400d8a1626f4a788be0800b00d40198023001a09d472080e52046014c01a80050066008c006827501ca408c0128fcd00f2013411f823d047604ac56a404d800a00cc011800d04ea00d40729023004a3f3403c839f176201345524005800a013a029c0e301ee3aaa002c0330046003413a8e41000a00d40729023004a3f34058807923f21b5c5ee84190ffe3aac0718aeb1822296c20586391fdd013e01a902100f2021c027861f1699013e0198023001a09d4720803501ca408c2f780252042013c95a91e1064e1ef45178ad9265626ba027c079010e086430f807515f10136193813a801b003401a803301ca408c012801b0521003603c8005015a00d4072802301623bb4006804d009e04740898111000247042988d36809f01e481180251f9a025c019404d809a00d40729023004a5064153404d806a03948118025001a450401a80e5204600947e6802303da00cc03c823b0f4a14d40938000801b00d40729023004a40847e68f471dda09a443488a30046005c00685390002153c8c9400d80f2021c01a80e5204600947e690210c3e0554019824f169a10241bc4005806a039481180251f9a008c01980b100f20674950804d1046002c0aa8129040a3bb40068f4705e60014112822b203a03cc37b8fb8801b3f34019807904ea106472094a91d56038c52d4005806600d40729023004a3f34026800b0252081404a8eed02aa0674011821b049e01e41488f4705e601fc09e822504562684435901d01de20f4006800509f2456406b892e809b00bc01a80e50d16408a01ac033004609dc7a3827b1f9a09f4720804f000e01e411d804d248e00d40079025143200740e38eed0276254411a901c809f020426485e3204a0274811403581620b4406b81f303da3e8403d8023006609f4720804d200a013c20f82771e8e00d413d8fcd000e218c434893f001e4094029813b0022308c07781010dfa407475590dd05763fbc5a1901e80f7008c019827d1c820134802804f04f609dc7a380b102aa028c16881ed03e628bc7f4813700f63aaa051c023006608f413d8277043603c40aa8023006609f4720804d200a013c13b8f4704f6001c10d80b100f63aaca0585bd01ea0f3a026c023006608f413d8277043602c402681ed05a2028c078924522a903c614d885b0187003c1a740a3816201340f682d1004600cc11d823d04fa390413d8fcd00f2028c09d81c71d5645540719245253e2b52051c023006609ec0038053a282044a026ca2b016201341688023006608f413e827b1f9a001c10d81f500a649140ca83bd0022104c09d817d0225014e0118033047a4552026c023006608f406f9154804700cc12780b100f23dec07880c31e8e492c16782d303da07cc06d80a30046009400782852226390402680350a8e17fc8aa90048047492c00f8f471ef6093c7e682871e764014826887510de))) (q (ReplayFast.packedGroup 6 0x37bc7248dfb1c9600d4722400d89f2167c87b88870019002e008800b02f6002c0198079071e31a452f80690027021c04b80ab016e027c30f89e28017001c03d8053044200040138c33013600dc114886310f601a401980792282002c4ee87a50025002e03c8c6d0002009c40380170be60ce419a804100de0edc1d2864322ce0a54005805f1f41005e01180168083010419a40178a6a005c0194041937a201c0628b948063004419c402d8156025c05b89eb013d00460588007006600440208031005a4fbc4ba943302460232018c0310083042c05880070066011c008807900962774027823304b20a2a016c10b012e001c019801100f2003c00d804101b6035ca1c925d00e2010c047802d159a01d40978ad50b85006e058803304e60164169801b04660aac01e80892295013e01983970079012e02381d8805b0044473802d00fe1502023c32700060cb400e8079000245040238233006601dc13b89dd19e2012c01e404780060074019828f2496011a025c53518b9011e03980468063167c018804280930ab4054403fa5a629e467d403d810e02dc0558667012d00ee5028102806b120c028402f804e0006000859f000e00d401d803f0a8200040398035005e1f3c38f88010f9a00f4019800f047e06fa017c007006600d4253803b005e0094066807d020a01e401f8001005e02b45f789bb182100d601a802522821ecc3e080070092012c432804f0002169c0fa803f1002310c05882d300b2015c294806113323102027c3f50315012e0358000809300fc0474035806a0124a6680a5000201cc00a8055020901264008035063e2e64a0482d307ce31ca01ac007009600d401f802f07f6013c5b48048809f1c640418032809700bc08280cd009501260668aa10fbe02d404587a504e215d4337403580ba00d402483fb005e03340418079000e1e9403e40498e3202e4024880103ae3f4c055861f015d012640087af22c601740eb8719007e2a843d78001100200bc03986ad299e1fbc3a1853701161f7c02780bc806b017402487190f5e02e44008a63213a41dc017928100690126272805d0126012202ec03f000201740a881450a82470438c94b70f02241c039405d80ba0d6418988010f8e046401f84e51ffe08ec8a083590626265c1cc405d8e6e1d04003803f0a8101564b48499023500fe3908001100200fc43f852f0bba01ca01fc0250b1e0004400852f00e600fc2ee819900b901260398000801b263400284810a5900060828079010e00bc0068001022e033401283bb278a050c3e2803b013a11d430f80aa801b0034033802f019a0122006c02f021d000600088010b0a16ac272800f0e320d240f480550989000640085850b5607a43bf800d014e1c44031829903c60002053c4cd100216142d581ed0ace0fd48a5827280ab26fc28f8000801b133432a88010b0a16ac0f484c5014e1c6429a853b00aa13cc059800d066902f6066911a812b00042cf82de802f005c000406ba2ce01ca033c58500d611a406f8066803f007c04a40af803e02ba043c01f010d025e00f8096816f007c05b40bb803e124a050c01f0141027e00f809e8173007c54740b5803e10c2055c01f1699029600f948a811f007c69b4073803e1342035c0a500cf4e7c13940438086007c0038033002201e4023805502ca12b4035831d050e019c8b387970009019e28882c500cd01ae02480b10066004403580ff184602ac046406b803e0124007806b18e6522c1984047803e01540dd80470bd607ac8868327062a01cc3b387590c5a012463980b1188603e436e4073803e07ac03980490cfa31ca040c01f01b9019e0e485a300cd017e7ee81f715d9004e715801300a7034c019400b80161342009ce2b011e004c02980c10026014c019800128de005c02f8525020a153453e405380260414086805300160252029c49d00a6167c0254053810207940b381b90065004e082801300a6009a047c01d1c5501463cc850100a100ee07080330e321ff41e2808f0f9614fc01d401b80360872026c6af009900ee012803a8167006c67440a7804a04e204bc0070225024e83b8c3a80bb25b402e4081803a15ea03bc01b01a901665da803280a3178c8678077237900fe62e8906800f00cc1ca8007003600cc29f80b2800f00fc3479167000e025a01fc53f0066001c4ee820d0a6e14f462e80450dea08fc16280590102059c4af803f159201441598742810300cc003853718ba1bd410680b10522024c0908096807f14fc019800713ba02c400e895f00a200fc52a832f05ae07849b240658572019200fc0330162006c0684007a28201e401980070c2e02c405c8273176a0b4c14980b7046609f413b823d001e0164676801f22960cd41778235016a158c33f8339169a0f5439681db193a32b48e888a911320d1409f8490803f02e4019827301620b4c11e8277003d016600881291a56029c07e80590102066a05cc033150614fc01980b104fa0b3c06b828301d60a7c061803304fa0a0c08f40a9a65e32a2051c4f3280d027600d8a70812f1344000405580360152022c289003a0a3a01ccdef0902392200ac0cd0396009400a91fb007202cc01940158066033404b809d002a1f9c3008079036a072c02181c107aa4ab408a8b4d0226032c022837d016e27ac04fc26d15d502763b580978c02) (q (ReplayFast.packedGroup 4 0x1e4043803b0a760194014916700e639da004c9dd008a08cc004800b80f200f2004c005008a08f44038535007e0022002c045047e08f44ee801100f21e9401d853b0a6a012462e800b0e361214032805b05a2528c0f881f301ae001414883170a65002e04a801d001500561ea8250801b4a8c00a400580f2021c00e8ad509960124006859f00090026004801d004100260048f28802f0024165400d801245da005c00901460cd2004c03300220034110800b0012021419a400d80220034110807900120264007800b06fa0e3c1458233009d003603c83d506fa0e541cb838f044200b2004c033002e003413d924b061a002400d8607163628e200dc12f04f6492c1c78025001602041378853204600043cd80ba802f00cc110800b051608cc148838f185201e4027401582061cdc0158c84801b00cc00582210522003c1108031001300441898009002a01e4004800d002e180405880330c1208cc11d803d0c661d640448b450802072c0588233047600f404492e9026a265c04740178442002c048400d8442002c143803280130c1c017807b002e041400480790016007c05080050b3e450440a8055093a006a004c221222a005c7ea8ef51d66008c0ad80e3001a002200bc00b002e04142cf80391c81008e81c8fd51d6601b481840178016) (ReplayFast.packedGroup 3 0x21600cc00380010006001413d82851472492c06d812f22aa005a002c001000601e41be8397009e08cc6448012800300040028009012e02ac03c8087009a0044770800f0c2e03ac00580b70026027c39680bf02b20054708400b80b208ec91781f301ae04b414f4009800a000400780110c5a18cc3ac87670162310c02d85350a76023c5ef8a40800b01e4043800518221e94055809705d2328c1088cab20ae0062002c001001e004403c80870c5a18cc3ac87670162310c006805b15aa132c29a853b17be06ac0474001808a08cc4ee80050012002c0008045047e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36565 : (runProg 6 (evenMask 217) (s36565,get4 s36565 0) p36565).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h34 h36 h72 h86 h87 h88 h90 h98 h100 h102 h108 h112
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s36565 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 (R u112 Z3293 112) 127),Z7732,(R u1 Z3 1)⟩,⟨(R u15 Z764 15),Z4236,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1550 u86 86),(R Z5085 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2619,Z6749,Z2619,Z2619⟩⟩,⟨⟨(R Z188 u72 72),Z3522,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1011,Z4656,Z1011,Z1011⟩,⟨Z1940,Z5287,Z1940,Z1940⟩,⟨Z2781,Z6930,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z441 65),Z3721,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1274,(R Z4831 u72 72),Z1274,Z1274⟩,⟨Z2155,Z5644,Z2155,Z2155⟩,⟨(R Z2987 u26 26),Z7156,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z619 15),(R Z3976 u72 72),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u90 Z1424 90),(R (R Z4943 u86 86) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2372 u48 48),Z5827,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u127 Z3154 127),(R (R Z7360 u34 34) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3328,(R (R Z7751 u34 34) u98 98),(R u65 Z27 65)⟩,⟨Z864,(R Z4434 u102 102),Z864,Z864⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5145,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2665,(R (R Z6783 u34 34) u98 98),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z227 65),Z3582,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1077 24),(R Z4733 u72 72),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2010,(R Z5360 u86 86),Z2010,Z2010⟩,⟨(R u127 Z2840 127),Z6985,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u90 Z488 90),Z3765,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1328 90),(R Z4858 u72 72),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 Z2218 108),(R Z5720 u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u90 Z3010 90),Z7200,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z689,(R Z4032 u72 72),Z689,Z689⟩,⟨Z1440,Z4997,Z1440,Z1440⟩,⟨(R u112 (R u108 Z2492 108) 112),Z5867,(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨Z3198,(R (R Z7446 u34 34) u98 98),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3432,Z7779,(R u65 Z64 65)⟩,⟨Z951,(R Z4518 u102 102),Z951,Z951⟩,⟨(R Z1814 u100 100),Z5192,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2699 u100 100),(R (R Z6841 u34 34) u98 98),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z271,Z3642,Z271,Z271⟩,⟨Z1095,(R Z4757 u72 72),Z1095,Z1095⟩,⟨(R u36 Z2037 36),(R Z5390 u86 86),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2886,Z7018,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z539 79),Z3828,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1364,(R Z4889 u72 72),Z1364,Z1364⟩,⟨(R u108 (R Z2292 u100 100) 108),Z5741,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u127 Z3063 127),Z7247,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z711,Z4098,Z711,Z711⟩,⟨Z1483,(R Z5028 u102 102),Z1483,Z1483⟩,⟨(R u113 Z2528 113),(R (R Z6411 u34 34) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3221,(R (R Z7595 u34 34) u98 98),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3467,Z7852,(R u65 Z128 65)⟩,⟨(R u24 Z981 24),(R Z4598 u102 102),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1897,Z5244,Z1897,Z1897⟩,⟨(R u113 Z2745 113),Z6882,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3683,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1198 24),(R Z4781 u72 72),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2109,(R Z5416 u86 86),Z2109,Z2109⟩,⟨(R u49 Z2921 49),(R (R Z7108 u34 34) u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z590 u44 44),Z3866,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1399,Z4919,Z1399,Z1399⟩,⟨(R Z2345 u111 111),(R Z5804 u102 102),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u108 Z3109 108),Z7291,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z731 15),Z4160,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1510,Z5055,Z1510,Z1510⟩,⟨(R u49 Z2546 49),Z6701,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3247 63),Z7671,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3297 127),(R (R Z7737 u34 34) u98 98),(R u1 Z9 1)⟩,⟨(R u112 (R u79 Z788 79) 112),(R (R Z4278 u86 86) u102 102),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1606,Z5120,Z1606,Z1606⟩,⟨(R u113 Z2624 113),(R (R Z6754 u34 34) u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3547,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨(R Z1018 u88 88),Z4672,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1977,Z5310,Z1977,Z1977⟩,⟨(R (R Z2802 u86 86) u102 102),Z6939,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3735,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1316 90),(R Z4838 u72 72),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2165 108),Z5656,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z2991 u26 26),Z7177,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z3986 u72 72) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1428,(R Z4950 u86 86),Z1428,Z1428⟩,⟨Z2380,Z5836,Z2380,Z2380⟩,⟨(R u127 Z3165 127),Z7381,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,(R (R Z7756 u34 34) u98 98),(R u65 Z31 65)⟩,⟨(R Z888 u26 26),Z4444,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5158 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2678,Z6814,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z238 65),Z3593,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1083,(R Z4739 u72 72),Z1083,Z1083⟩,⟨Z2019,(R Z5366 u86 86),Z2019,Z2019⟩,⟨(R u127 Z2849 127),(R (R Z6993 u34 34) u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u90 Z497 90),Z3774,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1332 90),(R (R Z4873 u72 72) u102 102),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u108 Z2225 108),Z5725,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3023 63),(R (R Z7228 u34 34) u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z695,(R Z4048 u72 72),Z695,Z695⟩,⟨Z1453,Z5004,Z1453,Z1453⟩,⟨(R u112 (R u108 Z2499 108) 112),Z6019,(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,⟨Z3203,(R (R Z7451 u34 34) u98 98),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3437,Z7785,(R Z87 u98 98)⟩,⟨(R u87 Z961 87),Z4532,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u36 Z1825 36),(R (R Z5199 u86 86) u102 102),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2706 49),(R (R Z6846 u34 34) u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3653,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u87 Z1171 87),(R Z4763 u72 72),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2046,(R Z5395 u86 86),Z2046,Z2046⟩,⟨Z2897,Z7032,Z2897,Z2897⟩⟩,⟨⟨(R u79 Z550 79),Z3845,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1371,(R Z4895 u72 72),Z1371,Z1371⟩,⟨Z2319,Z5752,Z2319,Z2319⟩,⟨Z3086,(R (R Z7251 u34 34) u98 98),Z3086,Z3086⟩⟩,⟨⟨Z716,Z4112,Z716,Z716⟩,⟨Z1493,Z5033,Z1493,Z1493⟩,⟨(R u113 Z2532 113),(R (R Z6535 u34 34) u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3225,(R (R Z7643 u34 34) u98 98),Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z141,Z3493,Z141,Z141⟩,⟨Z985,(R Z4610 u102 102),Z985,Z985⟩,⟨(R Z1919 u102 102),Z5251,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2761,Z6902,Z2761,Z2761⟩⟩,⟨⟨(R u24 Z370 24),Z3694,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u24 Z1202 24),(R (R Z4787 u72 72) u86 86),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2116,Z5603,Z2116,Z2116⟩,⟨(R u113 Z2943 113),(R (R Z7128 u34 34) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u108 Z601 108),Z3875,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1403,Z4925,Z1403,Z1403⟩,⟨Z2354,(R Z5809 u102 102),Z2354,Z2354⟩,⟨Z3115,(R (R Z7322 u34 34) u98 98),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z742 79),Z4180,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1520,(R Z5064 u102 102),Z1520,Z1520⟩,⟨(R u113 Z2569 113),Z6716,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3253 127),Z7686,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,(R (R Z7741 u34 34) u98 98),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4296 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1645,(R Z5129 u102 102),Z1645,Z1645⟩,⟨(R u113 Z2635 113),Z6762,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3559,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1022 u88 88),Z4692,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z1998,(R Z5344 u86 86),Z1998,Z1998⟩,⟨Z2806,Z6945,Z2806,Z2806⟩⟩,⟨⟨Z472,Z3741,Z472,Z472⟩,⟨(R u90 Z1320 90),(R Z4848 u72 72),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u108 Z2175 108),(R Z5678 u102 102),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u90 Z2998 90),Z7187,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4008 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1432 90),Z4983,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u112 Z2387 112),Z5845,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3183,Z7423,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3395,(R (R Z7764 u34 34) u98 98),(R u1 Z36 1)⟩,⟨(R Z913 u86 86),Z4468,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u36 Z1772 36),(R Z5164 u102 102),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2686,Z6826,Z2686,Z2686⟩⟩,⟨⟨Z258,Z3602,Z258,Z258⟩,⟨(R u24 Z1087 24),(R Z4745 u72 72),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R Z2027 u111 111),(R Z5371 u86 86),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2870,(R (R Z6998 u34 34) u98 98),Z2870,Z2870⟩⟩,⟨⟨(R u90 Z504 90),Z3797,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1336 90),(R Z4877 u72 72),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u108 Z2271 108),Z5731,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3045 127),Z7235,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z703,(R Z4060 u86 86),Z703,Z703⟩,⟨Z1466,Z5010,Z1466,Z1466⟩,⟨(R u49 Z2511 49),Z6091,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3211,Z7486,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3454,Z7799,(R u1 Z101 1)⟩,⟨(R u24 Z971 24),Z4543,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R (R u36 (R Z1840 u34 34) 36) u44 44),(R Z5203 u86 86),(R (R u36 (R Z1840 u34 34) 36) u44 44),(R (R u36 (R Z1840 u34 34) 36) u44 44)⟩,⟨(R u113 Z2727 113),Z6852,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z3661,(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R Z4771 u72 72),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R Z5401 u86 86),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R Z2907 u88 88),Z7041,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z557 79),Z3854,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1382,(R Z4903 u72 72),Z1382,Z1382⟩,⟨Z2331,(R Z5794 u102 102),Z2331,Z2331⟩,⟨(R Z3096 u44 44),(R (R Z7256 u34 34) u98 98),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z720,(R Z4126 u86 86),Z720,Z720⟩,⟨(R Z1497 u95 95),Z5039,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2536 113),(R (R Z6555 u34 34) u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3229,(R (R Z7648 u34 34) u98 98),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3500,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R u24 Z989 24),(R Z4620 u102 102),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1926,Z5261,Z1926,Z1926⟩,⟨Z2770,Z6908,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z408 1),Z3703,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1259 u26 26),(R (R Z4792 u72 72) u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2131,(R Z5618 u102 102),Z2131,Z2131⟩,⟨(R u113 Z2953 113),(R (R Z7133 u34 34) u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u108 Z606 108),Z3880,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1413,Z4931,Z1413,Z1413⟩,⟨Z2358,(R Z5816 u102 102),Z2358,Z2358⟩,⟨Z3124,Z7341,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z748 79),Z4202,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1530,Z5072,Z1530,Z1530⟩,⟨(R u113 Z2576 113),Z6727,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3265 63),(R (R Z7691 u34 34) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3323,(R (R Z7746 u34 34) u98 98),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4304 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1656 u88 88) u95 95),Z5137,(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨Z2652,(R (R Z6769 u34 34) u98 98),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z213 1),Z3575,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1048,Z4708,Z1048,Z1048⟩,⟨Z2004,(R Z5350 u86 86),Z2004,Z2004⟩,⟨(R u63 Z2820 63),Z6973,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z483 u26 26),Z3747,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1324 90),(R Z4853 u72 72),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2211 u44 44),Z5707,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u90 Z3004 90),Z7193,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4022 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1436 90),Z4989,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5856,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3194,Z7441,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3415,(R (R Z7768 u34 34) u98 98),(R u1 Z41 1)⟩,⟨(R Z940 u23 23),Z4484,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1810,Z5176,Z1810,Z1810⟩,⟨Z2695,Z6835,Z2695,Z2695⟩⟩,⟨⟨Z263,Z3616,Z263,Z263⟩,⟨(R u24 Z1091 24),(R Z4750 u72 72),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u36 Z2031 36),(R (R Z5384 u86 86) u102 102),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u24 Z2875 24),Z7003,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u15 Z517 15),Z3813,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1340 90),(R Z4884 u72 72),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u108 Z2278 108),Z5736,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3056 127),Z7241,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z707,(R Z4086 u102 102),Z707,Z707⟩,⟨Z1479,(R Z5023 u102 102),Z1479,Z1479⟩,⟨(R u49 Z2524 49),Z6155,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3216,(R (R Z7590 u34 34) u98 98),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3460,Z7816,(R u65 Z117 65)⟩,⟨(R u24 Z976 24),(R Z4590 u102 102),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1892,Z5236,Z1892,Z1892⟩,⟨(R u113 Z2738 113),Z6865,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3670,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1194 24),(R Z4776 u72 72),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2104,(R Z5409 u86 86),Z2104,Z2104⟩,⟨(R Z2911 u88 88),(R (R Z7072 u34 34) u98 98),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z576,Z3861,Z576,Z576⟩,⟨(R Z1390 u95 95),Z4910,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2341,(R Z5799 u102 102),Z2341,Z2341⟩,⟨(R u108 Z3105 108),Z7275,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z726 15),Z4144,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1503,Z5044,Z1503,Z1503⟩,⟨Z2541,Z6619,Z2541,Z2541⟩,⟨(R u63 Z3238 63),Z7653,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3506,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1004,Z4640,Z1004,Z1004⟩,⟨Z1933,(R Z5278 u102 102),Z1933,Z1933⟩,⟨Z2776,Z6916,Z2776,Z2776⟩⟩,⟨⟨(R u1 Z426 1),Z3713,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1265 90),(R (R Z4797 u72 72) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2136,Z5626,Z2136,Z2136⟩,⟨Z2961,Z7139,Z2961,Z2961⟩⟩,⟨⟨(R u108 Z610 108),Z3884,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1420 u26 26),Z4936,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2368,Z5822,Z2368,Z2368⟩,⟨(R u63 Z3140 63),(R (R Z7354 u34 34) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4224,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u90 Z1538 90),(R Z5080 u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2597 49),Z6737,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3271 63),(R (R Z7696 u34 34) u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3294 127),(R (R Z7733 u34 34) u98 98),(R u1 Z4 1)⟩,⟨(R u15 Z766 15),Z4244,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5086 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2621 113),Z6751,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3524,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1012,Z4664,Z1012,Z1012⟩,⟨Z1944,Z5289,Z1944,Z1944⟩,⟨Z2790,Z6934,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z446 65),Z3722,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1280,(R Z4833 u72 72),Z1280,Z1280⟩,⟨(R (R Z2157 u34 34) u44 44),Z5650,(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R Z2988 u26 26),Z7170,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z621 15),(R Z3980 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1425,(R Z4944 u86 86),Z1425,Z1425⟩,⟨(R u112 Z2375 112),Z5830,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u127 Z3162 127),(R (R Z7361 u34 34) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3352,(R (R Z7752 u34 34) u98 98),(R u65 Z28 65)⟩,⟨(R Z885 u26 26),(R Z4436 u102 102),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5146,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u36 Z2666 36),Z6786,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3585,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1078 24),(R Z4734 u72 72),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2013,(R Z5362 u86 86),Z2013,Z2013⟩,⟨(R u127 (R u87 Z2841 87) 127),Z6988,(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩⟩,⟨⟨(R u90 Z491 90),Z3769,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1329 90),(R (R Z4869 u72 72) u102 102),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u108 Z2219 108),(R Z5722 u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3012,Z7201,Z3012,Z3012⟩⟩,⟨⟨Z690,(R Z4038 u72 72),Z690,Z690⟩,⟨Z1445,Z4999,Z1445,Z1445⟩,⟨(R u112 (R u108 Z2493 108) 112),Z5961,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨Z3199,(R (R Z7447 u34 34) u98 98),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3433,Z7780,(R u65 Z66 65)⟩,⟨Z952,(R Z4520 u102 102),Z952,Z952⟩,⟨(R Z1815 u100 100),(R Z5195 u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2700,(R (R Z6842 u34 34) u98 98),Z2700,Z2700⟩⟩,⟨⟨Z272,Z3644,Z272,Z272⟩,⟨Z1096,(R (R Z4759 u72 72) u102 102),Z1096,Z1096⟩,⟨Z2040,(R Z5391 u86 86),Z2040,Z2040⟩,⟨Z2888,Z7019,Z2888,Z2888⟩⟩,⟨⟨(R u79 Z543 79),Z3829,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1366,(R Z4891 u72 72),Z1366,Z1366⟩,⟨Z2295,Z5744,Z2295,Z2295⟩,⟨Z3068,(R (R Z7248 u34 34) u98 98),Z3068,Z3068⟩⟩,⟨⟨Z712,Z4100,Z712,Z712⟩,⟨Z1490,Z5029,Z1490,Z1490⟩,⟨(R u113 Z2529 113),(R (R Z6455 u34 34) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3222,(R (R Z7596 u34 34) u98 98),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3488,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z982 24),(R Z4600 u102 102),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1911,Z5245,Z1911,Z1911⟩,⟨Z2750,Z6883,Z2750,Z2750⟩⟩,⟨⟨(R u24 Z365 24),Z3684,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1199 24),(R Z4782 u72 72),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2110,(R Z5417 u86 86),Z2110,Z2110⟩,⟨(R u49 Z2930 49),Z7109,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z593,Z3868,Z593,Z593⟩,⟨Z1400,Z4920,Z1400,Z1400⟩,⟨(R Z2347 u111 111),(R Z5805 u102 102),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u108 Z3111 108),Z7292,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z734 15),Z4164,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1514,(R Z5057 u86 86),Z1514,Z1514⟩,⟨(R u49 Z2548 49),Z6703,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3248 127),Z7672,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 (R u112 Z3298 112) 127),(R (R Z7738 u34 34) u98 98),(R u1 Z12 1)⟩,⟨(R u79 Z790 79),(R (R Z4280 u86 86) u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u24 Z1617 24),Z5122,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2632 113),Z6757,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3553,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨(R Z1019 u88 88),Z4676,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z1978,Z5311,Z1978,Z1978⟩,⟨(R (R Z2803 u86 86) u102 102),Z6942,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z452 65),Z3737,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1317 90),(R (R Z4840 u72 72) u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2166 108),Z5660,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2992,(R (R Z7178 u34 34) u98 98),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z3988 u72 72) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1429,(R Z4951 u86 86),Z1429,Z1429⟩,⟨Z2381,Z5837,Z2381,Z2381⟩,⟨(R u127 Z3166 127),Z7395,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3380,(R (R Z7757 u34 34) u98 98),(R u65 Z32 65)⟩,⟨(R Z889 u26 26),Z4448,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1765,(R Z5159 u102 102),Z1765,Z1765⟩,⟨Z2680,(R (R Z6819 u34 34) u98 98),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z239 65),Z3595,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1084,(R Z4740 u72 72),Z1084,Z1084⟩,⟨Z2022,(R Z5367 u86 86),Z2022,Z2022⟩,⟨(R u127 (R u87 Z2850 87) 127),(R (R Z6994 u34 34) u98 98),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨(R u90 Z499 90),Z3789,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1333 90),(R (R Z4874 u72 72) u102 102),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2231,Z5726,Z2231,Z2231⟩,⟨(R u63 Z3024 63),Z7229,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z696,Z4052,Z696,Z696⟩,⟨Z1454,Z5005,Z1454,Z1454⟩,⟨(R u112 (R Z2504 u111 111) 112),(R (R Z6061 u34 34) u98 98),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3208,(R (R Z7452 u34 34) u98 98),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z88,Z3439,Z7792,Z88⟩,⟨(R u87 Z962 87),Z4536,(R u87 Z962 87),(R u87 Z962 87)⟩,⟨(R u36 Z1828 36),(R Z5200 u86 86),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2707 49),(R (R Z6847 u34 34) u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3654,(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R u87 Z1174 87),(R Z4765 u72 72),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u36 Z2049 36),(R Z5396 u86 86),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2899,Z7034,Z2899,Z2899⟩⟩,⟨⟨(R u79 Z551 79),Z3847,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1375,(R Z4896 u72 72),Z1375,Z1375⟩,⟨Z2326,(R Z5789 u102 102),Z2326,Z2326⟩,⟨(R Z3092 u44 44),(R (R Z7253 u34 34) u98 98),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z717,Z4116,Z717,Z717⟩,⟨(R Z1494 u95 95),Z5034,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2533 113),(R (R Z6539 u34 34) u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3226,(R (R Z7644 u34 34) u98 98),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3495,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z986,(R Z4612 u102 102),Z986,Z986⟩,⟨(R Z1920 u102 102),Z5255,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2767,Z6905,Z2767,Z2767⟩⟩,⟨⟨(R u24 Z372 24),Z3697,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 (R Z1204 u23 23) 24),(R (R Z4788 u72 72) u86 86),(R u24 (R Z1204 u23 23) 24),(R u24 (R Z1204 u23 23) 24)⟩,⟨Z2119,Z5605,Z2119,Z2119⟩,⟨(R u113 Z2946 113),(R (R Z7129 u34 34) u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z602,Z3876,Z602,Z602⟩,⟨Z1404,Z4926,Z1404,Z1404⟩,⟨Z2355,(R Z5810 u102 102),Z2355,Z2355⟩,⟨(R u108 Z3116 108),Z7332,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z743 79),Z4184,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1525 u26 26),Z5066,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2571 113),Z6719,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3254 127),(R (R Z7688 u34 34) u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,(R (R Z7742 u34 34) u98 98),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4301 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1653 u88 88) u95 95),Z5131,(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R u113 Z2636 113),Z6763,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3560,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1023,Z4698,Z1023,Z1023⟩,⟨Z1999,(R Z5345 u86 86),Z1999,Z1999⟩,⟨(R u63 Z2808 63),(R (R Z6961 u34 34) u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z480 u26 26),Z3742,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1321 90),(R (R Z4850 u72 72) u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 Z2178 108),Z5692,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u90 Z3001 90),Z7190,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4014 u72 72) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1433 90),Z4984,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u112 Z2390 112),Z5846,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3184,Z7427,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3397,(R (R Z7765 u34 34) u98 98),(R u1 Z37 1)⟩,⟨Z917,Z4472,Z917,Z917⟩,⟨Z1791,Z5166,Z1791,Z1791⟩,⟨Z2688,Z6827,Z2688,Z2688⟩⟩,⟨⟨Z259,Z3613,Z259,Z259⟩,⟨(R u24 Z1088 24),(R Z4746 u72 72),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z2028 u111 111),(R Z5372 u86 86),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2871,(R (R Z6999 u34 34) u98 98),Z2871,Z2871⟩⟩,⟨⟨(R u90 Z505 90),Z3799,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1337 90),(R Z4880 u72 72),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u108 Z2272 108),Z5732,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3049 127),Z7236,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z704,Z4072,Z704,Z704⟩,⟨Z1470,Z5011,Z1470,Z1470⟩,⟨(R u49 Z2514 49),Z6093,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3212,(R (R Z7578 u34 34) u98 98),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3455,Z7801,(R u1 Z104 1)⟩,⟨Z973,Z4544,Z973,Z973⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z5205 u86 86),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u113 Z2731 113),Z6859,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z300,Z3663,Z300,Z300⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R Z4772 u72 72),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2083,(R Z5402 u86 86),Z2083,Z2083⟩,⟨(R Z2908 u88 88),(R (R Z7043 u34 34) u98 98),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z562,Z3858,Z562,Z562⟩,⟨Z1387,(R Z4905 u86 86),Z1387,Z1387⟩,⟨Z2338,(R Z5795 u102 102),Z2338,Z2338⟩,⟨(R Z3097 u44 44),Z7258,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z721,(R Z4127 u86 86),Z721,Z721⟩,⟨(R Z1499 u95 95),Z5040,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2537 113),(R (R Z6559 u34 34) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3233 63),(R (R Z7649 u34 34) u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z158,Z3501,Z158,Z158⟩,⟨Z998,Z4624,Z998,Z998⟩,⟨Z1927,Z5265,Z1927,Z1927⟩,⟨Z2773,Z6910,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z414 1),Z3704,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1260 u26 26),(R (R Z4793 u72 72) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2133,(R Z5619 u102 102),Z2133,Z2133⟩,⟨(R u113 Z2955 113),(R (R Z7134 u34 34) u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u108 Z607 108),Z3881,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1414,Z4932,Z1414,Z1414⟩,⟨Z2365,Z5817,Z2365,Z2365⟩,⟨(R u63 Z3127 63),Z7342,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4204,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u90 Z1532 90),(R Z5075 u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2593 u98 98),Z6729,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨(R u63 Z3266 63),(R (R Z7693 u34 34) u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3324,(R (R Z7747 u34 34) u98 98),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4305 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1657 u88 88) u95 95),(R Z5139 u102 102),(R (R Z1657 u88 88) u95 95),(R (R Z1657 u88 88) u95 95)⟩,⟨(R u36 Z2661 36),Z6776,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3577,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1063 87),Z4724,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2006,(R Z5351 u86 86),Z2006,Z2006⟩,⟨(R u63 Z2823 63),Z6975,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z484 u26 26),Z3749,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1325 90),(R Z4854 u72 72),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R Z2212 u44 44),(R Z5717 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u90 Z3006 90),Z7195,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z669,(R Z4024 u72 72),Z669,Z669⟩,⟨Z1437,Z4990,Z1437,Z1437⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5860,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3195,Z7443,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3417,Z7770,(R u1 Z43 1)⟩,⟨(R u87 Z948 87),Z4496,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1811,Z5177,Z1811,Z1811⟩,⟨(R Z2696 u100 100),Z6836,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z267,Z3618,Z267,Z267⟩,⟨(R u24 Z1092 24),(R Z4751 u72 72),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2033,(R (R Z5387 u86 86) u102 102),Z2033,Z2033⟩,⟨(R u24 Z2877 24),Z7007,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u15 Z518 15),Z3814,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1341,(R Z4886 u72 72),Z1341,Z1341⟩,⟨(R u112 (R u108 Z2280 108) 112),Z5737,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨(R u127 Z3057 127),Z7244,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z708,(R Z4088 u102 102),Z708,Z708⟩,⟨Z1480,(R Z5024 u102 102),Z1480,Z1480⟩,⟨(R u113 Z2525 113),(R (R Z6195 u34 34) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3217,(R (R Z7591 u34 34) u98 98),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3462,Z7820,(R u65 Z118 65)⟩,⟨(R u24 Z977 24),(R Z4592 u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1893,(R Z5238 u102 102),Z1893,Z1893⟩,⟨(R u113 Z2739 113),Z6867,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3675,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R u24 Z1195 24),(R Z4777 u72 72),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2105,(R Z5410 u86 86),Z2105,Z2105⟩,⟨Z2912,Z7080,Z2912,Z2912⟩⟩,⟨⟨Z579,Z3862,Z579,Z579⟩,⟨(R Z1392 u95 95),(R Z4912 u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2342 u111 111),(R Z5800 u102 102),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3106,Z7276,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z727 15),Z4148,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1504,Z5048,Z1504,Z1504⟩,⟨(R u49 Z2542 49),Z6663,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3239 63),Z7657,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z162,Z3517,Z162,Z162⟩,⟨Z1005,Z4644,Z1005,Z1005⟩,⟨Z1934,(R Z5282 u102 102),Z1934,Z1934⟩,⟨Z2777,Z6921,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z434 65),Z3716,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1267 90),(R (R Z4798 u72 72) u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2142,Z5636,Z2142,Z2142⟩,⟨Z2965,Z7146,Z2965,Z2965⟩⟩,⟨⟨(R u108 Z611 108),Z3885,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u90 Z1421 90),(R Z4939 u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2369 u48 48),Z5823,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3151 127),(R (R Z7355 u34 34) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4228,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u90 Z1539 90),(R Z5081 u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2598 49),(R (R Z6738 u34 34) u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3273 63),Z7699,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3295 127),(R (R Z7734 u34 34) u98 98),(R u1 Z5 1)⟩,⟨(R u79 Z785 79),(R Z4270 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5087 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2622 113),Z6752,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3525,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1016,Z4666,Z1016,Z1016⟩,⟨(R Z1945 u34 34),Z5296,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R Z2800 u102 102),(R (R Z6936 u34 34) u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z447 65),Z3724,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1287,(R Z4835 u72 72),Z1287,Z1287⟩,⟨(R (R Z2162 u34 34) u44 44),(R Z5654 u102 102),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R Z2989 u26 26),Z7172,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z622 15),(R Z3982 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1426,(R Z4945 u86 86),Z1426,Z1426⟩,⟨(R u112 Z2377 112),Z5831,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 Z3163 127),Z7363,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3372,(R (R Z7753 u34 34) u98 98),(R u65 Z29 65)⟩,⟨(R Z886 u26 26),Z4440,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5147,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u36 Z2667 36),Z6791,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3589,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1079 24),(R (R Z4735 u72 72) u86 86),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2015,(R (R Z5364 u86 86) u102 102),Z2015,Z2015⟩,⟨(R u127 Z2846 127),Z6989,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u90 Z495 90),Z3771,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1330 90),(R (R Z4870 u72 72) u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u108 Z2223 108),(R Z5723 u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3018,(R (R Z7217 u34 34) u98 98),Z3018,Z3018⟩⟩,⟨⟨Z691,(R Z4040 u72 72),Z691,Z691⟩,⟨Z1447,Z5001,Z1447,Z1447⟩,⟨(R u112 (R u108 Z2497 108) 112),Z5963,(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨Z3200,(R (R Z7449 u34 34) u98 98),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3434,Z7783,(R u65 Z67 65)⟩,⟨Z953,Z4524,Z953,Z953⟩,⟨Z1817,(R Z5196 u86 86),Z1817,Z1817⟩,⟨(R u49 Z2701 49),(R (R Z6844 u34 34) u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z273,Z3649,Z273,Z273⟩,⟨(R u87 Z1167 87),(R Z4761 u72 72),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u36 Z2042 36),(R Z5392 u86 86),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2891,Z7020,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z544 79),Z3830,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1367,(R Z4892 u72 72),Z1367,Z1367⟩,⟨Z2300,Z5750,Z2300,Z2300⟩,⟨Z3071,(R (R Z7249 u34 34) u98 98),Z3071,Z3071⟩⟩,⟨⟨Z714,Z4104,Z714,Z714⟩,⟨Z1491,Z5030,Z1491,Z1491⟩,⟨(R u113 Z2530 113),(R (R Z6495 u34 34) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3223,Z7640,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3489,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z983 24),(R Z4602 u102 102),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1912,Z5246,Z1912,Z1912⟩,⟨Z2753,Z6884,Z2753,Z2753⟩⟩,⟨⟨Z366,Z3686,Z366,Z366⟩,⟨(R u24 Z1200 24),(R Z4783 u72 72),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2112,(R Z5599 u102 102),Z2112,Z2112⟩,⟨(R u49 Z2932 49),Z7116,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u108 Z595 108),Z3873,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1401,(R Z4921 u86 86),Z1401,Z1401⟩,⟨Z2348,(R Z5806 u102 102),Z2348,Z2348⟩,⟨(R u108 Z3113 108),Z7296,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z737 15),Z4168,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1515,Z5060,Z1515,Z1515⟩,⟨(R u49 Z2550 49),Z6713,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3249 127),Z7683,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u127 Z3299 127),(R (R Z7739 u34 34) u98 98),(R u1 Z14 1)⟩,⟨(R u112 (R u79 Z791 79) 112),(R Z4284 u86 86),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z1629,Z5125,Z1629,Z1629⟩,⟨(R u113 Z2633 113),Z6760,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z194,Z3555,Z194,Z194⟩,⟨Z1020,Z4684,Z1020,Z1020⟩,⟨Z1983,(R Z5341 u86 86),Z1983,Z1983⟩,⟨(R (R Z2804 u86 86) u102 102),Z6943,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z455,Z3738,Z455,Z455⟩,⟨(R u90 Z1318 90),(R Z4843 u72 72),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2172,Z5662,Z2172,Z2172⟩,⟨(R u90 Z2995 90),Z7185,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4000 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1430,Z4980,Z1430,Z1430⟩,⟨Z2384,Z5838,Z2384,Z2384⟩,⟨Z3175,Z7396,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3392,(R (R Z7758 u34 34) u98 98),(R u65 Z34 65)⟩,⟨(R u90 Z904 90),Z4452,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u36 Z1770 36),(R Z5162 u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2682,Z6820,Z2682,Z2682⟩⟩,⟨⟨Z244,Z3598,Z244,Z244⟩,⟨Z1085,(R (R Z4742 u72 72) u102 102),Z1085,Z1085⟩,⟨(R Z2024 u111 111),(R Z5368 u86 86),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u127 (R u87 Z2852 87) 127),(R (R Z6995 u34 34) u98 98),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨(R u90 Z501 90),Z3793,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1334 90),(R (R Z4875 u72 72) u102 102),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2241 u111 111),Z5727,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3025 63),Z7231,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z697,Z4056,Z697,Z697⟩,⟨Z1457,Z5007,Z1457,Z1457⟩,⟨(R u49 Z2509 49),(R (R Z6063 u34 34) u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3209,Z7454,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3451,Z7794,(R u1 Z91 1)⟩,⟨Z967,Z4541,Z967,Z967⟩,⟨(R u36 Z1837 36),(R Z5201 u86 86),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2717 49),Z6848,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3656,(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R Z4767 u72 72),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨(R Z2054 u48 48),(R Z5398 u86 86),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2902,Z7035,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z555 79),Z3848,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1376,(R Z4901 u72 72),Z1376,Z1376⟩,⟨Z2329,(R Z5790 u102 102),Z2329,Z2329⟩,⟨(R Z3094 u44 44),(R (R Z7254 u34 34) u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z718,Z4120,Z718,Z718⟩,⟨(R Z1495 u95 95),Z5035,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2534 113),(R (R Z6543 u34 34) u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3227,(R (R Z7645 u34 34) u98 98),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3496,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R u24 Z987 24),(R Z4614 u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z1922 u102 102),(R Z5259 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2768,Z6906,Z2768,Z2768⟩⟩,⟨⟨Z375,Z3699,Z375,Z375⟩,⟨(R u24 (R Z1205 u23 23) 24),(R (R (R Z4790 u72 72) u86 86) u102 102),(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨Z2121,Z5606,Z2121,Z2121⟩,⟨(R u113 Z2947 113),(R (R Z7130 u34 34) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u108 Z604 108),Z3878,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1411,(R Z4928 u102 102),Z1411,Z1411⟩,⟨Z2356,(R Z5814 u102 102),Z2356,Z2356⟩,⟨(R u108 Z3117 108),Z7336,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z744 79),Z4188,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1526 u26 26),Z5070,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2572 113),Z6720,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3257 127),(R (R Z7689 u34 34) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R (R Z7744 u34 34) u98 98),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4302 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1654 u88 88) u95 95),Z5135,(R (R Z1654 u88 88) u95 95),(R (R Z1654 u88 88) u95 95)⟩,⟨Z2645,Z6767,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z207 1),Z3561,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1045 u23 23),Z4700,(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨Z2001,(R Z5346 u86 86),Z2001,Z2001⟩,⟨(R u63 Z2811 63),Z6969,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z481,Z3745,Z481,Z481⟩,⟨(R u90 Z1322 90),(R Z4851 u72 72),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2187 u98 98),Z5693,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3002,Z7191,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4016 u72 72) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1434 90),Z4986,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2393,Z5854,Z2393,Z2393⟩,⟨Z3186,Z7432,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3399,(R (R Z7766 u34 34) u98 98),(R u1 Z38 1)⟩,⟨(R Z938 u23 23),(R Z4478 u102 102),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1808,Z5167,Z1808,Z1808⟩,⟨Z2691,(R (R Z6829 u34 34) u98 98),Z2691,Z2691⟩⟩,⟨⟨Z261,Z3614,Z261,Z261⟩,⟨(R u24 Z1089 24),(R Z4748 u72 72),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R Z2029 u111 111),(R (R Z5382 u86 86) u102 102),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u24 Z2872 24),(R (R Z7000 u34 34) u98 98),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z507,Z3800,Z507,Z507⟩,⟨(R u90 Z1338 90),(R Z4881 u72 72),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z5733,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R u127 Z3050 127),Z7237,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z705,Z4076,Z705,Z705⟩,⟨Z1471,(R Z5021 u102 102),Z1471,Z1471⟩,⟨(R u49 Z2515 49),Z6095,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3214,(R (R Z7588 u34 34) u98 98),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3456,Z7804,(R u65 Z115 65)⟩,⟨Z974,Z4548,Z974,Z974⟩,⟨Z1873,(R Z5206 u86 86),Z1873,Z1873⟩,⟨(R u113 Z2732 113),Z6860,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3665,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R u87 Z1181 87) u95 95),(R Z4773 u72 72),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2084,(R Z5405 u86 86),Z2084,Z2084⟩,⟨(R Z2909 u88 88),Z7051,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z565,Z3859,Z565,Z565⟩,⟨(R Z1388 u95 95),Z4908,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2339,(R Z5796 u102 102),Z2339,Z2339⟩,⟨Z3099,Z7263,Z3099,Z3099⟩⟩,⟨⟨Z722,(R Z4128 u86 86),Z722,Z722⟩,⟨Z1500,Z5041,Z1500,Z1500⟩,⟨(R u113 Z2538 113),(R (R Z6563 u34 34) u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3234 63),(R (R Z7650 u34 34) u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3503,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z999,Z4628,Z999,Z999⟩,⟨Z1928,Z5266,Z1928,Z1928⟩,⟨Z2774,Z6914,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z415 1),Z3706,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1262 90),(R (R Z4794 u72 72) u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2134,(R Z5623 u102 102),Z2134,Z2134⟩,⟨(R u113 Z2956 113),(R (R Z7135 u34 34) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z608,Z3882,Z608,Z608⟩,⟨(R Z1415 u26 26),Z4934,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2366,Z5818,Z2366,Z2366⟩,⟨(R u63 Z3128 63),(R (R Z7343 u34 34) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4212,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u90 Z1533 90),(R Z5077 u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2594,Z6730,Z2594,Z2594⟩,⟨(R u63 Z3268 63),(R (R Z7694 u34 34) u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,(R (R Z7748 u34 34) u98 98),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4312 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1659,Z5140,Z1659,Z1659⟩,⟨(R u36 Z2663 36),Z6778,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R u65 Z225 65),Z3578,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1064 87),Z4728,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2007,(R Z5352 u86 86),Z2007,Z2007⟩,⟨(R u127 Z2834 127),Z6980,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z485 u26 26),Z3756,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1326 90),(R Z4856 u72 72),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2214 u44 44),(R Z5718 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3008,Z7198,Z3008,Z3008⟩⟩,⟨⟨Z671,(R Z4026 u72 72),Z671,Z671⟩,⟨Z1438,Z4991,Z1438,Z1438⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5861,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3196,(R (R Z7444 u34 34) u98 98),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3418,Z7772,(R u65 Z62 65)⟩,⟨(R u87 Z949 87),Z4504,(R u87 Z949 87),(R u87 Z949 87)⟩,⟨(R Z1812 u100 100),Z5178,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2697 u100 100),(R (R Z6839 u34 34) u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z268,Z3619,Z268,Z268⟩,⟨Z1093,(R (R Z4752 u72 72) u86 86),Z1093,Z1093⟩,⟨Z2034,(R (R Z5388 u86 86) u102 102),Z2034,Z2034⟩,⟨(R u24 Z2878 24),Z7014,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u15 Z519 15),Z3817,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1343,(R Z4887 u72 72),Z1343,Z1343⟩,⟨(R u112 (R u108 Z2281 108) 112),Z5738,(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨(R u127 Z3061 127),Z7245,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z709,Z4092,Z709,Z709⟩,⟨Z1481,(R Z5026 u102 102),Z1481,Z1481⟩,⟨(R u113 Z2526 113),(R (R Z6255 u34 34) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3218,(R (R Z7593 u34 34) u98 98),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3463,Z7839,(R u65 Z126 65)⟩,⟨Z979,(R Z4594 u102 102),Z979,Z979⟩,⟨Z1894,Z5240,Z1894,Z1894⟩,⟨(R u113 Z2743 113),Z6870,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3677,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1196 24),(R Z4778 u72 72),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2107,(R Z5411 u86 86),Z2107,Z2107⟩,⟨(R u49 Z2917 49),Z7081,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z587 u44 44),Z3863,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1393 u95 95),Z4914,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2343 u111 111),(R Z5801 u102 102),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u108 Z3107 108),Z7288,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4154 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1508,Z5050,Z1508,Z1508⟩,⟨(R u49 Z2543 49),Z6691,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3241 63),Z7659,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z175,Z3519,Z175,Z175⟩,⟨Z1006,Z4648,Z1006,Z1006⟩,⟨Z1938,(R Z5283 u102 102),Z1938,Z1938⟩,⟨Z2778,(R (R Z6922 u34 34) u98 98),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z437 65),Z3718,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1268 90),(R Z4827 u72 72),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2143,Z5638,Z2143,Z2143⟩,⟨Z2966,Z7152,Z2966,Z2966⟩⟩,⟨⟨Z612,Z3886,Z612,Z612⟩,⟨(R u90 Z1422 90),(R Z4940 u86 86),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2370 u48 48),Z5825,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3152 127),(R (R Z7356 u34 34) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4230,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1542,(R Z5082 u86 86),Z1542,Z1542⟩,⟨(R u49 Z2608 49),Z6744,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3291 127),Z7728,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 (R u112 Z3296 112) 127),(R (R Z7735 u34 34) u98 98),(R u1 Z8 1)⟩,⟨(R u79 Z787 79),(R Z4272 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5116,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2623 113),Z6753,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3546,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1017 u88 88),Z4668,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R Z1950 u34 34),Z5297,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R Z2801 u86 86),Z6937,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z449 65),Z3733,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1315 90),(R Z4836 u72 72),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u108 Z2163 108),Z5655,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z2990 u26 26),Z7176,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z634 15),(R Z3984 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1427,(R Z4949 u86 86),Z1427,Z1427⟩,⟨(R u112 Z2378 112),Z5835,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3164 127),Z7380,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3376,(R (R Z7755 u34 34) u98 98),(R u65 Z30 65)⟩,⟨Z887,Z4442,Z887,Z887⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5157 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2669,(R (R Z6808 u34 34) u98 98),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z237 65),Z3591,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1080 24),(R Z4738 u72 72),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2016,(R Z5365 u86 86),Z2016,Z2016⟩,⟨(R u127 (R u87 Z2847 87) 127),(R (R Z6992 u34 34) u98 98),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨Z496,Z3773,Z496,Z496⟩,⟨(R u90 Z1331 90),(R (R Z4871 u72 72) u102 102),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u108 Z2224 108),(R Z5724 u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3019 63),Z7227,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z694,(R Z4044 u72 72),Z694,Z694⟩,⟨Z1452,(R Z5003 u102 102),Z1452,Z1452⟩,⟨(R u112 (R u108 Z2498 108) 112),(R (R Z5991 u34 34) u98 98),(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨Z3201,(R (R Z7450 u34 34) u98 98),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3436,Z7784,(R u65 Z69 65)⟩,⟨(R u87 Z960 87),Z4528,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R u36 Z1824 36),(R Z5197 u86 86),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2705 49),(R (R Z6845 u34 34) u98 98),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3652,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u87 Z1168 87),(R Z4762 u72 72),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R u36 Z2043 36),(R Z5394 u86 86),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2896,Z7025,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z545 79),Z3842,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1369,(R Z4893 u72 72),Z1369,Z1369⟩,⟨Z2318,Z5751,Z2318,Z2318⟩,⟨Z3075,(R (R Z7250 u34 34) u98 98),Z3075,Z3075⟩⟩,⟨⟨Z715,Z4110,Z715,Z715⟩,⟨Z1492,Z5031,Z1492,Z1492⟩,⟨(R u113 Z2531 113),Z6523,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3224,Z7641,Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z139,Z3491,Z139,Z139⟩,⟨Z984,(R Z4604 u102 102),Z984,Z984⟩,⟨(R Z1918 u102 102),Z5247,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2756,(R (R Z6891 u34 34) u98 98),Z2756,Z2756⟩⟩,⟨⟨(R u24 Z369 24),Z3690,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1201 24),(R (R Z4786 u72 72) u86 86),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2115,Z5601,Z2115,Z2115⟩,⟨(R u113 Z2940 113),(R (R Z7118 u34 34) u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u108 Z600 108),Z3874,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1402,Z4924,Z1402,Z1402⟩,⟨Z2353,(R Z5808 u102 102),Z2353,Z2353⟩,⟨(R u108 Z3114 108),Z7305,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z741 15),Z4172,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1516,Z5062,Z1516,Z1516⟩,⟨(R u113 Z2568 113),Z6714,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3250 127),Z7685,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R u112 Z3300 112) 127),(R (R Z7740 u34 34) u98 98),(R u1 Z18 1)⟩,⟨(R u112 (R u79 Z794 79) 112),(R Z4288 u86 86),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1644,Z5127,Z1644,Z1644⟩,⟨(R u113 Z2634 113),Z6761,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3557,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1021 u88 88),Z4688,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1996,(R (R Z5343 u86 86) u102 102),Z1996,Z1996⟩,⟨(R (R Z2805 u86 86) u102 102),Z6944,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z459,Z3739,Z459,Z459⟩,⟨(R u90 Z1319 90),(R Z4847 u72 72),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u108 Z2174 108),(R Z5674 u102 102),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2997,Z7186,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z648 79),(R Z4006 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1431 90),(R Z4982 u102 102),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u112 Z2386 112),Z5840,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3177,(R (R Z7413 u34 34) u98 98),Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z35,Z3394,(R (R Z7763 u34 34) u98 98),Z35⟩,⟨(R u90 Z905 90),Z4464,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u36 Z1771 36),(R Z5163 u102 102),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2684,Z6822,Z2684,Z2684⟩⟩,⟨⟨Z247,Z3601,Z247,Z247⟩,⟨Z1086,(R Z4744 u72 72),Z1086,Z1086⟩,⟨(R Z2025 u111 111),(R Z5370 u86 86),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2859,(R (R Z6997 u34 34) u98 98),Z2859,Z2859⟩⟩,⟨⟨(R u90 Z502 90),Z3794,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1335 90),(R Z4876 u72 72),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u112 (R u108 Z2269 108) 112),Z5729,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨(R u63 Z3037 63),Z7234,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z702,(R Z4058 u86 86),Z702,Z702⟩,⟨Z1465,Z5009,Z1465,Z1465⟩,⟨(R u49 Z2510 49),Z6087,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3210,Z7471,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3452,Z7797,(R u1 Z92 1)⟩,⟨Z970,Z4542,Z970,Z970⟩,⟨(R (R u36 (R Z1839 u34 34) 36) u44 44),(R Z5202 u86 86),(R (R u36 (R Z1839 u34 34) 36) u44 44),(R (R u36 (R Z1839 u34 34) 36) u44 44)⟩,⟨(R u49 Z2719 49),Z6850,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3660,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R Z4768 u72 72) u86 86),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨(R u112 Z2064 112),(R Z5400 u86 86),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2906,Z7038,Z2906,Z2906⟩⟩,⟨⟨(R u79 Z556 79),Z3849,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1381,(R Z4902 u72 72),Z1381,Z1381⟩,⟨Z2330,(R Z5791 u102 102),Z2330,Z2330⟩,⟨(R Z3095 u44 44),(R (R Z7255 u34 34) u98 98),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z719,Z4124,Z719,Z719⟩,⟨(R Z1496 u95 95),Z5037,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2535 113),(R (R Z6547 u34 34) u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3228,(R (R Z7646 u34 34) u98 98),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3498,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u24 Z988 24),(R Z4616 u102 102),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1923,Z5260,Z1923,Z1923⟩,⟨Z2769,(R (R Z6907 u34 34) u98 98),Z2769,Z2769⟩⟩,⟨⟨Z406,Z3701,Z406,Z406⟩,⟨Z1235,(R (R Z4791 u72 72) u86 86),Z1235,Z1235⟩,⟨Z2130,Z5607,Z2130,Z2130⟩,⟨(R u113 Z2952 113),(R (R Z7131 u34 34) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z605,Z3879,Z605,Z605⟩,⟨Z1412,Z4930,Z1412,Z1412⟩,⟨Z2357,(R Z5815 u102 102),Z2357,Z2357⟩,⟨Z3119,Z7340,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z747 79),(R Z4192 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u90 Z1527 90),Z5071,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2574 113),(R (R Z6721 u34 34) u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),(R (R Z7690 u34 34) u98 98),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,(R (R Z7745 u34 34) u98 98),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4303 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1655 u95 95),Z5136,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2647,Z6768,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z212 1),Z3572,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1046 u23 23),Z4704,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2002,(R Z5349 u86 86),Z2002,Z2002⟩,⟨(R u63 Z2814 63),(R (R Z6972 u34 34) u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z482 u26 26),Z3746,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1323 90),(R Z4852 u72 72),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2189,Z5699,Z2189,Z2189⟩,⟨Z3003,(R (R Z7192 u34 34) u98 98),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z659 79),(R Z4020 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1435 90),Z4988,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R Z2399 u102 102),Z5855,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3190,(R (R Z7434 u34 34) u98 98),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3412,(R (R Z7767 u34 34) u98 98),(R u1 Z40 1)⟩,⟨(R Z939 u23 23),(R Z4480 u102 102),(R Z939 u23 23),(R Z939 u23 23)⟩,⟨Z1809,Z5169,Z1809,Z1809⟩,⟨(R Z2694 u100 100),Z6832,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z262,Z3615,Z262,Z262⟩,⟨(R u24 Z1090 24),(R Z4749 u72 72),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2030,(R (R Z5383 u86 86) u102 102),Z2030,Z2030⟩,⟨(R u24 Z2874 24),Z7002,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z512,Z3810,Z512,Z512⟩,⟨(R u90 Z1339 90),(R Z4883 u72 72),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u112 (R u108 Z2275 108) 112),Z5735,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨(R u127 Z3051 127),(R (R Z7238 u34 34) u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z706,Z4080,Z706,Z706⟩,⟨Z1478,(R Z5022 u102 102),Z1478,Z1478⟩,⟨(R u49 Z2518 49),(R (R Z6131 u34 34) u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3215,(R (R Z7589 u34 34) u98 98),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3458,Z7813,(R u65 Z116 65)⟩,⟨(R u24 Z975 24),Z4552,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1880,(R Z5207 u86 86),Z1880,Z1880⟩,⟨(R u113 Z2733 113),Z6862,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3666,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u24 Z1193 24),(R (R Z4775 u72 72) u102 102),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2090,(R Z5406 u86 86),Z2090,Z2090⟩,⟨(R Z2910 u88 88),(R (R Z7058 u34 34) u98 98),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z567,Z3860,Z567,Z567⟩,⟨(R Z1389 u95 95),Z4909,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2340,(R Z5797 u102 102),Z2340,Z2340⟩,⟨(R u108 Z3100 108),Z7264,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z723,Z4140,Z723,Z723⟩,⟨Z1502,Z5042,Z1502,Z1502⟩,⟨(R u113 Z2540 113),(R (R Z6567 u34 34) u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3235 63),(R (R Z7651 u34 34) u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3505,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1000,Z4632,Z1000,Z1000⟩,⟨Z1932,Z5267,Z1932,Z1932⟩,⟨Z2775,Z6915,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z423 1),Z3708,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1264 90),(R (R Z4796 u72 72) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2135,(R Z5624 u102 102),Z2135,Z2135⟩,⟨(R u113 Z2958 113),(R (R Z7136 u34 34) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u108 Z609 108),Z3883,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1418 u26 26),Z4935,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2367,Z5821,Z2367,Z2367⟩,⟨(R u63 Z3136 63),Z7350,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z758,Z4222,Z758,Z758⟩,⟨Z1536,(R (R Z5079 u86 86) u102 102),Z1536,Z1536⟩,⟨(R u49 Z2596 49),Z6731,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3269 63),(R (R Z7695 u34 34) u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3327,(R (R Z7750 u34 34) u98 98),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4428,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5141,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u36 Z2664 36),Z6782,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3579,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1074 u86 86),Z4732,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2009,(R (R Z5354 u86 86) u102 102),Z2009,Z2009⟩,⟨(R u127 Z2837 127),(R (R Z6982 u34 34) u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z486,Z3763,Z486,Z486⟩,⟨(R u90 Z1327 90),(R Z4857 u72 72),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u108 Z2217 108),(R Z5719 u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u90 Z3009 90),Z7199,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z688,(R Z4028 u72 72),Z688,Z688⟩,⟨Z1439,(R Z4993 u102 102),Z1439,Z1439⟩,⟨(R u112 (R u108 Z2491 108) 112),Z5866,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,⟨Z3197,(R (R Z7445 u34 34) u98 98),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3420,Z7776,(R u65 Z63 65)⟩,⟨(R u87 Z950 87),Z4512,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R Z1813 u100 100),Z5184,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2698 u100 100),(R (R Z6840 u34 34) u98 98),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z270,Z3620,Z270,Z270⟩,⟨Z1094,(R Z4756 u72 72),Z1094,Z1094⟩,⟨(R u36 Z2036 36),(R (R Z5389 u86 86) u102 102),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2880,Z7016,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z531 15),Z3823,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1356,(R Z4888 u72 72),Z1356,Z1356⟩,⟨(R u112 (R u108 Z2287 108) 112),Z5740,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨(R u127 Z3062 127),Z7246,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z710,Z4094,Z710,Z710⟩,⟨Z1482,(R Z5027 u102 102),Z1482,Z1482⟩,⟨(R u113 Z2527 113),(R (R Z6311 u34 34) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3220,(R (R Z7594 u34 34) u98 98),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,Z7851,(R u65 Z127 65)⟩,⟨Z980,(R Z4596 u102 102),Z980,Z980⟩,⟨Z1896,Z5241,Z1896,Z1896⟩,⟨(R u113 Z2744 113),Z6871,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z3680,(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨(R u24 Z1197 24),(R Z4779 u72 72),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2108,(R Z5415 u86 86),Z2108,Z2108⟩,⟨(R u49 Z2920 49),(R (R Z7097 u34 34) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z588 u44 44),Z3864,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1394,Z4918,Z1394,Z1394⟩,⟨(R Z2344 u111 111),(R Z5802 u102 102),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3108,Z7290,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z730 15),(R Z4156 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1509,Z5054,Z1509,Z1509⟩,⟨(R u49 Z2545 49),Z6695,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3242 63),Z7670,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z181,Z3521,Z181,Z181⟩,⟨Z1010,Z4652,Z1010,Z1010⟩,⟨Z1939,(R Z5284 u102 102),Z1939,Z1939⟩,⟨Z2779,Z6925,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z440 65),Z3719,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1271 90),(R (R Z4829 u72 72) u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2146,Z5640,Z2146,Z2146⟩,⟨Z2977,Z7155,Z2977,Z2977⟩⟩,⟨⟨Z618,Z3942,Z618,Z618⟩,⟨(R u90 Z1423 90),(R Z4941 u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2371 u48 48),Z5826,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u127 Z3153 127),(R (R Z7358 u34 34) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4232,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u90 Z1545 90),(R Z5083 u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2610 49),Z6748,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3292 127),Z7730,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36565 ok36565)
