import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s28509 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (node (lf 24741897609229) (lf 11274616860) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098999269854691524) (lf 1062972118746890278) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 138554908754148) (lf 93469628776486) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9887652997285959254020) (lf 107214866432028) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101717107859607) (lf 138549740404776) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555800657) (lf 1044940128856637490) (lf 53332555800657) (lf 53332555800657)) (node (lf 139104664395965) (lf 129754720993336) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14563942537) (lf 981891933365026870) (lf 14563942537) (lf 14563942537)) (node (lf 139101174472891) (lf 9298023806540972556346) (lf 139101174472891) (lf 139101174472891)) (node (lf 16577798375) (lf 1004421478253002834) (lf 16577798375) (lf 16577798375)) (node (lf 3178761) (lf 1044936275599687736) (lf 3178761) (lf 3178761))) (node (node (lf 1466531) (lf 1008926174237950042) (lf 1466531) (lf 1466531)) (node (lf 14698537163) (lf 860285394489851912) (lf 14698537163) (lf 14698537163)) (node (lf 16175177901) (lf 97865930522636) (lf 16175177901) (lf 16175177901)) (lf 3440961))) (node (node (node (lf 4630618117) (lf 3309941) (lf 4630618117) (lf 4630618117)) (node (lf 129753983303820) (lf 1135009369000722460) (lf 129753983303820) (lf 129753983303820)) (node (lf 66526963769431) (lf 1099000916034355242) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077785) (lf 8117396146029278461990) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11745222791) (lf 138551552344092) (lf 11745222791) (lf 11745222791)) (node (lf 8120705081) (lf 102266124582956) (lf 8120705081) (lf 8120705081)) (node (lf 876647) (lf 1099000916973879352) (lf 876647) (lf 876647)) (node (lf 974943) (lf 129755526299716) (lf 974943) (lf 974943))) (node (node (lf 10478020867438799962124) (lf 1008913531397734458) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564847) (lf 117661569302606) (lf 1564847) (lf 1564847)) (node (lf 13282196222757368004648) (lf 765686706262540296) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3490067) (lf 8560280145480326545468) (lf 3490067) (lf 3490067))) (node (node (lf 8486285992611741450374) (lf 138551552344184) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906611341) (lf 1004423672310235144) (lf 15906611341) (lf 15906611341)) (node (lf 16175194287) (lf 8560262104693537964044) (lf 16175194287) (lf 16175194287)) (lf 3342663))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8781505959233624260750) (lf 1080983764853276700) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003407790235) (lf 14966931530) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599019) (lf 120957688315946) (lf 16980599019) (lf 16980599019))) (node (node (lf 87970662170764) (lf 107213658980392) (lf 87970662170764) (lf 87970662170764)) (node (lf 138001394393267) (lf 9298140892434703007788) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990851) (lf 1004421477313478724) (lf 1990851) (lf 1990851)) (node (lf 1958079) (lf 16375513168) (lf 1958079) (lf 1958079))) (node (node (lf 1564833) (lf 13825761358) (lf 1564833) (lf 1564833)) (node (lf 581699) (lf 15033368672) (lf 581699) (lf 581699)) (node (lf 7181262891) (lf 6789167505832317108232) (lf 7181262891) (lf 7181262891)) (lf 3309861)) (node (node (lf 101716168335497) (lf 92368640737296) (lf 101716168335497) (lf 101716168335497)) (node (lf 1071978770998018190) (lf 122606686879780) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 141303419347177) (lf 13288128548) (lf 141303419347177) (lf 141303419347177)) (lf 3277139))) (node (node (node (lf 80396297311661228071944203) (lf 10939924496) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 4094107685) (lf 95668786282536) (lf 4094107685) (lf 4094107685)) (node (lf 16980353243) (lf 15571083368) (lf 16980353243) (lf 16980353243)) (node (lf 68727329235005) (lf 111062620389426) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282159239) (lf 1080958479508570156) (lf 12282159239) (lf 12282159239)) (node (lf 4094124061) (lf 138550143057966) (lf 4094124061) (lf 4094124061)) (node (lf 16443580645) (lf 1099000917913403462) (lf 16443580645) (lf 16443580645)) (node (lf 17249050817) (lf 7231970451485188653106) (lf 17249050817) (lf 17249050817))) (node (node (lf 4362346513) (lf 16912769148) (lf 4362346513) (lf 4362346513)) (node (lf 12027736546106338197510) (lf 9298240000213807661152) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68726792429613) (lf 8117414143935113560072) (lf 68726792429613) (lf 68726792429613)) (lf 3457327)) (node (node (lf 90068884478223274941366282) (lf 123154966773776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698602707) (lf 127550328922148) (lf 14698602707) (lf 14698602707)) (node (lf 16577896691) (lf 1098979471933243428) (lf 16577896691) (lf 16577896691)) (lf 3473761)))) (node (node (node (node (lf 155659) (lf 3342701) (lf 155659) (lf 155659)) (node (lf 59926403964941) (lf 1134999473395925020) (lf 59926403964941) (lf 59926403964941)) (node (lf 48934106488855) (lf 860285396771553322) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 103365233573926) (lf 8121147447) (lf 8121147447))) (node (node (lf 11611021453) (lf 113260637044764) (lf 11611021453) (lf 11611021453)) (node (lf 9076653869361651925158) (lf 981877085797302312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106390194929471084095537232) (lf 860290895269298232) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9445872513900345000124) (lf 111063291478076) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269787) (lf 100066497855542) (lf 1269787) (lf 1269787)) (node (lf 1135012671898730668) (lf 12483231802) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16040911015) (lf 990910671653404760) (lf 16040911015) (lf 16040911015)) (node (lf 3326217) (lf 8707908139066776682552) (lf 3326217) (lf 3326217))) (node (node (lf 30239724216359) (lf 1135026963804553306) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698504331) (lf 860290892048072712) (lf 14698504331) (lf 14698504331)) (node (lf 9298240007368016167084) (lf 108861046964236) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (node (lf 25841409253391) (lf 1135012667535654940) (lf 25841409253391) (lf 25841409253391)) (node (lf 189124053827673) (lf 14966784056) (lf 189124053827673) (lf 189124053827673)) (node (lf 113643749955258445950943288) (lf 8560136018197622521894) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1187857) (lf 878301994170105896) (lf 1187857) (lf 1187857)) (node (lf 12953526455) (lf 864785694508711980) (lf 12953526455) (lf 12953526455)) (node (lf 1892581) (lf 1004411581171810364) (lf 1892581) (lf 1892581)) (node (lf 2105591) (lf 120959567364166) (lf 2105591) (lf 2105591))) (node (node (lf 270363) (lf 1135009371618508858) (lf 270363) (lf 270363)) (node (lf 96718788228421268288241696) (lf 13825409102) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132506789388457) (lf 882780298319003656) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473693) (lf 8707908145663846449220) (lf 3473693) (lf 3473693))) (node (node (lf 31338833174565) (lf 837748699420655632) (lf 31338833174565) (lf 31338833174565)) (node (lf 129757137682572) (lf 1098983321566609416) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040911023) (lf 828753594659684388) (lf 16040911023) (lf 16040911023)) (lf 3260747))) (node (node (node (lf 9740061023700435124228) (lf 92369916026920) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 63225878437907) (lf 1135039055815114780) (lf 63225878437907) (lf 63225878437907)) (node (lf 9224371956933029609626) (lf 1826896) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315707) (lf 6936777505910978658346) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570256915) (lf 837764099630121004) (lf 5570256915) (lf 5570256915)) (node (lf 102816351084699) (lf 102266258800686) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876069) (lf 909835989198389318) (lf 1876069) (lf 1876069)) (node (lf 8658067577) (lf 127557845188696) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564827) (lf 14631329882) (lf 1564827) (lf 1564827)) (node (lf 1630403) (lf 16912449656) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 107761266884616) (lf 15906726059) (lf 15906726059)) (lf 3326247)) (node (node (lf 101166412513416) (lf 9297915697060171284496) (lf 101166412513416) (lf 101166412513416)) (node (lf 62127843434513) (lf 105015708942372) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541484) (lf 14496235556) (lf 140753663541484) (lf 140753663541484)) (lf 3277145))) (node (node (node (lf 13624254603) (lf 981874338628845584) (lf 13624254603) (lf 13624254603)) (node (lf 1387172460931514418) (lf 819747499211669544) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 16980386013) (lf 16376127604) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672121417788) (lf 127555295051826) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1515671) (lf 1135001675037114412) (lf 1515671) (lf 1515671)) (node (lf 68723570860061) (lf 1080959576134516782) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547845) (lf 1004421477716131914) (lf 16443547845) (lf 16443547845)) (node (lf 1157563658807279808) (lf 7231970454783723536440) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1581217) (lf 981897979403911246) (lf 1581217) (lf 1581217)) (node (lf 1035945575865442498) (lf 122608163479612) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788191944845590572) (lf 9395535884) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3391797)) (node (node (lf 102815948431499) (lf 927820696129224720) (lf 102815948431499) (lf 102815948431499)) (node (lf 1777875) (lf 12819152934) (lf 1777875) (lf 1777875)) (node (lf 16577880243) (lf 1044938474622779428) (lf 16577880243) (lf 16577880243)) (lf 3162467)))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (node (lf 59927477723149) (lf 1008900880973791260) (lf 59927477723149) (lf 59927477723149)) (node (lf 135804116164807) (lf 1004411579963850794) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 118758396592166) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301739535) (lf 119859854393372) (lf 5301739535) (lf 5301739535)) (node (lf 1515577) (lf 1080956277599633448) (lf 1515577) (lf 1515577)) (node (lf 123709890961569) (lf 1004413779926663224) (lf 123709890961569) (lf 123709890961569)) (node (lf 1056891) (lf 127555966140476) (lf 1056891) (lf 1056891))) (node (node (lf 3959644179) (lf 864793393975787578) (lf 3959644179) (lf 3959644179)) (node (lf 138551351550124) (lf 119859653066816) (lf 138551351550124) (lf 138551351550124)) (node (lf 9076870068535266164902) (lf 1099005865245966440) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293453) (lf 7969876248729490063420) (lf 3293453) (lf 3293453))) (node (node (lf 88859811120682653817520134) (lf 123156242038880) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906463941) (lf 891817738707189768) (lf 15906463941) (lf 15906463941)) (node (lf 7584211023) (lf 120955675049996) (lf 7584211023) (lf 7584211023)) (lf 3260741))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 96218744414351) (lf 15033171996) (lf 96218744414351) (lf 96218744414351)) (node (lf 1794139) (lf 13154902084) (lf 1794139) (lf 1794139)) (node (lf 113643749955257345633878072) (lf 9003056034351061729318) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10035172900632860393480) (lf 13087604776) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1531963) (lf 119858310889516) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 1004423675799896124) (lf 1876131) (lf 1876131)) (node (lf 2056439) (lf 13556645962) (lf 2056439) (lf 2056439))) (node (node (lf 778267) (lf 12885450816) (lf 778267) (lf 778267)) (node (lf 141300197728441) (lf 131955757547606) (lf 141300197728441) (lf 141300197728441)) (node (lf 128108541542568) (lf 1044909887320260616) (lf 128108541542568) (lf 128108541542568)) (node (lf 3408159) (lf 1044953867785797712) (lf 3408159) (lf 3408159))) (node (node (lf 57728185999399) (lf 1008885487810871312) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535523139655) (lf 860280996711710732) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856946257) (lf 1098969576328445988) (lf 62129856946257) (lf 62129856946257)) (lf 3408207))) (node (node (node (lf 11342520455) (lf 131952334995523) (lf 11342520455) (lf 11342520455)) (node (lf 133053122240674) (lf 7084324435803647606824) (lf 133053122240674) (lf 133053122240674)) (node (lf 53332555816989) (lf 14496292952) (lf 53332555816989) (lf 53332555816989)) (node (lf 9298289549712696230074) (lf 8707709972986590625834) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691175955) (lf 13087637548) (lf 3691175955) (lf 3691175955)) (node (lf 9224227824150619963546) (lf 105564793733166) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258149) (lf 1004418178912763974) (lf 7047258149) (lf 7047258149)) (node (lf 8658034801) (lf 129757136912476) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826967) (lf 16107462768) (lf 1826967) (lf 1826967)) (node (lf 178127595151426) (lf 9298239990318203011150) (lf 178127595151426) (lf 178127595151426)) (node (lf 15772246187) (lf 118756383326216) (lf 15772246187) (lf 15772246187)) (lf 3162411)) (node (node (lf 1044936279962468488) (lf 100065222246416) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1513271052884099088) (lf 122608700391460) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7986913395) (lf 16375513124) (lf 7986913395) (lf 7986913395)) (lf 3490139))) (node (node (node (lf 13624369291) (lf 1134996725959720976) (lf 13624369291) (lf 13624369291)) (node (lf 65424633258023) (lf 7896071247040891846696) (lf 65424633258023) (lf 65424633258023)) (node (lf 778331) (lf 1004406082942500914) (lf 778331) (lf 778331)) (node (lf 139105067245757) (lf 107764488110136) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14564139159) (lf 878304194132918326) (lf 14564139159) (lf 14564139159)) (node (lf 35738221912093) (lf 864791192066850870) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047274567) (lf 1099000918181838922) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 7969876246530466807864) (lf 3219847) (lf 3219847))) (node (node (lf 15101075617) (lf 1080977173353726030) (lf 15101075617) (lf 15101075617)) (node (lf 8486466157489704943750) (lf 105012487553032) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507057873069) (lf 882782497342259212) (lf 132507057873069) (lf 132507057873069)) (lf 3359035)) (node (node (lf 129205167022219) (lf 1008885489422041104) (lf 129205167022219) (lf 129205167022219)) (node (lf 2007251) (lf 1004406082137194534) (lf 2007251) (lf 2007251)) (node (lf 9224480056519836713138) (lf 1098986069003108388) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3342691)))) (node (node (node (node (lf 872488965) (lf 3178869) (lf 872488965) (lf 872488965)) (node (lf 130303739125901) (lf 95665565057052) (lf 130303739125901) (lf 130303739125901)) (node (lf 9076798002144061571222) (lf 1004418177033715754) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577650871) (lf 134151559610406) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745239183) (lf 131954482479132) (lf 11745239183) (lf 11745239183)) (node (lf 35737953558569) (lf 100067101294636) (lf 35737953558569) (lf 35737953558569)) (node (lf 1153045214564941984) (lf 1004421476508172344) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1007735) (lf 13153992772) (lf 1007735) (lf 1007735))) (node (node (lf 14698373275) (lf 963877535123947578) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 138551351017536) (lf 516143) (lf 516143)) (node (lf 66528037642341) (lf 6789032397843495747592) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457297) (lf 8117540273311982485564) (lf 3457297) (lf 3457297))) (node (node (lf 127005875314855) (lf 131952335061104) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906463885) (lf 122604673957896) (lf 15906463885) (lf 15906463885)) (node (lf 7449731119) (lf 7231952416195958210572) (lf 7449731119) (lf 7449731119)) (lf 3211591))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 855780147877691534) (lf 981902372551442460) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 67626072694859) (lf 13288333382) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255332443) (lf 108863060230186) (lf 8255332443) (lf 8255332443))) (node (node (lf 88520417976457) (lf 1008913530189774888) (lf 88520417976457) (lf 88520417976457)) (node (lf 94905178124558541550665754) (lf 138550008840236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892515) (lf 1004411581708681284) (lf 1892515) (lf 1892515)) (node (lf 2023663) (lf 14496235600) (lf 2023663) (lf 2023663))) (node (node (lf 86441664369572614215221262) (lf 1008911880586788928) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231151776) (lf 131956025983066) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7449976939) (lf 6936723444023752441864) (lf 7449976939) (lf 7449976939)) (node (lf 3178789) (lf 8707908156658962727000) (lf 3178789) (lf 3178789))) (node (node (lf 57727112224777) (lf 6346436645261274316816) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532684431) (lf 1004411577950584844) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161132323242064) (lf 11945787428) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3211601))) (node (node (node (lf 2885787659) (lf 774708755769425936) (lf 2885787659) (lf 2885787659)) (node (lf 7852204083) (lf 8264916056523206393896) (lf 7852204083) (lf 7852204083)) (node (lf 1567320846287716380) (lf 14967079004) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 68727732019293) (lf 9002983978956046925866) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10256777044238822162438) (lf 981879287706239020) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35738222026797) (lf 119858445107246) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852564549) (lf 1062958376529264710) (lf 7852564549) (lf 7852564549)) (node (lf 8657969217) (lf 134156257230956) (lf 8657969217) (lf 8657969217))) (node (node (lf 1318945) (lf 1335416) (lf 1318945) (lf 1318945)) (node (lf 1876165) (lf 1008926171352268890) (lf 1876165) (lf 1876165)) (node (lf 62129722712109) (lf 134149546344456) (lf 62129722712109) (lf 62129722712109)) (lf 3391789)) (node (node (lf 25841543503883) (lf 9298023783451228373008) (lf 25841543503883) (lf 25841543503883)) (node (lf 63227757748243) (lf 115455096930340) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986896979) (lf 846777889042399268) (lf 7986896979) (lf 7986896979)) (lf 3318163))) (node (node (node (lf 15944059559947) (lf 107213926793244) (lf 15944059559947) (lf 15944059559947)) (node (lf 93696104730989123407757334) (lf 119858042454056) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827035) (lf 1004413779524010034) (lf 1827035) (lf 1827035)) (node (lf 141304224719037) (lf 115461069619256) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1515657) (lf 927841589735833654) (lf 1515657) (lf 1515657)) (node (lf 8389107757) (lf 131953610063926) (lf 8389107757) (lf 8389107757)) (node (lf 7986798631) (lf 120959097602128) (lf 7986798631) (lf 7986798631)) (node (lf 3293443) (lf 8560199078488010473528) (lf 3293443) (lf 3293443))) (node (node (lf 352291) (lf 1008923977362178134) (lf 352291) (lf 352291)) (node (lf 12175328519692063694914) (lf 860280996443275272) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177957) (lf 6789149493632830849036) (lf 16175177957) (lf 16175177957)) (lf 3506491)) (node (node (lf 8633913990596238000266) (lf 1134986279257047056) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 2007257) (lf 122606687223846) (lf 2007257) (lf 2007257)) (node (lf 8389599349) (lf 1044956066809085988) (lf 8389599349) (lf 8389599349)) (lf 3211625))))) (node (node (node (node (node (lf 90117) (lf 3195245) (lf 90117) (lf 90117)) (node (lf 59926403964965) (lf 981877083783626780) (lf 59926403964965) (lf 59926403964965)) (node (lf 48934106587207) (lf 1099000915765919782) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 6936741474914936373286) (lf 2023543) (lf 2023543))) (node (node (lf 95117487743115) (lf 105564055535644) (lf 95117487743115) (lf 95117487743115)) (node (lf 135802102669479) (lf 927833890268758056) (lf 135802102669479) (lf 135802102669479)) (node (lf 70925010313305) (lf 1062972119552196658) (lf 70925010313305) (lf 70925010313305)) (node (lf 139104127525053) (lf 134152767569976) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14564139169) (lf 1008906383028650038) (lf 14564139169) (lf 14564139169)) (node (lf 139100906021037) (lf 113262180548666) (lf 139100906021037) (lf 139100906021037)) (node (lf 15638257863) (lf 1004423677276291154) (lf 15638257863) (lf 15638257863)) (node (lf 3211529) (lf 1098979471933440056) (lf 3211529) (lf 3211529))) (node (node (lf 3020234789) (lf 1008926176385433690) (lf 3020234789) (lf 3020234789)) (node (lf 15772278987) (lf 1004400582565707784) (lf 15772278987) (lf 15772278987)) (node (lf 16980484325) (lf 101164465455116) (lf 16980484325) (lf 16980484325)) (lf 3473729))) (node (node (node (lf 4630814725) (lf 3342709) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763674252) (lf 12885426204) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1549304248956297302) (lf 12819251250) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 66528306077753) (lf 8560118003799113007142) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892706439) (lf 774711505823563816) (lf 13892706439) (lf 13892706439)) (node (lf 8120639529) (lf 9297996777246626889772) (lf 8120639529) (lf 8120639529)) (node (lf 942183) (lf 882810542942093372) (lf 942183) (lf 942183)) (node (lf 909407) (lf 134153572876356) (lf 909407) (lf 909407))) (node (node (lf 10478164982626875817996) (lf 1080966176089964602) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1581121) (lf 119860592590926) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860044840) (lf 9127100424) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3326231) (lf 9003002003250161090620) (lf 3326231) (lf 3326231))) (node (node (lf 8486322021408760414342) (lf 756683904920027152) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129757137682628) (lf 1062954524547579912) (lf 129757137682628) (lf 129757137682628)) (node (lf 16040943823) (lf 9002983962463372509196) (lf 16040943823) (lf 16040943823)) (lf 3162443))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 119854821228572) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 655423) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599003) (lf 127554758180906) (lf 16980599003) (lf 16980599003))) (node (node (lf 87970662170760) (lf 1134999476013858856) (lf 87970662170760) (lf 87970662170760)) (node (lf 103916399583387) (lf 9298167914032467279916) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990819) (lf 1004423676336767044) (lf 1990819) (lf 1990819)) (node (lf 1827007) (lf 127557442535506) (lf 1827007) (lf 1827007))) (node (node (lf 1826977) (lf 13826023502) (lf 1826977) (lf 1826977)) (node (lf 614467) (lf 138553498501216) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 97865662087176) (lf 16040960235) (lf 16040960235)) (lf 3326245)) (node (node (lf 128105521160359) (lf 7895963147455695224848) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092016033906830) (lf 1564708) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011731837160) (lf 13556596772) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3293523))) (node (node (node (lf 9597722763) (lf 13087408144) (lf 9597722763) (lf 9597722763)) (node (lf 7852236857) (lf 7084369471799921393704) (lf 7852236857) (lf 7852236857)) (node (lf 16980353243) (lf 15839256684) (lf 16980353243) (lf 16980353243)) (node (lf 68726792364093) (lf 11946033202) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642887) (lf 1080971124496269356) (lf 14429642887) (lf 14429642887)) (node (lf 8389107771) (lf 8855446057362144362542) (lf 8389107771) (lf 8389107771)) (node (lf 15638241477) (lf 111063492853834) (lf 15638241477) (lf 15638241477)) (node (lf 17248952545) (lf 8117414167024857743410) (lf 17248952545) (lf 17248952545))) (node (node (lf 6509830161) (lf 16912449603) (lf 6509830161) (lf 6509830161)) (node (lf 12027736550504384708614) (lf 1135030259722158176) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788193594314408036) (lf 8560136001704948105224) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3506479)) (node (node (lf 90068884532266470469812234) (lf 131951059927056) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16309215443) (lf 129749620613156) (lf 16309215443) (lf 16309215443)) (node (lf 16846332147) (lf 103359462211620) (lf 16846332147) (lf 16846332147)) (lf 3490145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124849165) (lf 11543085084) (lf 33538124849165) (lf 33538124849165)) (node (lf 119311441748167) (lf 1004400584847409194) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986896983) (lf 107763280150566) (lf 7986896983) (lf 7986896983))) (node (node (lf 94567664820362) (lf 113262784528412) (lf 94567664820362) (lf 94567664820362)) (node (lf 9076653869361651925142) (lf 9298140890235679752232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106390194929471084095537184) (lf 882810542673657912) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445872513899808129212) (lf 12617121852) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1946378259) (lf 107214598504502) (lf 1946378259) (lf 1946378259)) (node (lf 138551351550138) (lf 138550948364346) (lf 138551351550138) (lf 138551351550138)) (node (lf 16577781959) (lf 1004423677678944344) (lf 16577781959) (lf 16577781959)) (node (lf 3440907) (lf 9003056044246666379320) (lf 3440907) (lf 3440907))) (node (node (lf 56628540203047) (lf 1135026965952036954) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206509461643) (lf 1004406080123928584) (lf 129206509461643) (lf 129206509461643)) (node (lf 1957999) (lf 111060070252556) (lf 1957999) (lf 1957999)) (lf 3178821))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (node (lf 61026049810471) (lf 13825064988) (lf 61026049810471) (lf 61026049810471)) (node (lf 1777879) (lf 12819333180) (lf 1777879) (lf 1777879)) (node (lf 113643749955258445950812216) (lf 9002857875967457067046) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 44531361898509) (lf 837761900606865448) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639145) (lf 9298023798844391161900) (lf 12416639145) (lf 12416639145)) (node (lf 1925349) (lf 1004413780195098684) (lf 1925349) (lf 1925349)) (node (lf 2105583) (lf 127556637229126) (lf 2105583) (lf 2105583))) (node (node (lf 270351) (lf 1135014320964337722) (lf 270351) (lf 270351)) (node (lf 11806492703664705601568) (lf 138552290541646) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 131957033582820) (lf 891787497707962376) (lf 131957033582820) (lf 131957033582820)) (node (lf 3490077) (lf 9003074065242245660740) (lf 3490077) (lf 3490077))) (node (node (lf 22542605918217) (lf 864770297587531792) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062970471896088716) (lf 1099000913752653832) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040714415) (lf 846767993437601828) (lf 16040714415) (lf 16040714415)) (lf 3293515))) (node (node (node (lf 1188972292462395396) (lf 107213926793251) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 133603213631667) (lf 138546787581980) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956382669815962) (lf 14093639762) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250203) (lf 6936804527508742930474) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570453523) (lf 878304193461829676) (lf 5570453523) (lf 5570453523)) (node (lf 7010609527555859234970) (lf 8264979110216524578862) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315726437) (lf 1004413780866187334) (lf 7315726437) (lf 7315726437)) (node (lf 8658067569) (lf 129756868477016) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826971) (lf 15033720928) (lf 1826971) (lf 1826971)) (node (lf 1663171) (lf 8265105228598277226574) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 108860778528776) (lf 16040943787) (lf 16040943787)) (lf 3375401)) (node (node (lf 127555698237606) (lf 94567664025616) (lf 127555698237606) (lf 127555698237606)) (node (lf 62128917192721) (lf 122607894986788) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663541480) (lf 14764703780) (lf 140753663541480) (lf 140753663541480)) (lf 3293529))) (node (node (node (lf 11476787339) (lf 1008895936393117712) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 102265856147496) (lf 1499191) (lf 1499191)) (node (lf 2072797) (lf 16375513183) (lf 2072797) (lf 2072797)) (node (lf 114852565098911132447113276) (lf 129754318340146) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1777815) (lf 1135014320024813612) (lf 1777815) (lf 1777815)) (node (lf 4362575917) (lf 9298239972726016966702) (lf 4362575917) (lf 4362575917)) (node (lf 1892455) (lf 1004423676739420234) (lf 1892455) (lf 1892455)) (node (lf 3162371) (lf 7969840217733447778360) (lf 3162371) (lf 3162371))) (node (node (lf 1843361) (lf 1008919577168183374) (lf 1843361) (lf 1843361)) (node (lf 963883583311200390) (lf 127556167467103) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788193594314358828) (lf 801717702841630732) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3359031)) (node (node (lf 129205167038635) (lf 8265123208911926280208) (lf 129205167038635) (lf 129205167038635)) (node (lf 1810643) (lf 14966636582) (lf 1810643) (lf 1810643)) (node (lf 16846315731) (lf 1098981670956531748) (lf 16846315731) (lf 16846315731)) (lf 3195235)))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 11068532865973856059404) (lf 1135001672419213340) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 118211661586583) (lf 909820589593149482) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 120957419880486) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301985295) (lf 123156241842204) (lf 5301985295) (lf 5301985295)) (node (lf 4362543159) (lf 1134999473396580392) (lf 4362543159) (lf 4362543159)) (node (lf 1153045214564942040) (lf 122607895183416) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1056887) (lf 129754989428796) (lf 1056887) (lf 1056887))) (node (node (lf 6107389979) (lf 12483584058) (lf 6107389979) (lf 6107389979)) (node (lf 532543) (lf 123158187999296) (lf 532543) (lf 532543)) (node (lf 1908841) (lf 1099008066416705644) (lf 1908841) (lf 1908841)) (node (lf 3326221) (lf 8117450201319434911804) (lf 3326221) (lf 3326221))) (node (node (lf 100617059377319) (lf 123158389522528) (lf 100617059377319) (lf 100617059377319)) (node (lf 13624713357) (lf 1004411577682149384) (lf 13624713357) (lf 13624713357)) (node (lf 7584210991) (lf 127552744914956) (lf 7584210991) (lf 7584210991)) (lf 3293509))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971431) (lf 16107044892) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133398278219) (lf 13154115652) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 101166478721066) (lf 2056315) (lf 2056315))) (node (node (lf 10035389081661512728588) (lf 981877088682983464) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 33539064487979) (lf 123156845821996) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925351) (lf 1044940129527726140) (lf 1925351) (lf 1925351)) (node (lf 2056431) (lf 129755928952906) (lf 2056431) (lf 2056431))) (node (node (lf 188431) (lf 13087801408) (lf 188431) (lf 188431)) (node (lf 869299194305118368) (lf 14362280022) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 131957033582760) (lf 1098953083654012936) (lf 131957033582760) (lf 131957033582760)) (node (lf 3473695) (lf 1098997064119550032) (lf 3473695) (lf 3473695))) (node (node (lf 57727112241161) (lf 1080943082922541072) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465358) (lf 12818939916) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695761) (lf 11408850980) (lf 62129722695761) (lf 62129722695761)) (lf 3457359))) (node (node (node (lf 11342585993) (lf 89619861569552) (lf 11342585993) (lf 11342585993)) (node (lf 133053390676130) (lf 94569274638376) (lf 133053390676130) (lf 133053390676130)) (node (lf 68725718605853) (lf 14967046232) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 9002857878166480322602) (lf 2072701) (lf 2072701))) (node (node (lf 3691175943) (lf 927836092177694764) (lf 3691175943) (lf 3691175943)) (node (lf 9224227823600260169882) (lf 8265006131814288850990) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852630117) (lf 1004421477447696454) (lf 7852630117) (lf 7852630117)) (node (lf 8658034785) (lf 134155183489116) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564815) (lf 16107044931) (lf 1564815) (lf 1564815)) (node (lf 178125514752004) (lf 8265123247394833252438) (lf 178125514752004) (lf 178125514752004)) (node (lf 9224444023324234301610) (lf 120955406614536) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244331)) (node (node (lf 127555698237576) (lf 102264245534736) (lf 127555698237576) (lf 127555698237576)) (node (lf 1513271053890756624) (lf 122608834625572) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 8255348851) (lf 828760191729549348) (lf 8255348851) (lf 8255348851)) (lf 3539291))) (node (node (node (lf 13624500363) (lf 92369915805724) (lf 13624500363) (lf 13624500363)) (node (lf 65424633258007) (lf 864783495485456424) (lf 65424633258007) (lf 65424633258007)) (node (lf 778327) (lf 882810542271004722) (lf 778327) (lf 778327)) (node (lf 139105067180221) (lf 108863999754296) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1319049) (lf 864791194952532022) (lf 1319049) (lf 1319049)) (node (lf 68723839311917) (lf 113261912113206) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047274535) (lf 115461539381328) (lf 7047274535) (lf 7047274535)) (node (lf 3227907) (lf 8560181064089500958776) (lf 3227907) (lf 3227907))) (node (node (lf 1335331) (lf 113262784872526) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 74773166325768) (lf 1663051) (lf 1663051)) (node (lf 16980484331) (lf 76971182948364) (lf 16980484331) (lf 16980484331)) (lf 3391803)) (node (node (lf 6862972516324592599178) (lf 9298167898639304491024) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1810649) (lf 1004410480183771174) (lf 1810649) (lf 1810649)) (node (lf 2007157) (lf 120952453726244) (lf 2007157) (lf 2007157)) (lf 3424615)))) (node (node (node (node (lf 2483101701) (lf 3195253) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884109) (lf 12214255644) (lf 130304812884109) (lf 130304812884109)) (node (lf 9076798002144061472918) (lf 1004421475568648234) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1112522164304265398) (lf 6936777503711955402790) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 13892722831) (lf 10939727900) (lf 13892722831) (lf 13892722831)) (node (lf 66524816023607) (lf 8264961094718503436332) (lf 66524816023607) (lf 66524816023607)) (node (lf 1153045214564909216) (lf 1004423675531460664) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1007727) (lf 118760409858116) (lf 1007727) (lf 1007727))) (node (node (lf 119859250946186) (lf 981886984287633466) (lf 119859250946186) (lf 119859250946186)) (node (lf 1581247) (lf 8855446067257749012544) (lf 1581247) (lf 1581247)) (node (lf 62129454227497) (lf 7231754255613330292744) (lf 62129454227497) (lf 62129454227497)) (node (lf 3490065) (lf 8560262131081817030716) (lf 3490065) (lf 3490065))) (node (node (lf 100617059360903) (lf 1135039058432458864) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906611397) (lf 945830694914506760) (lf 15906611397) (lf 15906611397)) (node (lf 16175194347) (lf 7969822179145682452492) (lf 16175194347) (lf 16175194347)) (lf 3227975))) (node (node (node (lf 11208417415) (lf 3441021) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260774) (lf 1080981565829988380) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104576584825608357357961242) (lf 14966898758) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255332411) (lf 111062083518506) (lf 8255332411) (lf 8255332411))) (node (node (lf 720655664502898824) (lf 1080956280485314600) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 94905178124558541550600218) (lf 8855401020266358947884) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990891) (lf 1004413780731969604) (lf 1990891) (lf 1990891)) (node (lf 2023647) (lf 14764703824) (lf 2023647) (lf 2023647))) (node (node (lf 1319067) (lf 1080969474624847936) (lf 1319067) (lf 1319067)) (node (lf 1153027620231119008) (lf 14630715482) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8255283307) (lf 8560036922513145774088) (lf 8255283307) (lf 8255283307)) (node (lf 3195173) (lf 9003074076237361938520) (lf 3195173) (lf 3195173))) (node (node (lf 57728185999369) (lf 6715371526736136437776) (lf 57728185999369) (lf 57728185999369)) (node (lf 1071978770998051014) (lf 945832893937762316) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577380161132323209296) (lf 12348489764) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3244369))) (node (node (node (lf 5033271307) (lf 819744752043212816) (lf 5033271307) (lf 5033271307)) (node (lf 4094058533) (lf 8855211866882985787432) (lf 4094058533) (lf 4094058533)) (node (lf 15101305051) (lf 15570108479) (lf 15101305051) (lf 15101305051)) (node (lf 70926889558109) (lf 101167015591986) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1237127) (lf 981891932693938220) (lf 1237127) (lf 1237127)) (node (lf 35738222026781) (lf 123156980039726) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564517) (lf 1062958370959122502) (lf 7852564517) (lf 7852564517)) (node (lf 8657838145) (lf 6936804531906789441586) (lf 8657838145) (lf 8657838145))) (node (node (lf 2214830097) (lf 983107) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 9298239996915272777818) (lf 1630279) (lf 1630279)) (node (lf 68726792478765) (lf 7231925392399170682888) (lf 68726792478765) (lf 68726792478765)) (lf 3359023)) (node (node (lf 58827026571307) (lf 113259361976336) (lf 58827026571307) (lf 58827026571307)) (node (lf 12470512453668972421186) (lf 122609640030244) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986896947) (lf 972878680487821348) (lf 7986896947) (lf 7986896947)) (lf 3375457))) (node (node (node (lf 15944059559941) (lf 100066497314844) (lf 15944059559941) (lf 15944059559941)) (node (lf 101717107957927) (lf 123156577386536) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 1004418177570586674) (lf 1827031) (lf 1827031)) (node (lf 141304224653501) (lf 118759604551736) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1777801) (lf 927848737836482614) (lf 1777801) (lf 1777801)) (node (lf 8389107741) (lf 12214796342) (lf 8389107741) (lf 8389107741)) (node (lf 6912794663) (lf 129757338239056) (lf 6912794663) (lf 6912794663)) (node (lf 3318163) (lf 9002920936257845018680) (lf 3318163) (lf 3318163))) (node (node (lf 417827) (lf 1080981569252753494) (lf 417827) (lf 417827)) (node (lf 12175256455500754599946) (lf 1004396184519131144) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507057823917) (lf 93467883945996) (lf 132507057823917) (lf 132507057823917)) (lf 3350935)) (node (node (lf 8633913991695749628042) (lf 774711497837576220) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1810629) (lf 1004418176765280294) (lf 1810629) (lf 1810629)) (node (lf 13724936103172250681444) (lf 1062977062656868388) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3260777))))) (node (node (node (node (node (lf 90119) (lf 3244397) (lf 90119) (lf 90119)) (node (lf 33538124898317) (lf 1008898681950502940) (lf 33538124898317) (lf 33538124898317)) (node (lf 48934106587159) (lf 12819185706) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147507) (lf 97867675353126) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731940491) (lf 1335324) (lf 9731940491) (lf 9731940491)) (node (lf 135801968418983) (lf 963862687287787560) (lf 135801968418983) (lf 135801968418983)) (node (lf 70925010280529) (lf 1098983324385181746) (lf 70925010280529) (lf 70925010280529)) (node (lf 9445872513900345131228) (lf 107764756545596) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14564139145) (lf 1008913531129298998) (lf 14564139145) (lf 14564139145)) (node (lf 139101174472877) (lf 123157785346106) (lf 139101174472877) (lf 139101174472877)) (node (lf 15638257831) (lf 1062972121699680338) (lf 15638257831) (lf 15638257831)) (node (lf 3227913) (lf 9002983986652628320312) (lf 3227913) (lf 3227913))) (node (node (lf 88255274378863047984037892) (lf 1080983768276009050) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893197963) (lf 860288693024784392) (lf 13893197963) (lf 13893197963)) (node (lf 15906676909) (lf 103363488743436) (lf 15906676909) (lf 15906676909)) (lf 3506497))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 129754989961356) (lf 963875879145439260) (lf 129754989961356) (lf 129754989961356)) (node (lf 189122443157590) (lf 14966734898) (lf 189122443157590) (lf 189122443157590)) (node (lf 66528305946681) (lf 7231970444888118886438) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13892968591) (lf 878296496611885096) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023593) (lf 105564659515436) (lf 66524816023593) (lf 66524816023593)) (node (lf 942187) (lf 1004410481660166204) (lf 942187) (lf 942187)) (node (lf 115457138689183988937637950) (lf 13288210502) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10478164998020239958042) (lf 1080971125435793466) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 11806208975238779568160) (lf 123159127523406) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282196226605860028456) (lf 828737101985251336) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3375389) (lf 9003056046445689634876) (lf 3375389) (lf 3375389))) (node (node (lf 8486322024707295297670) (lf 783705503086903312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120959836651660) (lf 1062924286098661384) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040943791) (lf 9003056020057410568204) (lf 16040943791) (lf 16040943791)) (lf 3195211))) (node (node (node (lf 22541129293831) (lf 3506559) (lf 22541129293831) (lf 22541129293831)) (node (lf 3959873587) (lf 1080987063388209180) (lf 3959873587) (lf 3959873587)) (node (lf 8191345281055680184474) (lf 1564752) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980598971) (lf 129753781469226) (lf 16980598971) (lf 16980598971))) (node (node (lf 87970662154376) (lf 1135014319756378152) (lf 87970662154376) (lf 87970662154376)) (node (lf 138001394393259) (lf 8264961095818015064110) (lf 138001394393259) (lf 138001394393259)) (node (lf 1597603) (lf 1098986074036666436) (lf 1597603) (lf 1597603)) (node (lf 9445859000902036996286) (lf 129756465823826) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269911) (lf 14362894422) (lf 1269911) (lf 1269911)) (node (lf 680003) (lf 16107110512) (lf 680003) (lf 680003)) (node (lf 16846266603) (lf 101164197019656) (lf 16846266603) (lf 16846266603)) (lf 3162407)) (node (node (lf 128104447402121) (lf 8264898028930557345808) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192783) (lf 1826852) (lf 62128917192783) (lf 62128917192783)) (node (lf 1153054011731837160) (lf 655396) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3342675))) (node (node (node (lf 10403029131) (lf 927831143100301328) (lf 10403029131) (lf 10403029131)) (node (lf 7852204069) (lf 100066832859176) (lf 7852204069) (lf 7852204069)) (node (lf 1843421) (lf 15838576735) (lf 1843421) (lf 1843421)) (node (lf 114852675792889672658419772) (lf 118759201898546) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429905047) (lf 94568939716652) (lf 14429905047) (lf 14429905047)) (node (lf 33539064438813) (lf 1008901982096457774) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443613413) (lf 122609103142986) (lf 16443613413) (lf 16443613413)) (node (lf 17248952513) (lf 9002857882564526833714) (lf 17248952513) (lf 17248952513))) (node (node (lf 6510092321) (lf 16913031292) (lf 6510092321) (lf 6510092321)) (node (lf 127008023109831) (lf 14965792804) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429734148749317144620) (lf 9002893888271801679880) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3522863)) (node (node (lf 102816082665643) (lf 9664659472) (lf 102816082665643) (lf 102816082665643)) (node (lf 16309248211) (lf 134155384815652) (lf 16309248211) (lf 16309248211)) (node (lf 16443662515) (lf 972880879511109668) (lf 16443662515) (lf 16443662515)) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 1138823) (lf 1138823)) (node (lf 59927477723173) (lf 963864884028997660) (lf 59927477723173) (lf 59927477723173)) (node (lf 135804250415303) (lf 1004410480452206634) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986896951) (lf 108862791794726) (lf 7986896951) (lf 7986896951))) (node (node (lf 1171471) (lf 117660831105052) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651826838) (lf 1008898683561574440) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106390194929471084095471648) (lf 1004410481391730744) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9335178535360133824700) (lf 118759872987196) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3959660571) (lf 1135007172595253302) (lf 3959660571) (lf 3959660571)) (node (lf 1135012671898730668) (lf 113262583201856) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16577781927) (lf 1062972122102333528) (lf 16577781927) (lf 16577781927)) (node (lf 3178765) (lf 9003074058645175894072) (lf 3178765) (lf 3178765))) (node (node (lf 88859811120685952419553314) (lf 1080987066810892384) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8634058124478159274122) (lf 882810539452432392) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211051) (lf 9395896332) (lf 7584211051) (lf 7584211051)) (lf 3195205))) (node (node (node (lf 4765048839) (lf 3506553) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 14362001436) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101272279) (lf 12617244732) (lf 15101272279) (lf 15101272279)) (node (lf 113643491687329514818043960) (lf 9002893904764476096550) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 44531361882121) (lf 864783498371137576) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953526441) (lf 113261241024556) (lf 12953526441) (lf 12953526441)) (node (lf 1990885) (lf 1004418178241675324) (lf 1990885) (lf 1990885)) (node (lf 2105567) (lf 129755660517446) (lf 2105567) (lf 2105567))) (node (node (lf 221207) (lf 12885426211) (lf 221207) (lf 221207)) (node (lf 11806492703664705568800) (lf 119861129461846) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1080992019110461608) (lf 909801896485879816) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3522845) (lf 8117540281008563880010) (lf 3522845) (lf 3522845))) (node (node (lf 57727112241189) (lf 9663905808) (lf 57727112241189) (lf 57727112241189)) (node (lf 129757137633420) (lf 76972189581324) (lf 129757137633420) (lf 129757137633420)) (node (lf 8855513644349823500462) (lf 990883183660941348) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342667))) (node (node (node (lf 1188972292932182020) (lf 102265520676922) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 102266796662946) (lf 6715389554328785485864) (lf 102266796662946) (lf 102266796662946)) (node (lf 1810525) (lf 14966997074) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 7969822195638356869162) (lf 16846250171) (lf 16846250171))) (node (node (lf 10109185075051814371347) (lf 864785697394393132) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 9224227824150620029098) (lf 8855274920576303972398) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852597349) (lf 108864469598278) (lf 7852597349) (lf 7852597349)) (node (lf 8658067553) (lf 134154915053656) (lf 8658067553) (lf 8658067553))) (node (node (lf 1237135) (lf 15033983072) (lf 1237135) (lf 1237135)) (node (lf 1728707) (lf 1008919574282502222) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 9127460872) (lf 16846250187) (lf 16846250187)) (lf 3424553)) (node (node (lf 127554691580040) (lf 95667175669776) (lf 127554691580040) (lf 127554691580040)) (node (lf 1513271053890756686) (lf 122608163455012) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 140753663525096) (lf 15570108452) (lf 140753663525096) (lf 140753663525096)) (lf 3359067))) (node (node (node (lf 13624270987) (lf 1080953530431176720) (lf 13624270987) (lf 13624270987)) (node (lf 31339772796967) (lf 8264979106917989695528) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826911) (lf 16376389748) (lf 1826911) (lf 1826911)) (node (lf 114852675792886373586534460) (lf 134152364916786) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12416376969) (lf 11678277678) (lf 12416376969) (lf 12416376969)) (node (lf 4362575901) (lf 1135002771931463726) (lf 4362575901) (lf 4362575901)) (node (lf 7449944167) (lf 1044946171204460618) (lf 7449944167) (lf 7449944167)) (node (lf 3187075) (lf 8560136028093227171896) (lf 3187075) (lf 3187075))) (node (node (lf 12953329809) (lf 1008919579315667022) (lf 12953329809) (lf 12953329809)) (node (lf 1035941177349128326) (lf 129755190755423) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104396091627) (lf 828739301008506892) (lf 139104396091627) (lf 139104396091627)) (lf 3424567)) (node (node (lf 129204227498123) (lf 981863891657768976) (lf 129204227498123) (lf 129204227498123)) (node (lf 16443400389) (lf 1004400584578973734) (lf 16443400389) (lf 16443400389)) (node (lf 16846315699) (lf 1044942872669356068) (lf 16846315699) (lf 16846315699)) (lf 3260771)))) (node (node (node (node (lf 1597579) (lf 3506545) (lf 1597579) (lf 1597579)) (node (lf 103915460059277) (lf 11677319196) (lf 103915460059277) (lf 103915460059277)) (node (lf 9076798002144061571270) (lf 1004413778987139114) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 127554489745446) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956875) (lf 123158389325852) (lf 9731956875) (lf 9731956875)) (node (lf 3825655849) (lf 95669054717996) (lf 3825655849) (lf 3825655849)) (node (lf 1013431976714764448) (lf 1004418177973239864) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1056879) (lf 134153036005436) (lf 1056879) (lf 1056879))) (node (node (lf 12550627467) (lf 927843788759089210) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 131954281152576) (lf 516155) (lf 516155)) (node (lf 66528037642343) (lf 630578717038575624) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375377) (lf 7969903270327254335548) (lf 3375377) (lf 3375377))) (node (node (lf 96218610196615) (lf 1135030262339436640) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906611403) (lf 909832137216704520) (lf 15906611403) (lf 15906611403)) (node (lf 7449960495) (lf 129751768203276) (lf 7449960495) (lf 7449960495)) (lf 3342661))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971407) (lf 983068) (lf 131403384971407) (lf 131403384971407)) (node (lf 67626206978123) (lf 14966882372) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615707) (lf 103365502009386) (lf 8389615707) (lf 8389615707))) (node (node (lf 10035389081661512728584) (lf 981891932425502760) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 32439015923739) (lf 131952938975276) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990887) (lf 1062954528037240892) (lf 1990887) (lf 1990887)) (node (lf 2056415) (lf 134153975529546) (lf 2056415) (lf 2056415))) (node (node (lf 778263) (lf 927847087293972544) (lf 778263) (lf 778263)) (node (lf 1153027620231151800) (lf 138552827412566) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131957033566376) (lf 91268592222216) (lf 131957033566376) (lf 131957033566376)) (node (lf 3490079) (lf 1098999263142838352) (lf 3490079) (lf 3490079))) (node (node (lf 31338833158153) (lf 79172890492944) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929432590) (lf 14966423564) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991999184976) (lf 846770192460890148) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3490127))) (node (node (node (lf 92368641532038) (lf 107212047613968) (lf 92368641532038) (lf 92368641532038)) (node (lf 4094107699) (lf 7895981175048344272936) (lf 4094107699) (lf 4094107699)) (node (lf 68725987057693) (lf 14765514844) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732084845) (lf 7453367404769078444074) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5838659591) (lf 927848737165393964) (lf 5838659591) (lf 5838659591)) (node (lf 1548349) (lf 113261375242286) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 1004423676470984774) (lf 7315693637) (lf 7315693637)) (node (lf 8658034753) (lf 129757942218856) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826959) (lf 16107724912) (lf 1826959) (lf 1826959)) (node (lf 1459221259480481796) (lf 981902374564741206) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1941613) (lf 127552476479496) (lf 1941613) (lf 1941613)) (lf 3309867)) (node (node (lf 1400875) (lf 105562780467216) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 111057050353700) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 846774590507466788) (lf 7852679251) (lf 7852679251)) (lf 3178845))) (node (node (node (lf 7453250302387237781643) (lf 107213658325020) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424633159703) (lf 113260972589096) (lf 65424633159703) (lf 65424633159703)) (node (lf 778319) (lf 1004410480989077554) (lf 778319) (lf 778319)) (node (lf 139105067049149) (lf 111063023042616) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1515681) (lf 12215148598) (lf 1515681) (lf 1515681)) (node (lf 68723839311901) (lf 117659958689846) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449927751) (lf 122609640030288) (lf 7449927751) (lf 7449927751)) (node (lf 3260675) (lf 9002902921859335503928) (lf 3260675) (lf 3260675))) (node (node (lf 303139) (lf 1135020366734786638) (lf 303139) (lf 303139)) (node (lf 58829979639883) (lf 122604673597448) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726061) (lf 1044912086343516172) (lf 15906726061) (lf 15906726061)) (lf 3440955)) (node (node (lf 8633913991695816810658) (lf 1080943083460100112) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16443449541) (lf 1004411579695415334) (lf 16443449541) (lf 16443449541)) (node (lf 8121131123) (lf 129749620490276) (lf 8121131123) (lf 8121131123)) (lf 3506535)))) (node (node (node (node (lf 4630585349) (lf 3228021) (lf 4630585349) (lf 4630585349)) (node (lf 103365704237196) (lf 864793387331960860) (lf 103365704237196) (lf 103365704237196)) (node (lf 9076798001593970114710) (lf 1004423674591936554) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393817) (lf 9002812839971183280166) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 11745222795) (lf 13087211548) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136297) (lf 819749698234925100) (lf 66524279136297) (lf 66524279136297)) (node (lf 843877) (lf 1062972119954849848) (lf 843877) (lf 843877)) (node (lf 1007711) (lf 120959433146436) (lf 1007711) (lf 1007711))) (node (node (lf 51129237069837) (lf 981891933633462330) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564859) (lf 9298167925027583557696) (lf 1564859) (lf 1564859)) (node (lf 66528037642281) (lf 8559919828922833928200) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522833) (lf 8707836083671761879100) (lf 3522833) (lf 3522833))) (node (node (lf 6715398561535624495238) (lf 1135039060579942512) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14832672909) (lf 1004418174752014344) (lf 14832672909) (lf 14832672909)) (node (lf 16175194343) (lf 8560117989505461846028) (lf 16175194343) (lf 16175194343)) (lf 3260743))) (node (node (node (lf 13355901063) (lf 3506557) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260750) (lf 1135024762163740700) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 104576584825608357357895706) (lf 13557555274) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 11409162282) (lf 8255135803) (lf 8255135803))) (node (node (lf 720655664502898824) (lf 1080971124227833896) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 103916399648939) (lf 8265123224305089069100) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925315) (lf 122608700489796) (lf 1925315) (lf 1925315)) (node (lf 2023615) (lf 15570108496) (lf 2023615) (lf 2023615))) (node (node (lf 1319063) (lf 105564055994432) (lf 1319063) (lf 1319063)) (node (lf 1597507) (lf 138553095848026) (lf 1597507) (lf 1597507)) (node (lf 7315742795) (lf 9002758780282980319240) (lf 7315742795) (lf 7315742795)) (node (lf 3227941) (lf 9003074085033454960744) (lf 3227941) (lf 3227941))) (node (node (lf 10920940896786378440740) (lf 6862945479326081286160) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 999912930287337614) (lf 1004421473555382284) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577380161132188991568) (lf 12616957988) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3342673))) (node (node (node (lf 2885902347) (lf 837759150552727568) (lf 2885902347) (lf 2885902347)) (node (lf 7852236851) (lf 774711502937882664) (lf 7852236851) (lf 7852236851)) (node (lf 15101305051) (lf 15570821224) (lf 15101305051) (lf 15101305051)) (node (lf 68727329366109) (lf 103366038880306) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1499287) (lf 1008900885470511148) (lf 1499287) (lf 1499287)) (node (lf 68723839311931) (lf 131953073193006) (lf 68723839311931) (lf 68723839311931)) (node (lf 6778560549) (lf 1062972120894373958) (lf 6778560549) (lf 6778560549)) (node (lf 17249050865) (lf 7969822200036403380274) (lf 17249050865) (lf 17249050865))) (node (node (lf 4362346525) (lf 1597560) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504854511682) (lf 1135026961187274842) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727060930661) (lf 7969822176946659196936) (lf 68727060930661) (lf 68727060930661)) (lf 3408175)) (node (node (lf 58827831894059) (lf 117657408552976) (lf 58827831894059) (lf 58827831894059)) (node (lf 12470512451469747699730) (lf 122610042732580) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255332403) (lf 990893079265738788) (lf 8255332403) (lf 8255332403)) (lf 3408225))) (node (node (node (lf 24740957921293) (lf 107214597963804) (lf 24740957921293) (lf 24740957921293)) (node (lf 101717107957911) (lf 131952670539816) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827023) (lf 1004421476105519154) (lf 1827023) (lf 1827023)) (node (lf 139104664527069) (lf 120958627840056) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1777849) (lf 963870386754863158) (lf 1777849) (lf 1777849)) (node (lf 68723570745373) (lf 138550679928886) (lf 68723570745373) (lf 68723570745373)) (node (lf 108203214782563847118569510) (lf 134153237332048) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3326211) (lf 972878680488017976) (lf 3326211) (lf 3326211))) (node (node (lf 1368227) (lf 117660831383638) (lf 1368227) (lf 1368227)) (node (lf 12175328513094792527882) (lf 12818907144) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980517101) (lf 6936741460621285212172) (lf 16980517101) (lf 16980517101)) (lf 3375425)) (node (node (lf 1417261) (lf 819747494782369820) (lf 1417261) (lf 1417261)) (node (lf 2007261) (lf 1004421475300212774) (lf 2007261) (lf 2007261)) (node (lf 16980549875) (lf 1099005860212703268) (lf 16980549875) (lf 16980549875)) (lf 3309929))))) (node (node (node (node (node (lf 155655) (lf 3309933) (lf 155655) (lf 155655)) (node (lf 59927477723179) (lf 92367030124572) (lf 59927477723179) (lf 59927477723179)) (node (lf 65426915254343) (lf 14966669354) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121147479) (lf 101166210285606) (lf 8121147479) (lf 8121147479))) (node (node (lf 11610988683) (lf 1597468) (lf 11610988683) (lf 11610988683)) (node (lf 7010591510958326464662) (lf 8265123222106065813544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287299617) (lf 1099000916571226162) (lf 53332287299617) (lf 53332287299617)) (node (lf 9445872513900345131196) (lf 108864268189756) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 972878685320429704) (lf 1080963977066709046) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105565801365676) (lf 131953878499386) (lf 105565801365676) (lf 105565801365676)) (node (lf 16040911047) (lf 1099000918718709842) (lf 16040911047) (lf 16040911047)) (node (lf 3293449) (lf 8560280143281303289912) (lf 3293449) (lf 3293449))) (node (node (lf 1368103) (lf 1080983770423492698) (lf 1368103) (lf 1368103)) (node (lf 15772377291) (lf 1004403881100640264) (lf 15772377291) (lf 15772377291)) (node (lf 16980484269) (lf 107761535320076) (lf 16980484269) (lf 16980484269)) (lf 3522881))) (node (node (node (lf 1543577607) (lf 3408249) (lf 1543577607) (lf 1543577607)) (node (lf 1433647) (lf 1008911876090232860) (lf 1433647) (lf 1433647)) (node (lf 189124053770326) (lf 12819300408) (lf 189124053770326) (lf 189124053770326)) (node (lf 66527500640313) (lf 8117414160427787976742) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7600842263877932630150) (lf 819747502097350696) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 106115288719529) (lf 8265006130714777223212) (lf 106115288719529) (lf 106115288719529)) (node (lf 106994141370981130044981282) (lf 891817742196850748) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105595) (lf 118760544075846) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280076) (lf 107214866939962) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705601592) (lf 131955220676686) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 132506789404841) (lf 846751500763168776) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391773) (lf 9002983993249698086980) (lf 3391773) (lf 3391773))) (node (node (lf 1384489) (lf 819734300642738192) (lf 1384489) (lf 1384489)) (node (lf 129755929673868) (lf 1062972116733624328) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040911055) (lf 11140382756) (lf 16040911055) (lf 16040911055)) (lf 3244363))) (node (node (node (lf 1188959098322862084) (lf 3539327) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3691405331) (lf 123153356161052) (lf 3691405331) (lf 3691405331)) (node (lf 9224371956933029675162) (lf 778320) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315739) (lf 134151828045866) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570224147) (lf 819749701120606252) (lf 5570224147) (lf 5570224147)) (node (lf 138001394393243) (lf 8855256906177794457646) (lf 138001394393243) (lf 138001394393243)) (node (lf 8929278100447367282850) (lf 1099000917779185732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105473) (lf 120960775323736) (lf 2105473) (lf 2105473))) (node (node (lf 1269903) (lf 14631067738) (lf 1269903) (lf 1269903)) (node (lf 1614019) (lf 138554572243056) (lf 1614019) (lf 1614019)) (node (lf 15906726091) (lf 103363220307976) (lf 15906726091) (lf 15906726091)) (lf 3309863)) (node (node (lf 128105521160329) (lf 756683910288834576) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750412305) (lf 122607492284452) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507124990184) (lf 14093533220) (lf 132507124990184) (lf 132507124990184)) (lf 3211609))) (node (node (node (lf 11476770955) (lf 963859940119330832) (lf 11476770955) (lf 11476770955)) (node (lf 7852236837) (lf 8264961092519480180776) (lf 7852236837) (lf 7852236837)) (node (lf 16980386013) (lf 15839518828) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658288700) (lf 120958225186866) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237129) (lf 107213927415852) (lf 1237129) (lf 1237129)) (node (lf 68723570860077) (lf 9298167915131978907694) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906676933) (lf 1004418179181199434) (lf 15906676933) (lf 15906676933)) (node (lf 17248821441) (lf 9002983983354093436978) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319057) (lf 963883583041880142) (lf 1319057) (lf 1319057)) (node (lf 118211393151111) (lf 122607492390962) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314407980) (lf 9003056017858387312648) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3375413)) (node (node (lf 96218878664843) (lf 138548129792016) (lf 96218878664843) (lf 96218878664843)) (node (lf 1089990970954113218) (lf 1004396186532397094) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880275) (lf 990895278289027108) (lf 16577880275) (lf 16577880275)) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 1335431) (lf 1335431)) (node (lf 59926403915789) (lf 981879282806915100) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311441649815) (lf 891817740988891178) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 11140726822) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154255887) (lf 119857706909724) (lf 3154255887) (lf 3154255887)) (node (lf 9076653868811560468630) (lf 9298167911833444024360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106390194929471083827036192) (lf 1004411580903374904) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 9445872510601273245884) (lf 120958896275516) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6107144219) (lf 1135014320695902262) (lf 6107144219) (lf 6107144219)) (node (lf 138551150198956) (lf 117660629778496) (lf 138551150198956) (lf 138551150198956)) (node (lf 15503777959) (lf 1099000919121363032) (lf 15503777959) (lf 15503777959)) (node (lf 3244301) (lf 882808886426894396) (lf 3244301) (lf 3244301))) (node (node (lf 88859811084653856798556166) (lf 1080987068958376032) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832722117) (lf 1004410478170505224) (lf 14832722117) (lf 14832722117)) (node (lf 7584211047) (lf 118756651761676) (lf 7584211047) (lf 7584211047)) (lf 3227973))) (node (node (node (lf 9597689991) (lf 3539321) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 14630469660) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1843417) (lf 14966816828) (lf 1843417) (lf 1843417)) (node (lf 113643749955258445145505848) (lf 8560280133385698639910) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 44532435656717) (lf 11275624488) (lf 44532435656717) (lf 44532435656717)) (node (lf 105565532897448) (lf 117659287601196) (lf 105565532897448) (lf 105565532897448)) (node (lf 1876163) (lf 1004421476776607804) (lf 1876163) (lf 1876163)) (node (lf 2105535) (lf 134153707094086) (lf 2105535) (lf 2105535))) (node (node (lf 221199) (lf 12886237248) (lf 221199) (lf 221199)) (node (lf 106115557171361) (lf 123159664394326) (lf 106115557171361) (lf 106115557171361)) (node (lf 1080992019110461608) (lf 990866690986508296) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359007) (lf 9002983996548232970314) (lf 3359007) (lf 3359007))) (node (node (lf 31338833174537) (lf 981863889643995152) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 1004393985764278284) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 1044926379994693668) (lf 1974385) (lf 1974385)) (lf 3359055))) (node (node (node (lf 9731907719) (lf 113260637044803) (lf 9731907719) (lf 9731907719)) (node (lf 1089973376620322978) (lf 6862963506918730334248) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725987057755) (lf 14497079384) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 8117414162626811232298) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237015) (lf 11544059948) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 837765196256067630) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258181) (lf 122608834707526) (lf 7047258181) (lf 7047258181)) (node (lf 8658067521) (lf 127558113624156) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564823) (lf 16107044899) (lf 1564823) (lf 1564823)) (node (lf 1613893) (lf 1080977168320561230) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 115457848393736) (lf 16846250155) (lf 16846250155)) (lf 3457321)) (node (node (lf 1044936279962468488) (lf 783705508053106704) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1513262256791076880) (lf 107764957872164) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1990771) (lf 15838576676) (lf 1990771) (lf 1990771)) (lf 3391835))) (node (node (node (lf 11476885643) (lf 89619862323216) (lf 11476885643) (lf 11476885643)) (node (lf 30239992635415) (lf 105564391079976) (lf 30239992635415) (lf 30239992635415)) (node (lf 794719) (lf 860290894866645042) (lf 794719) (lf 794719)) (node (lf 139105067245805) (lf 103366441533496) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14563860617) (lf 13087653934) (lf 14563860617) (lf 14563860617)) (node (lf 8389140541) (lf 105565330604086) (lf 8389140541) (lf 8389140541)) (node (lf 7986815079) (lf 1062960569982378058) (lf 7986815079) (lf 7986815079)) (node (lf 3195139) (lf 9002857885863061717048) (lf 3195139) (lf 3195139))) (node (node (lf 15100813457) (lf 1080977171206242382) (lf 15100813457) (lf 15100813457)) (node (lf 1035945575395639430) (lf 1004379691844468744) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177963) (lf 846753699786424332) (lf 16175177963) (lf 16175177963)) (lf 3506487)) (node (node (lf 102816082649227) (lf 9298140877041540218896) (lf 102816082649227) (lf 102816082649227)) (node (lf 1728709) (lf 1004403883113906214) (lf 1728709) (lf 1728709)) (node (lf 16309182643) (lf 1062957271447273508) (lf 16309182643) (lf 16309182643)) (lf 3309923)))) (node (node (node (node (lf 106663500660870) (lf 3539313) (lf 106663500660870) (lf 106663500660870)) (node (lf 130304812884139) (lf 1008901980485435420) (lf 130304812884139) (lf 130304812884139)) (node (lf 8191327264458147414166) (lf 105014769614890) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781943) (lf 129753513033766) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956871) (lf 131952334995484) (lf 9731956871) (lf 9731956871)) (node (lf 8120639543) (lf 7084369473998944649260) (lf 8120639543) (lf 8120639543)) (node (lf 9445746397716005191840) (lf 972882535221231672) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1056863) (lf 108864805060676) (lf 1056863) (lf 1056863))) (node (node (lf 14698111115) (lf 927848738104918074) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 12885884992) (lf 516151) (lf 516151)) (node (lf 62129454243881) (lf 76974940848136) (lf 62129454243881) (lf 62129454243881)) (node (lf 3408145) (lf 7969939299124273365052) (lf 3408145) (lf 3408145))) (node (node (lf 100616656707719) (lf 1135030264486920288) (lf 100616656707719) (lf 100616656707719)) (node (lf 14832722061) (lf 105012487913480) (lf 14832722061) (lf 14832722061)) (node (lf 7449927727) (lf 134149814779916) (lf 7449927727) (lf 7449927727)) (lf 3162439))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 16912449564) (lf 131403384938639) (lf 131403384938639)) (node (lf 51133398212635) (lf 13289119814) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615675) (lf 107763548586026) (lf 8389615675) (lf 8389615675))) (node (node (lf 79724190736521) (lf 1008898686447255592) (lf 79724190736521) (lf 79724190736521)) (node (lf 67623924949035) (lf 11543707692) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892547) (lf 891820491177246788) (lf 1892547) (lf 1892547)) (node (lf 2056383) (lf 14093533264) (lf 2056383) (lf 2056383))) (node (node (lf 778255) (lf 981890282822516800) (lf 778255) (lf 778255)) (node (lf 9445602264933595545760) (lf 123159932829786) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925227) (lf 6789149491433807593480) (lf 1925227) (lf 1925227)) (node (lf 3522847) (lf 1099005860212703312) (lf 3522847) (lf 3522847))) (node (node (lf 57728185999397) (lf 1134986279256293392) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405532717255) (lf 1004403881369075724) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577312605488510992464) (lf 93463857414180) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3539279))) (node (node (node (lf 1138699) (lf 756694357259911184) (lf 1138699) (lf 1138699)) (node (lf 3825623077) (lf 8043555127638289121320) (lf 3825623077) (lf 3825623077)) (node (lf 1567320846489067610) (lf 14764728412) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727732084829) (lf 8117540263416377835562) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 5838921751) (lf 963864889196724268) (lf 5838921751) (lf 5838921751)) (node (lf 4362575931) (lf 117659421818926) (lf 4362575931) (lf 4362575931)) (node (lf 7315693605) (lf 1044943972181205062) (lf 7315693605) (lf 7315693605)) (node (lf 8657969249) (lf 134155988795496) (lf 8657969249) (lf 8657969249))) (node (node (lf 8191210140627507527822) (lf 983075) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1459221259480481796) (lf 8855446081551400173658) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930667) (lf 129751499767816) (lf 68727060930667) (lf 68727060930667)) (lf 3326251)) (node (node (lf 32438747504683) (lf 8265006115321614434320) (lf 32438747504683) (lf 32438747504683)) (node (lf 63228026216531) (lf 122609103093796) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679219) (lf 1098976173398310948) (lf 7852679219) (lf 7852679219)) (lf 3277149))) (node (node (node (lf 1155085) (lf 94568939094044) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 117659019165736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843423) (lf 1004411580500721714) (lf 1843423) (lf 1843423)) (node (lf 141304224719085) (lf 12348686392) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1777825) (lf 13087719478) (lf 1777825) (lf 1777825)) (node (lf 4094009373) (lf 123157516910646) (lf 4094009373) (lf 4094009373)) (node (lf 7986798663) (lf 122610042732624) (lf 7986798663) (lf 7986798663)) (node (lf 3285391) (lf 7969903268128231079992) (lf 3285391) (lf 3285391))) (node (node (lf 319523) (lf 1135020368882270286) (lf 319523) (lf 319523)) (node (lf 50033081278475) (lf 1004393985495842824) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104396091621) (lf 91268860657676) (lf 139104396091621) (lf 139104396091621)) (lf 3473723)) (node (node (lf 8633859947400709554314) (lf 9298239956233342550032) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1777861) (lf 1004413778718703654) (lf 1777861) (lf 1777861)) (node (lf 8389566579) (lf 1098997064119549988) (lf 8389566579) (lf 8389566579)) (lf 3178857)))) (node (node (node (node (lf 2483134469) (lf 3277173) (lf 2483134469) (lf 2483134469)) (node (lf 129754989961386) (lf 12482723868) (lf 129754989961386) (lf 129754989961386)) (node (lf 1777753) (lf 1062972119015325738) (lf 1777753) (lf 1777753)) (node (lf 70926621122649) (lf 6936804525309719674918) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 13892706443) (lf 138549404860444) (lf 13892706443) (lf 13892706443)) (node (lf 4362543145) (lf 7084387488397454164012) (lf 4362543145) (lf 4362543145)) (node (lf 876645) (lf 1098983324787834936) (lf 876645) (lf 876645)) (node (lf 974959) (lf 127556503011396) (lf 974959) (lf 974959))) (node (node (lf 51131384569869) (lf 1008908582051905594) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564855) (lf 1135012667536113728) (lf 1564855) (lf 1564855)) (node (lf 13282160193960349040680) (lf 747672307484622856) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3424531) (lf 9002983988851651575868) (lf 3424531) (lf 3424531))) (node (node (lf 8486322024707362447522) (lf 138549404860536) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15906414733) (lf 1004421473286946824) (lf 15906414733) (lf 15906414733)) (node (lf 16175194319) (lf 9002839847275296391180) (lf 16175194319) (lf 16175194319)) (lf 3293511))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664227982) (lf 1008926169741606940) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510733373595) (lf 13556768842) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 118758665027626) (lf 16980599027) (lf 16980599027))) (node (node (lf 79724123619464) (lf 92367030345768) (lf 79724123619464) (lf 79724123619464)) (node (lf 103916399648923) (lf 8855419034664868462636) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925283) (lf 1004418178778546244) (lf 1925283) (lf 1925283)) (node (lf 1958111) (lf 15838576720) (lf 1958111) (lf 1958111))) (node (node (lf 1319055) (lf 1135012670153392192) (lf 1319055) (lf 1319055)) (node (lf 565315) (lf 131956428636256) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 93467615510536) (lf 7315742763) (lf 7315742763)) (lf 3260709)) (node (node (lf 10920940896786378440712) (lf 7084306408210998558736) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1071978770998050958) (lf 1099000914021089292) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 132507192107241) (lf 13153894436) (lf 132507192107241) (lf 132507192107241)) (lf 3162451))) (node (node (node (lf 5033517067) (lf 864780748316999696) (lf 5033517067) (lf 5033517067)) (node (lf 7852154917) (lf 9297933724652820332584) (lf 7852154917) (lf 7852154917)) (node (lf 1810651) (lf 15570108511) (lf 1810651) (lf 1810651)) (node (lf 68727329366077) (lf 107764085456946) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1761431) (lf 1008913530458210348) (lf 1761431) (lf 1761431)) (node (lf 4094124077) (lf 11677925422) (lf 4094124077) (lf 4094124077)) (node (lf 15906709733) (lf 1098987173548294214) (lf 15906709733) (lf 15906709733)) (node (lf 17249050849) (lf 9002839868166017318962) (lf 17249050849) (lf 17249050849))) (node (node (lf 6509830173) (lf 16912449571) (lf 6509830173) (lf 6509830173)) (node (lf 12027664488512300269574) (lf 1080987063925211232) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68727060930605) (lf 8560117987306438590472) (lf 68727060930605) (lf 68727060930605)) (lf 3440943)) (node (node (lf 90068884532267570048622626) (lf 119856431841296) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12470512453668770955282) (lf 122610311200804) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7718199347) (lf 1044936275599491108) (lf 7718199347) (lf 7718199347)) (lf 3440993))) (node (node (node (lf 9887652990688889487364) (lf 102265520603164) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 135802102669491) (lf 11275272232) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843297) (lf 1004423675128807474) (lf 1843297) (lf 1843297)) (node (lf 139104664527037) (lf 127555697705016) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12416458889) (lf 981884785264377910) (lf 12416458889) (lf 12416458889)) (node (lf 106115557187757) (lf 105565599039546) (lf 106115557187757) (lf 106115557187757)) (node (lf 16040927463) (lf 972892974609006674) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 990893079265935416) (lf 3350935) (lf 3350935))) (node (node (lf 1400995) (lf 1135024766928781398) (lf 1400995) (lf 1400995)) (node (lf 12175328519691862294538) (lf 14966390792) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104396091565) (lf 765688907835981836) (lf 139104396091565) (lf 139104396091565)) (lf 3408193)) (node (node (lf 33538124898341) (lf 864783491727163420) (lf 33538124898341) (lf 33538124898341)) (node (lf 2007237) (lf 1004423674323501094) (lf 2007237) (lf 2007237)) (node (lf 16980549861) (lf 1099008059235991588) (lf 16980549861) (lf 16980549861)) (lf 3342697))))))
set_option maxRecDepth 524288 in
private def p28509 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf02144c31f05110a3618f828c851f0c7c14742d3863a0b4a166c31d05990b2e18e82ca834705f40d1419f82fa067a0d2c17d034907e60bf81f8849b0604126425183020942836c34d07cd06760be819c86df0d241b7441d88f6107220dc47b0835106623d8418850f0c7c143428b863e0a2a127c181049d094e0c0825283f705fc0fd437186920dc21b6c34906d90da61a4836886d70d241b5441588f6105220bc47b082d0cd618d8334866f0c6c19b433386360cca24bc477092d415e2cf8af0889711e4225444788f2111a222c4790889112623c8448892b11dc24a449388ee124a24cc477093140d61a49056a03305fc80c44c5898a40d27c1c47b1f053ed60c08fb49f170c7c7c5456782fa159a835c4e10c0141a62d085caa0cf030c01b81a0847b06740d18509047941966e8865d1b951cc63988138a0c712d4300474d90561d323b6c82b0ed9418601b8156a0bf16842e2505d82ce030a410c7931041416e0b48338a0b300dc82a81a0846f1b1411b8156a0af00fc2878370a0ab028404e801686af0cfc1ab5053896e00440d0505188de1b6c245504f864202647bd504d822e02540ab504b89be14c2824c15f0fce0494396c7890e5940de0b29036a08f1914166448f88de123a822c5050a61410e2ce859b098d410618f80dd050d40fe3ef8829905620a281ec5050a5940ee35486b10d0940e636e857f0d0d40de23786db09163f0c1955035896e00440d142cf863a0b3a3abc77b0ead40ce81790318066068a817c50d0a121b12816c2111ad140ae32282ce9f731b747dc50298dc20cda813c4f100564096290804b20471ff4383c7d90e0d40860b38106a03f0374146501d8692140c1b64f6982fa14140cf475b9ed21d6a37fc08f045d176e27c85db04e2129c0c886ff0fe10b4618e82d0a0370c7432282d0a033154403981f8a02f1b242fc8666847f0c8411f5015899e1482809c23b0b5316a42d284c6a023100c213500f82f201640f1433b8dce0cea806c4cf06ad402e6a280ad1b05402606f84189ec30d0c2a08f61200d0d560108354a00f05e402f81e28f271f643c9500582760514083500389ca19fc3005001896612d43284f4d8a1e3d327ffc31b0dce05c419b4ffd8dc21a2a7fdc6e702e20ce27fcc5930632023c116480f906e20e44074ff7813203027fac6e106713fce2c9855f0b713fc636783289fdf11bc36b83cb09193fb60b683389e570cfc1aac4d506a9126e1a4847d08f60dc20f0c6e70935031602f81e0817f031409f80be893711dc0b8849a9be337c426d84d71e5537c66f784d31be13fae6df81ab1c1509de18b82769fd300741aa80471fcf1c0c3c64fc186263f027f2c01d06a93f8e3be8fe190861d6a7efc7dd1fbb20e43934fdb82d23f6606f81069faf1b5c2378591076a16ec7b487ae8c7f190431f84c69fab05b404c80c29fa7371470781ab1a9906860be81a09e9b05f47a64fd186360cea7e7c16d01893f36087843c9f97164c2dd4fc98b26062411743bf88fa02941df4fc78c8e0f942234fc588de05947e0848d1f871e143f1c7e50fc53f060b2832c9f7f03740b482a9020d3ef631e811305713eee18e864d1f73166c3624fb788f20c7432786c49f6b17bc1284fb3813205b405d4f95894e3e542b44fb189f600b41b14faf830a3eb60248fab8e761c0e41987029f5316842e44fa78056012a378c78d00561bc4381804a9f4b19143624fa38dba1a127d0c8050e793e7e0dc81849f3b19742b44f9b803202b403f4f998dda1e2a7cbc4a71f2b200441887e89f2716cc7c8c53d0ac93e3e1aa85691f1b1e3c402c82510093e2e30c80e505153e260328f888f471e8c418878a9f13018c7c3c0f301ce055a7c2c5ed0c9e094a7c1c61901ca10627c0c0810f4620c43864f7f8b3e17227bec13f027a08fc35c828c9ef7168411f4f798c86111a7bbc067011515ae23b849a8acf14140e182810076068a24fc56b093e159a7bac0f50b9b03a40ab45c78b8e1aac2e64f738a7a15a27b8c4a10a3d0efe2d583be9edf0c8411e468f88fa16ac1e1468d8d1a1a9c3474deb830237aa3a4c47d077d1bfe37f87489edb1d1c3cfc7d90f3d3dae35285bb10823da6421880c8f2f20c43d146ed8dda1e5a3a8c8310ea11e663cc87a49ec714fc7b14e5581be055a3e0c53f0a7a395237bc6f70f813d9e29087f98de21fe27b2c521094617ea3ccc6f10f313d8e40085689ec30df437d87549ebf15a43d5c7a31062200211cc32104711bee37d87aa8e8b20c43a24753904a1d4a7aec4f30a413d6e2fd84250c5d3d663f0871990261c627abc0e3002d3d5607080169ea7036c00b433986360ce27a8c08f01693d3e2e484df0b953d3601f81a295e311e41c083be94d31dc4421883486570c4c19540b180fa02c2531ca6305420a4c14f8a6894c7298c578829514e5298e14b82a314c53d2e6bd820f1c893b966b48dcf041236ca76fc20f1b2d37ae2f282509baf05f400884b7034906160ba81849bab05f425a824b0349374e6e98edf1baa37ac12b8ee49ba7374c131825504c2375a7a4cf4904c609846e84dd584b209946ea4f479b7a097c72e4edf9e8e374e76f825d04ce374a76fcde104b63b7a7a4cdbb04ce3a0a7a3cdd91db6097c7774f45806e00ec0ab4353867e0d4a7a1c211040e35ea7a0c207041a36ca79fc1650651) (ReplayFast.packedGroup 6 0x1c643f8913b9ff244ec059514b8d521ac434551498e2620228a3c1d71c69451630886c4a28716641d951418c920b3c2f4c5e90d8944fe3728338a27b1664116513b841216e289cc7f90e751c8e3c287e3091d1bee37d8722a26f1934168513587c2111c3588418a267023c2c98fe8a2630bd4367832aa25f023c059512d88aa1b34246512b8dc2416a894d05b03ca1a9c35582d1028e43aa893c7e10fe21c643ed8fe1011e164c7e586ff036602d2881c2f52205449608691238c6e0aea890c6e30931447e2a481f4a22b168404c85cb222a030a72ac47b1ca944763679118a2371b942e55119865619a488bc7ef0efd44560e28f7aa12f425c2dc50738dae41cc7f7511386e60eca887c07d221d169611c823f0b4a07e2863c643218d44463a18794a21f023c0eb80b31ff244367f08714a1371b7c0b7909aa2173d54146510981260ed2865c6df2195441e2b4804b0e122022882c455215d440e0ae845521e9440637290e2a1ff193c22550e382d2438a085c10b024942be0af83cb00fa3fbc85787e1025e1c6405940838106005a87ec053017d43ee2c085c6a1f3014c87bc167017543d61e590a8a1e7037414550a58b224292878c6e702e2438a877c08f21db0cac85a80b2a1d3164c87450eb83ca3dba874d0bb102e16e2873c6e308ca4262872cfdd0e61438e1568fd0a1c31cb441f4d7f841e35fa86fc1130c7a0aea86ec12720fa02ca86dc5fd0d094366089843ca1af059c06050d580660682869c59f01363dfc06083990e914346839848ca19f1b8c84350cd8a0a0682865c4692111432628183baa18f0f8422150c58b220eca861c10f08a618d421e50c18702112285fcfa10ad142be0af90aea17b20542dd46958232193c22445bd811203022dbc5bd0d2a16da85dc15d21731b6419550b78136030285ac71b0f0942ce04c8f6ea1631b6c19550af9fde42b67ef8126a157026484650a98db60cac853cfc30919429604883b2a147026c82b50a189c214c284fc7f10b75427604483aca13711a424c48178f0e205a84cc16f0931425e847848ea12b404c02a5093885e15aa848c48d211f1f8c40a508d8b423dba845c5ab1edd42260b58498a10f10bc842c16b0ad5420e2cc822ea103138c2818530a0ff02d47f2cfe50b7541f638c8728a0f71bdc3c8507985fe094a83bc6350875203e4078668a0eb053408350738cd241c63f787dca0df3fbc82ccf59016941360d98dcc86770c6c19d503386ae1e4c391502d8eae1cba80fc70b0fb5404e017803102ad403637c87229fe705a47e84ff182721faa7f4c0b30b723f9638e88169faf167c1e04fcd87d63e0a7e2cdbf09b237427dcc6cd08aa122a7cec7f10b713e3e2d0823a9efb17bc1294f658cce134c3344237864208da7b0c33f1f1d3d462668f64847b05f411e4f3f863e407a2edc1770bb5211e1909012908b05f48194843867e3fa2420c17d20b120e63658ff2906f134c7ce483386263f12418c3c51fad02c60ad80b0905711e48264825803a403240fc6411f71204e02f8f609023083481646ff86321bfa405c3131fe11fd619f8fe4818b150406247f38dca17223f2c4711f991f660a08f7c865b0c4c196422d863208b20efc17903bd078e0bc81e28fa305847a8448d88de12321aec34106b90d8e1a0836284f30c5c13c419182ee06420c6c1770319063e0bb818e845f0c64117437d86860df23c4c3131e7d0ca61898328864f0c4c193432586260c921a8c33f06a10f761a283dc86bf0d041af436186820d821edc34507b510f6238843c876711d41d9471f8f121c7a3c3c7890f0d1d963c487648e3b1e2438e41398fca04e2066c7e501991cae3f2872a8f6b1f943da477b8fca1f4238dc7e50e3503663bd80d880171dec00547438ef61d0a389c77b0e251c263bd87088df31f6437c47cb8fb21f2a388c7d90e211f0e3ec87c28fe3204c40847b390261eca3b0c8130ec11d3e409874e89fb20ac27e46fd90561bf23f7c839106d1f3e41c87ce8ee720e43b9476990721da23acc8390eb11fa642187e88e17210c38547cd90861f323d7c8430f5d1dc642187708ed7210c3b547ed9016207a3ebc80b0fad1f2640587c88f7720943dd47a7904a1e9a387c8250e1d1f1e41987c68f7320cc3dc473390621cca375c8310dd51efe41887be8d4b211c35247eb908a1a923f4c8410d4913f63f984fc8e6f1fd427e44a78fda129a39ac7eb094d1cce3f484a68e5f1fc425347238fde129a09cc73502711c8639981388e3f1cdc09c470b8e5e04e206cc72301b1033639080cc8dfb1c7c06640618e160182005c6fd00151be637c800a8deb1bd400546f38de6002a377c6ef00151bae375800a8e4f057c237848d0fba20e4393810d02490ae618a82b885770c5415d443b88e210ea1dac47507690dee1a1837a86ff0d0c1bf437986860de21efc34507bd122e237848a891311bc244505182ca4142823c31d208d3de623c8f78a0530c6c814433b82e20cea818c17d2061402623d9008a0570c748154fef82c63fba7e0c6db1f81401e2a090069fef05b47fb43e78bde0f9a7c2c1811f093ef618a8fbc9f630d047d84fc788f23f1a7bdc3211ef508ee190823a84830c8412043c388fa0f0a0f9c17f03e507de0bf81f683eb05fc0fa444388f2110a1c6c34b07190ef623e83bc877711f41dd43c188fa)) (q (ReplayFast.packedGroup 6 0x147a8a4c08122923dca935c79906f949a63aa8711247149965f481fd191230c46318c05073e08045d9524b8cba3d82916c31f17d20c847b481c3029e05040e2923b18622fa418f83211ed207145be8bc309ba0c7c5f483211ed207149168505034a00940d38c80a45b008c00e8b70a05b0fe40834fe7897607ea688c01d06ae3f9c0244cc58a9207ea659c541205a401a653c7091f4d328e3a881e299130c7418f832103ea492c0f94c738e0e3e9a637d2270eb61bfa604c4b5033d2f3e25d860097030c7418d926317022f3c639926504b633146378ca297032f0c9338b8104b6095c6048cb3194e322418e831b06153226011924f1911329e011924f0cfe32266538c8906ae1bc45c48cdf838248aa659cc090046493c66f8c9f24d207045d48c858056320692c83569813069c9158c091a2206e45d44c09863a0c6c6048cb318df19fc1854c0983722df25c0d263190a320460481a7037248ac5c04c09a43a0c7418d81fd247a30240ff922d18dd49a618f831b055d499e931825f184549965e7825f18e5498e18e831f0499498603381faa4bf016403f46b78d6e0c74360831f064207f492e84b30aa6069400681f2a4bb0c7419081fd040607d460246f180361bc265ac31d0636061412d81fd060e32d292dc55100e607ea92cc79524af1c2402547358e6a148292ac54106f9494e0568c449f573eac0c25027899a1884813525188ea024c09c524f863e0c84926c50f007e0692925c4b3001a0692920c05b24810d76278835ca49316cc2b25247806a0dba922c05f0a820dfa921c79306ad49063a08711010148fe3b286a4a46b0c741909234a47b0c74190911ea4770fdc083523980b2020291bc70f0e7948d603381f2a46713c40158362a463177c06583dca45f0c7418d85690ca60c2a916c67f061148ae18f8321245300cc0ce52278b2616e2912c2ef1015488e18a86370fd1488617182ef15fd487e36c90ed82c243b24edd21f13b62c941e489e093b70f2c1e289daa43f278c59383c7167d48760118351222344440c245ed82fe05f411d45e98bda17a290dc6370cd1462e00b9055231548663719098a42f05ac06f84970d52106a0b7c16f242b1b8c2b55213827e1d228a1c093228548460b48332a41f00a400e804b241b3f9c1a9520b8232193c22351b18d9a46c2904c095012e005a85ad0b50659481e0868637057146660b89198a40b185c14752038d9a113c246520182c60f1c8b1512585fa075c89251ff88aa049a8fec1b51b9947ee26e8356a0e341c433651f99b9e06dc76a51f79a8a39fc0dc8dba8b6b1f7c3f088290fe218bc34f85b4a3eb019c0bf801693e327c45a251f3878a28ca856c15f021e1144856848aa29f057c8a74ac1a3e22b0478486271e1b364c1078dcc9e13360c1078dba95833b543138e809427284c78486251e79284e31086271e19283e5078ac108a2284a507c44f08aa283a8f8cdc91d96083c6c751ef81ca1072868c63521a13b7e6e88edf1db145d6303862a969f27945a283c916512d3635386490c9a3d3c26349f583ee168c8ba49f1878a2ca24f4c9e916be27d41e38b4e93d327a41e583c9169927a64f883c513d147b62d580a50781208626c8357104217ea8f5c201178547a66de8d85040238d28d4c0d72351479e16c81d721bd47961e58b40a3c709346e951e185760cac8efc7730efd477603391db8a9207da858c1652161436631e90d8a3b32d048ebc9e5078e2ca28c8c1611ff21b647f0877d0659453e086863d08a20aec8c881268a6b1fa48a745338a6612a429a51d58122056c1e3912d1eb33d64059515f8dae058c8af51d381ae183c09c876f04ed4746050819b047d1c8639080b2a39f0f8420c51cd89ca18028e5c029032147262d591aaa38f08e40a6828ea38b153c0fc51c38c6a19a28e0d191024946fe12f8d58a37b1ac47c2828a8f671ecc3f051bb8c26094a8dcc2451f7946de12282b8a36b039420d51b381be106a8d8c48b20e2199a868c6cd21a146be82a823ea34f469c1f086b1088d46b61a6834b088946ae052823ea353183c13b51a787c2111420c83891ead46961df90192115468e1c481170891467e8cf91a19ea6041a8cfc051002d46561c09194a33b1b2c0ad855f00fa3fa28cdc71f0f6d46663738498a32f10ac20d51958d4e1aac2249193828e1d228c2c2a71fa21aa43559184a1c3438409351918e561de28c7c6e72125463622e84989f3b157c1e586cd1fde41cc3f0869b1f391c9e22a8726a317079c7b75189857610f43bd87789be709946f95187828e112239ac7f90e691bee1da83b309e21bec1bf5185832608fc0a6828ca3070f847c151818a1e00fc1b7517f87c20dba8bec111057144a617f9128a1170294845517b80fe1c4c3ca51798ff21e328a0c31d2281404e8098016a2ef051c06151758aa21d22860c643218145ce2bf85c8a2e33f7409350a982ca42a28b7c095018145b60f48016a2d71f3c3ee51698656459e09391658e561e128b1c091016545868888356a2bf16440488fe8a2bb3afc1068dc4a2b71b9482d51598b3e446a8abc13f067145563728feca247043489151538b263f243ad85b8a2470ba48915151809e005a7fac16d1fe91c8638c87208f631f3c3d8514f901a16e289dc593011e1edc3d7871d0eca203489d514d8b26023c3ed87e11fc2) (ReplayFast.packedGroup 6 0x32ec267802106ae1e2c3ca87bf0f5212945b48a3f18f12da61f88ce7068a0fe4674847b08fa032c1ee800b080600941b58cca8f531efc3a8834500b205e43d4928318f2032c2ef83dd00161ccc201802509d6126c66547a98562403c1008bd68eaf15045b48cbf08662de43d687a90eae1bdc6228c7525060ac4807820117a12da62a084cf00420d5c3c5879716f2313251cc6b50296303460a8c19183a133c010843306ae1e2c3ca878f0f2e1efc3898805188a28e46058c1f147f1794129900305a1001e1ff8077000e0eaa51cc05b0a7a2de41bf8a39041e2f6a51cc05b1711047e03b83aa800f0fc41ff8c61000e2f445ef8bdb17ae133c01083570866016c3c587950f221efc38987d7188a2f1c2f28253057a2f3408f808105f21162003c3f907e20ffc630847909a2007c0038a39042e316451f83570f2a1d0c0c281b7037231346208ba1156128fe23c8cbf197610cc5584a3987fe0fc41fc800708f611e45b48cc1197e32ec6618ca50866047c51f8a3896d3007c2688357003e13443c587950f2e1efc3898743030a06dc0d681b91952016c0408c71196232b42198b68995332ac12d8ca8974310cc5d04b698be631145b48ca997ee324463c8c9b84f637aa5b4cc4500b60dec040837f00fe12940ad809107be031c0648b6918e3047c5d0cba101f2326a5b4c46d16d209a43b48730800f007c268847b08fa082c9498ca5196232bc6568cab08660d5c3c587450f2e1efc5bc8c450942129463883df07b637ac003840304d632a481a91cb17e14a4e0fe84d10a92139423b847b08f219fc2c485af186a31346208c5318b20d5c219878d166e2cb43fc818308421492948c3d70e650d8601684fb06c14a3e1e28b468deb1bdc37a46f38de61e9c67c528da07e18ba945c03509353e067c0837e8e5f495c397527388f611f49394a3f88ee11e451f8421148520de1048836a5130ac4185528788f211f4942c0730aa20e32941c5e504a54a06006808aa4ff11ec23c83e6a4fb11ec23c847d06d20dac259800d071949ee0d5920ea27b024c89e527988f611e4227845514711f1e3e3878ca13f427c19652778dae0f2c7f79275a11e16ea84fd09f0f0548960b286db0c6a113c17792252487445c33347fda4861ff21f3c34d07cd49ce01a836aa4e31b3433651198d9e18d488c526f8a7a2e8e26a8ba2a4cb05f40e5525da07e18aa8f9d1f314553e9636e8fa4a4a70aac146524fa2f2147a924c4cf245f189c0d88520a45b00b40c751ef8a0a338a8e5c1ad032145a615e916184f60932888c3dd000e0d8a7cbcf9724913d7e32184429baf07dc25981a09a370ebc1e840f1820603c40ab4cf980b633e267ec4f100560d8267cc53d06f91bc627886f099e714fc104900e99c709ec0d14cdf8c8a1a1a66cc4f32395333613d8250999318648f74cc580b614f47af837c996f007c00d8d1a996b07a408a82ca993f41ec1ab4c8b804647ea639c1a7055d31560ae9168988b032c2ef83de986f49443f54c178a7e15a2607c32d17d31e1c4174bb18ffa1e4c1a84ba98daa0cb22b2c53f0ac92e8e1ab8f8d0ac92e5e83d83dc9723083c0c248378a7e20da5bcc05b08660dfa35bc6b724c6308a404cfa10ac91bc601592748d6f2f0c93884d102ea2ea437886b716f20e4c1ce8809068213c45cb81850e721cf439d88050ff22e445c68ce319f214f47b987330cba177c67e83ed19e52e46378926f16f120263788b7907260e7c35b8ba9178649c42688be9249e33646668cc90b6614f42b288090e8606140d381b924562e425bccbe9249e2e5c5bc8c36972f49c45e18be9034e06e45cb4b79a4e22de435b8ba9178613440c2873b0ff231145c6c4f10b66147a5c4c08108a63dca5bccc631766054c37883910d6e2ea45e1927109a22fa418f83211bae05f40a48b79245600cc0d381a5030a12cc3a08711171201d400b4b898de20e6c35b8ba917d20c741908c89042e07ec02b808118aa047c6154b798d6e2ea45e1927109a20c741908b7d0372494c0c287410e22497c03f8b7900ae33125bcc6b717522f0c93884d117d2493c5d88c0f16f2305c01581b9015a3eba35bc6b70de12e0602490230a3d1ade1a78bc317d22e2435b8c8a8de31bc45c08bb317132fa40fe8c89178608046024b8197522f0c93884d117d2493c5c081b9030a1d04383879324e63e9c65b4b8197522f0c93884d117d20c7418f8321174606145c081a704b606740cf922b171200342598b8d03f60d5c5bc878f0a7e20149174ba397522f0c93884d10e821e4c1ab8c308de31bc46184b9598e61d02378c6f117522f0c93884d1172a06e48889272972b1bc45d48bc324e213445f48b95030a069c5cbd22b16f92e565e1927109a245825c0cbc324e213449168be9030a069c5c0922b17451bc65e18be9063e0c843788033034a12cc92e8bc324e213449168be91702318a378cba918622fa40fe8c89178649c4268924f06ae1e2c3cb86f117222de41018ba307322e545cb805f0a820ec41be46f18f2a1d0c5f481fd19122ea45e1927109a248b492781b90de2303c5c082031969322e5f481fd19122f0c5d8820324c91ade1cf83930d6e49925d4cbc30036008c12b825f19162e341ff8ba899172fa466f8c8b07fe327a93ac3b106c149ce5e1801b06ad49c69168c5ca4df0e7c631526d89e2))) (q (q (ReplayFast.packedGroup 6 0x32c5cb4a39899e008c1ab878b0f2a1efc3848a39173a2e0c5c5c403246120964128b748943144c1f8873b150a02f461a84a11bd609ec5b7c4cf17162f746868c99004606dc67b8b6f1e552e2e35f86ad08ee11ec23e85130b862e2c3138b33168227c42018cf497171afc35685130b8611ec64a8c9d1926100c2d98b30971340446264b7b8bca180239dc73b07ea30d239dc0fd0e7630a40db8bc48e771cec5424b6f8f1a1fe45c6473b899e1cec1a887950e1203ec5ba801d1f4d1cee267802306ae1e5438480fb1f4e2dfa250c4a117fa2f0439d8c0304ca03f45f7473b82a21aec07e8bef051a095c39d44a1950a144c2508bf308f611f40038baf07de0e4c5fd8bf708062c841d88bf889432a1420f872f099e2dec5e0817509422fec1f583f117fe2dbc5ef44a18682100c1ab878b0dda1efc25083630e6600ac2ea85df16ee300c5d38bec96f7008c5e04b6f980618845fe4b6988f611f46064a8588f611f461d903517d522fe23d847d17111fde23d847d206a30ea397c4f109d61cba39dcdeb17d91cbe61d847b08fa0da20c7c47b08fa323c81a8bee831b31840c684f3017a13c43d484eb178a11ec23e80f90fee0da45fa418d98c22f1405e8007031a2efc3978c03035a0e64678927f1a0e0d14268817501f22eac00d802900961c0438187450e76063c66c8185044e09ac0fe825123ba173c60c8c208e5f0e64678927f1a0e0d1463084d102ea061c13d872f0f52094461084b50b9e150445f873317561c040dc801b1f4d06365e280bd031a09ec12884b50fee22fe0e090308fef11f423d903524fe1fdc07e839f074210023fbc00718c22dbc5dc81b9003603f48138bbc8e5f09ec12884bb04322ed48ee418d978a001c63080fd01f22da4600872f031a15248ee8067044e07e415e8bf10fee006c014804b031e1d1438047f784ce2e2a397c1ad03722dda0c6c39901fa3184268817524fe06345fd8bf717ce2ff41a285d50a822f320c6c39901f203f463084d102ea49fc0c68621183633a46808b9f068615042ea801b00521cba0c6c0f924fe318423d84790a421fdc3fd87450fda301c13582ab19b2063452e8a85151222fc5bd8b9d03b64a42603c6bf0d5a09442e784bb095a17ec32985cb0b112da62688baf177a2dbc0d6862116d1300610d8267185d2fc61338bf0976b019c0fc82bd03021ab40a1827b04a20ce42608017032a0aba05ec0bd17892e6603381f6817b02f455f83a118b102f60038bb5173202f41cc8c4097330fc46264b6980362da205ec43307fe3184268847708f611e423e83f9166e2cb459180bd206a0dac93980251732330467b8b9f078e06e46884b99890232f45fc8b99035a483a05ec433017a100c2408cce817b33dc05e8cd2974f054435d8deb01f20a325d0c7090f412d562018b5496b7008c1ab4b5188f211f4034838c957f001c5da4a4996b6292255dcb61251e2d42003c007178927a639686a48ffb45e480a47078cba17ea1ebc7fd2029001e0038c6113d2301c1eb870708f611f427984f118011c1e9438ba1003e2aec5d38c45037231fc3a08707009202b467d4abb88fa13449438ba1003e11dc55d81850e821cec38887f924be147c05485af13b633ea55dc1b701f232721ebcc070a7e001c94389e91742007c63084d100ee1afc35685c504420f5c62683ef07d630d41f88c59249631b21ebc17509a20f5c93e8c3a87af14fc2788c49068a11ec23c85b31f2e2aec1eb8abe96b72d6c2288b60980f001c9438c069743083c1008c1e93d3001c94389e90402301a4f4c01f18c213445d0879506ae27a25d0c479000e11f42a3838d001a015c00f8c6109a21c4c3a1807f030a31fc05481a7036e2e8407c8b7e995715f41884ba180aa2e1a4f4c007072230d2003c007178a27a400f8c6109a205d46208c67041e32ac29e83eb07f60ff45d04cab972231fc0db8cab16fd27a61cd8c6107fa0fcc4f485af003e134461a8c5318da0d5c65686210f1a2dfc3fc81b90a4927a603b815508ee050c23e8c6d18a6188465680bb13d23122656c265195703e46144ca987620d82652c3fd18d92e861a187390e821e4c1ab8cbf198e2e842ea873299430ec4400879719f131fe2688f9e98e313440c24c4588f611f401580291803337481a8c00983b15240fc4c198a821cca606cbc1206a2f4a5e6c6210e6902f623c847d07622c8a003cc5917be31640038bcd181a0fbc63083f718321884680843300ee05540a1847908fa2c8c60e8cd324e62e7c67b80bd015a277a60ec3b119ed306623b84791a1e341c2198b3708f611e42108b2c982b30543118621193130566878627194130366308cf117be188c3108c9101fa33a25efc47708f22cec5a0845114692f5e8cd83b2979b01dc1d244a1894a12848884bcb81fa2f2a5d0c47b08fa13cc2788b8997e640d465c46f58686047c06586f496f310dc21a8ff096d300a48124a3f88f611f45fe903519a528e60dc8fa68f5311ec23e8c03206a33823abc47b08f241b224dc5490b11047e2198c44800f0ffc08f8c6107fe0fc41fc8007147201640bc87571a16340c6758cc3068a1504267802106ae1e2c3ca87510f7e1ea49418c7f0196177c1ee800b0e66100c01284eb093633523d4c2b1201e08045ef475798c20ffc1f883f9000e28e402c817902961ad43ab8ce719d2) (ReplayFast.packedGroup 6 0x1d2992c06f263516b625c84bf0b594c8e2838370a643026c1de4b1b8da61b5458d531f89ba344292ec6d524b9010604b80409f5f006c7d7531d80764bda98dc54b03f54c6627092c2a62f138c96152bd8a0e0da205dc13d0175038604b80e100811a4e95e8692a5af04f496b531582fe0882989c95d129a10844a2531185422bea987c42115ad4c3604480bea6174594518530988422c3a983c4df25854c0e9819208974f17fc5d3530589aa34428b2c15d05da4b8c8b28120a2cf0574176916725c54c0e2608250a5ef1b0435986bf0d564bda980c6c10d7e4bfe032806302ad47f636086bf046608d48fe52fd857e093297dc03906d947fe2a581f6a35309148d4515fa2be47fa97cc06f02ad4bde81781a4a5eb2d142108b30a5e7094c1475177827645da978c14705a54bbe0bf8181126e4a3c48852ed88be110a534ca6924354bae067828ea5cf04649734fdf88aa3f7c87752e98a9607d2973c45f1f8d471e0bf817d0302471a972c8d1119e131a971c15d05da0ca2970c17d03914b7e0b183c7091d4a8615092a0a5bb12d425d85ac85130a2c14480e103414b6e08a81f6a5b317f48cdc6b30d56466a96bc14d0185466e2be919aa59b1acc35c824b259a0a3a96ac2ed15494b4e1f18418a5a304ec19c52cf8afa1a1234cc6c902be1a62966c14505a50f961f2838108854b2e2a18588a59305f40c08288a58f152c5cc469985f611542fc869909154b1627f852ca38333e4174810d23814b0e27f852a8b47169c2d14631885618c2960d2bd098d49b6149926ca57f106420a80e306d94af61a68349082946160c0834d0bde131a3ecc2a7230a064c3ec48e791ca239c26348df91ba237c26352bb82fe05f48ba46939eae106a318c3e3201118b631886930c594ace2fc86d325654ae60af89aaa56f118c224519781be465a95ac42b239d4ace24486998fbe1f7441487ef0c561a6480b52b180d607da955c8290fde17e49555067a1aa419a957c6d3091d0396072828ea55b1b4c2fc907188aa336417d9070a09341242464fdf9fbe122a955c6650d3218aa938c7ef24e14aa601a83bca54f1174249505188aa0bd48284703828a0a3a377c7030ddd429e36d90a70f114a963f78826a5471b5c247526d85da1c8a8fed1fd02ad472e01591cb24d94a8617690508deb00a437a4fad803631fc0158faca53f0394146522d89f648b294ec15d24bf0bd440547cf8f9e1dfa91bc01f24be48dc0c251c3821e43848e1529ba4a211224f4c46f13d243ba393c6cd0e4d4a661b680a104712ec65d89014a52f00ec0d1529580ca022a949c115061d4a462318684a51f0464169528d807e0682903c03b240d49f635590e2a4bb0ca45f4862ea4a717e492e848ea3fb051c8fe8238a4a30464187524b857e094a924c245188948c636485f90c5533162fc8cc4a3a7474c54e82931551485e15685328e8f1d1c3cf8fb0a40f0a040d151ff820a03b420d472382ca1c8a8fec2c300de16928eec2c303f1474e14b82a1152d02ee0a680baa0a341447e187888e471b6c3918788a397408c02451b582da3f4279dc6231e75466e2358684a31f4a34247518b806a40728bac09904712a8e8ba82ef05ae2a8a8baca9f05c62aaa0bdc05b02f5013600e87950e1201328afc03506d92fce92783568deb006c5f9417b82f61bd21ebc4cf07ad32ce1a18cb2a26317b48c5512d88e6474a5a6c6b316993d8626a8f6097ef05845fb470789a61c1a868c44f21a1444626e921c98df164c63751059e1a3b5287ac3c922bd43be0af91fea1d31b6487450c182c243ba393c2e30e4d2116915884497d7057c5f54bc182c62f025b7c45116dd2e4600f8b909f4b0c747d250bb89e64922839c02106ad40ce26a8f729f27132c7c95025863249427e4c2fd22093e7e0b190f49f2f0c647e44f598dca3f42603c0e1180d342e17890ba98ff006c63f4d0381ba494a65bc023196d33ee216921699f30ba49034cf182ba44c2675c171231d33660af912c99ab118c8604355867e0d52062c17901891e2636d8788999f08648ee4cc381363f5a060c13b028e030265eccbd198624a416d889e99870b7417a887e997b244449f82e9110532ee26787f4996313641ab4caf8c3246d2656c4e12089327627f85010d89324e22a9072988b182413b47b3891a1ecc1da4c41966e277c1e38b228be31ae435985f12085308625b84af0a55307e01e836a9833141c1b64c0d8072055a603c197051930068fb8bff837647f25fcceb91aa202b46c74bf7864a3f8c37f4bf383563eba5bec6b703562df25f8c5e904a52fbe23e809b02ad2fae228848a8e77108439d4be7848a09a25efc3051fe9168e2d184c6979b11741c09195093204ec09f84490d661d225e0c08f07963d647f748338db620ca5dec091079216441da4bb582e21b9c24b4baf80ce07e25d3c6ab0d661a12415c167105645422dec09b02da16f25cbc59124ed2e3635f86ad0b912dbe087882496a3057c0924a3982c60f1c901482582be049a39dc6d322e9177e67892871841128623b8479166e28bc22a8b3c817b0ffc05e40cb8cfe0c4205ec73b150a0d043978513186a133c00380bd07e212840658bbd17ba34346808c7d02ea008c2ef90330a6e14f45a88ce88197128428983f10e7602f461a8a8506822dbc07c8a39178e2f6c41284030bbe)) (q (ReplayFast.packedGroup 6 0x1bb423a847316d6009401a835f19ad2dae5b58c8b0f161e5c25884af08ea11c4236801700ae0dec6768be380e201b47c34be197c62f829e0c35720f64efe23884730baa0f6a5f1c4df17c5115e238846f08ad4ef603480168f7b11c423985d50f7a3caa22bc65d08ad1ef683d83da8f3b1f243ce437988ea11c429e83788093012438487bc86bb11d4239835c82231b8c249405d8ea201740f181110dd54eee370833486ff14f41bf53b9803201229dbc6d70919429e0b290a6a5d34ba492d8748a75f00fc9d753b582d612529d9c6e30b3e126409f83c09e8b3d140d245eb8dca16842f585caa763116c8cc53af8a1e0db29d6c6150835471616291c4a75716847bd93ab04751eee25984ab0a6117ae37290e31ff646642d086e50b921a0c7a7833b08ee0c6c3dd85310b023274162830e8bcf17ac2f386c4a75702740fc53a98a0a068a3ddd3a70475178e3dd878e8bc3178c2f086c4a74f070c82253a582b60bf403e812687cb191c1f253a38c8a0b4a9d0c16121070bcc1954c998126420a64bcc99192e055a37fc59903121bfa9cfc4df0a5542d62c883c90b7109de0b082769f97119c2494277a16a02d2123c24704ed3e5e2cf8e158dc6172a607c6d71c291cee36982a1181e1cea710c51d0da2023c7e5875b1f2d38560b183cb091d06c67108e15036e06c46d3539d8a8e0e329cdc369257a4e6628586c4a72f32742955395a70614ca9c9c505039148860568d9685af488416b5391a30208fc2d592bca71f17b400b9055006608fa9c6c17d04814e2e0b08daea713058419542d796320b5c585523f88ea0c642cc923f045d4e1e85a80b2a70b4dcc1dd5383839214142955381a6fe2a941778ab8a6ff0bac17c8b18a6fb233c4688016a6f712d497d5379895212cc2c4537780aa00bc01a83c0a6eb0f2490f4e219cfe38846dd537386de00e43a45371806a01529b7c15b05fa01f48e1536d860a44aa8f0c6b30d4e171285cc46b0d191dce35986a70b911d7606e828e82530b640eb86d90b2604a4116812b025e4782094c75d1fc21dcc3be82bb025242e231fc5270a5218fa9b5c0bd18c12d86281852e96af29ac50082db14dd29165ab8b6108a62912502ca8f08a628129b4cb4316260bd451853539b260804721482b9ea620aa6fdc4dd1bf54b4e2aa9352963b1b4c58e529f8c224b4a58dc6d1163544262cc9108996300746584b9189ae2e42318c6110c614a3630c929ea34f143c9464b7988e22de25ebc47517ad454e8d691a69f1b0c648a94e159c2a06a46e6429d9f1a0a741528aee9f1b2bec14c8b169e0f2cfc59c8451146538860d68e0689171b4c24545638ac63e341a84dad836206dc6d64ddd9c423c1c0d68ddc9e874d0c31286271dad3b96772900d1e9608046ca4d7d89fe138c297474d8e9a1e026b7cf431e7a35bc1018d7c9e7b083c79e536780de0b2408d4c19806a30629b2cdc91d9206b47085363a0320e929b0c0332099495692a8e90a6bf371475e81ad1c1d49566de81ad1c114246284819e9b531b5c84885b8902f205c9a34d7f9b5235126b9cd73040635fa6b9cd73041236da847ca5114ba0a6c526500d9dca080c7a54e239c463b5279ec209042236d2711cd570372373a6d7d0b9102f205c8474d5f80be495269dc02d201934de0bf821e952f0a9414e8a969a6306d469a4d2589a23cf268fcdaf1a6e34c468f81b11a4934de69b81b7035234ea69bcd371abd36be6d481bb035e06d46d74da99c4636a40d98dde9c4706e40d58e229bf713542678dfa9e53134426b84dd1e51413628481a09a6f06b469b4fc59f8a136c26e8ea29c5338fc1018eca9a7337a46aa8d391a4537a66f4904d1b4d37a60dc81ab1c29358e6aa81b71a4534e60dc81ad1a69349e6f48d631a4e06b469c4de99c5237a40d98daa9c5306ac0dc8e288f471e8c1be535d9aae348c1018d3ea6b735447089359835637229abcebf040638f296bce431d2207fc6e64befa5ae45dc0618bef25f54d566a88dc903723b229a5c2db269529de53f8a7b084229da8ffc23323fd013602687f49c1b00ac0148e0ca17f083c85f535389aa37c26a0cd41040634929a7cdc5041e3632722ce45269d4d466e68e4304063b527a0ce37040636fa71ccdc1040638e257fd34d14462a941728afe9c8b3d0472281ff1b9d4d3e71a8e93040636f29a6d34d05e20b6c550534d94160b6450f534b821a3152316c6d50c5a0cb29a4c10f08a22d429a3c6d906594d1674d91111b91423e36c85b88b6f423c2db53439cf63b243118ecca12f1b5c84b534182ca1b6c2478fc321614cfe3958120a46f080491b52dba08e4b6c815533d81120e9a99dc1e50606087a99cc635021e114c21d49f193e22d02992c4e516f54b06318842b2581494e369925280eb05140a680751ea5311636086bf0a9607ec992806b02ad04b6622812d05714cde1e38b0c8c5b2fa431653358b024c52999c17f04393cce17d89d8832300b40c84f31878e2b52534ca6922452c7636a8b1c9e073c043108f029dfb3bf479986231e614cc60b2848ea63b074c0e580510349418636086bf263a41840d2518f8da6181c210918e8f671b343d9532f85de0bb44db525d82ba4972983c5bf260d3eae7d5804aa65b14f47ca525d85da4972995c2e3143d436e35986ab21b54ca60ae925c963b1b2458e532783d2) (ReplayFast.packedGroup 6 0x414450053c78a16186492353c5820a4d929e1c2a920814f0677288a2a64f0454993504982be114482452718856402260cc59f1831497e22a925f05ea49c43bf45458a86151436253bfa0a2268a9dbc26504c23c7a8e2c5850aea131a79dc6a91fa13ca62d484c70a923dba5d2c3bf17492f3e2558bce9bf7471419886c49bdf1a041d64ded9e5237ec6f784cb1bd93ce679d8f38a71b0f2c39353758d5642ca66fc6e119bd4aae2a492aaa64700846f0c4cf09e62fca6efcddf0c42378297cc9bf053626ea976c22500ce087a974c6a90d72172a957c57f043d4aae60e81f500d608fa953c59f264549d604d833ea4d315f42e4522f82be11442464baf8a9208645d7521d82c64aba8e1c57d0dba417a8d8c42f2769464e06e9296902320446e7820b1b29039630c80e4a30f1ff465d517ba4d233ca375c4670dbe125a1ecc4f3245d0d1601583450dda1bac1ec9232974b2e9481a4ba197423e9a8b5c4b5095a14aa8a9c1a31ed200dc7b74b9598fe06e45ca51458dda33f288bc2ad2421444e17d85f90cd9443e08682e9024d43fe22991c2a1c3167c1b383c0a10f057c22893b722d610ea0f9c1f3013e4ba27d6c1b91f593ff63c287b507921644048911301220f243c287830e361fc405990b500ee3f2e2aa83a89ec311ec8a24f5f896a12b42984f5b860a44fa69dc6e324320e842e44d31879236ba684c30f067133fe367810f08a63152677c09126e920c6048883099db1b9419a4cdb878e336266bc6451ff931ae18293ba98cb1b948da4c5fa1223da42e545b7879616dc7f74c5785c604b2628c1f300d64be2625c1a90356351261fcd311c0d30e62c98c338dae303c1e5927498271b5c60783cb22992f9e0ad910e97c70e949ce83ac97c312e4258852a97b312dc257852c97ab12e4258852c977712cc255852a975b05fc9c64ba59f063d325cdccaf234e4a325b9d0430b892db626b88091721147e279851e96d7085c91e4b4b853206247034b219fa21b94299480b815a210a0bbc1771a751fee23d847d0ebd1f5e8bd87f48f8f100c91947a38f46322a3b5c6bf0d5a172a3b3c6cf0542202c3c092ab0efd0f7e2ea83de825b0a5c12286370bf204b43b38be6825b1dac3b8812c8f7b11540af91b08eeb303c7e193468d47410c2e54003800610bc351475f8a060da2001c00308ea11c459186a302d61a8c22e84948dfb045c00b46a388de11d40018b248847438433340038846000c22f91948007000c1bdc42f09f9000e237847108460dec2398b530d52000c1f890088d3b05b4199469789c214aa308d1170655108e308845f08451846843847108de2cda211c46f0846421c2388b36884718441c083e108451846843869c8ab30e041d1445b8a06491a1bccbe90c5101861a584e500c1000e1bc855900064a9c1bc855900061844354845b239e04f424a461188ea11cc5908003179a1562001c46f08ea1a5c4b5847316960de437e86a30006184495f46fd8ab20de430a845f239e05148a9400388de11d434b896d12d611cc5a5855900060d7426386a3070f0e1c97646a387c2156234bc5590d2e0f8434e46a18b3e4b0a34ec47308de2cba34bc5590702156422f84228ab311c42378559166d191e0b592148baf1b7c7e5455986f213f623293b4894b0eec1de86b9029a1072251c147089511860b38bee88af0eec1de86b3230d108e22184450d66464a205c11921fd0f362308f5e86f310ac1bc437b88e211cc237842b16a50de6239846f085e2cba1aec6470c96131a19fc59f0e91077e04d83c0826f1b8c84441358136435a098c5010c22131a066c6dd0b9101862a384c680af1ee43d240458f921fea001c359186631ac02284c908ea11c41a8878b0dda1e5c1ae806106f6000c26493c100ae312c1f48c5080c330e42648057187e3144066813100c22f62098c0232782312a066c47108e6102c06683811659033623a8473164101869df86f70f220d4202bc47308de18841a887c7084501166358b6b18be137c3eb8457008a2e945b980230f7a0fac5cd40458f1a1ee43c5879708ea11bc6328379079e0f340568045175a0e5c5ea404581521e2c3cb8379099200749e08057008a48740fe820309f9015e239878b0dda11d41af817501521e5c1bc84c9003a4f043c887c90fda1e54384833f026204d409b805704ca012c0d581df0946175c5f080610dd6033425281fd09fb1a5c045806900ce304a0efc25f0ebe04dc351822f0eea11cc376847506be099c0ba879706f213249e08751067e1a740988135057213f425280cd0016018429f81de894b1a8c350882d0e6e129227ec1750d461a840988135026e080c2ac80610e661bac066873680af02a441484730dda11d41af8175099200749e08709067e1a8c3508131026a099402581ab09fa12940fe85590e66175c37e800b00ae022c34bc3eb177512960ba84c9067e129439985570d421a5c239846f1eb512962528b6c97c305d43c5833f0a7e080c3998b6d8bee3d823ebc4c90fea2e945b980231e55115e3c887d718ca115c62b4b6b98d613245b5878b06a12dae3df93bf16d6132407d83510f221f5c3e4847308de109422b8d0907d633fa5b5cbe119161e2c3cb86ed16d6137c66b8b6d096212bc23a847108da005c02b837b17c633ba66bc47508e6009401a835f19b52dae5f08c8b0f16)))) (q (q (q (ReplayFast.packedGroup 6 0x26411f842d02da004425b81a3055204b415e833288e7224488788a088970bec17b88ea867302640b686ab0672112c8fe86ab236a05b407680c288971aac8da80990642004425b823924fa08f4671812c885b05b400a84bd061e07e49ba83388477049449983cd1fea0c0400a84bd17be07e485986bf0132169437091b502da0c8425b811b02ae438c903423788d60e8a092c933046e0494216823a82ef14f40bb442d90c610b444c93db11160f241358011096e112c0d18875052a39dc43a8bd908d303e469c444b855a218c216889927b6222c1e484c104d609442268015097a112c450902b277631ac34181f910f2118e0458ee488970cec44a834d02d23f4419986a9113a0b5414b92b3083e1084804888c885b09ac216910110e910b600884b7034e068c7bd85eb10c64f6c4458895078e17ac44a813f227e0b547ac8291029a113444e842d256622849b684a2885b0d241a6841f0842105c44643158da20c5211dc125047624ca18ac0910792164428e907e8477218c11d8314883b0a0c0d14315a7b61304445887d02d21f641548f5910ea22641e483152252094c09643159132228425784bd10f216240c1855f1be908ee370887d02d24f42092c933046e0c54231912910c64f6c092809112ee245c11d8c5712e504969ed84632252218c2268125047711342608253025a23ec485890f11e21b242fc863705d2199c41e87e308be11944808a39120904b60b482a901ba3cec1454125a7b604b48948011096e0d2c1a6826b062e0494084810f021a24744958917089618cc35386b3124e438c82d82fb0d92182480b82970bf2068c41d8835047620a43f482170c521644289905f124904b61a4834d08de11cc23a896d12ce10b49f0412584d644a40ad93db002212dc20e87e7105e049406780d70ede04b428b81a30a3504b623482e9025a264c66d89728edf0d241a6892b124e246414b86092462107c20b4125862e1c2c09c87250ede1de43f2892b05f604923f2ccf913420a5c924441d862e09ac894815b27b6004425b871f019e035c20e81a30a361f9448c8c5712f91f961a4834d0ceb10ac20b451b802212bc25b88c500aa14c469c446981ae033c7fd82d508d22464096897c88d30d241a6842d082d107628b841d06920d3487890e308d225e228bc349069a25fc23490e2883b0d241a6910121c64fb4354841d0e4e2462234c6a90839118e46880150116218c9ed84630bd611a428b92d11171145e03e894323aa2592234d10108c7218c03e80150116056c22693db095e12f42c4846308d236542af897701220f2405987190fc23fbc878899688d301f41a5834d12e2267417e8469130e102c68491d5131d11a60ad810f024e3f743ee8a3921e2263a231c863002a022c25784bd0b1201f42318d691b2a157c0c188c488c74b4445e4315926608dc862886308d2128c37093db21c61b8482d8653089a0b54180867508c64fb418a88e3130e25c403e9201067b41f45b7431588de056c19e86d7215e3fbc42588d511b6232c45287db012216445cb810f0c7a0c543f48da90a36145c3d890870bb24cb233ac15b098212bc25e84b711be25b4490898f00fa02441e4810d21b913163708ff28947005425e84a31eb233b409f830103f24232251c6e10982005425e84a30fb2094481581f90fca4234341915689471b8400a84bd06960d342628339060219d40fc93e509464232262c5a1064204fc0a193e71ef61b1414184c4a18b4db44994cc9920a33244bc4d098dce05c4684498b8abe486a11bc23710c51f9682f81c3275508de49990c5002a022c4c58237233201dc1a3834b0fca43bc88785870745443e9f48996a1df24cc8628015011608dc9ed93ef1d751f969ed93ef225222443f2498ba7d608548d647e582b61f94887892123aa245a3f2c15b0e523f7438c87dd19b2458c4b64237a18a005404591990fca44a426084bd1ff617ac10a8305235a046c328823711611f96878912900ee4f6c9f787e5131643bc9b6892aa1df33643ee8fdd27e243bc5b793e293174f6c9f787d902b61c9c170898b08a22dbc3928fdd0ee21f748dc848d0da6242a4c5c34b069a4db44c590e30d4e110a9f8c2d5222d1f963ec815b225201dc490890526da265c3f2910f0e4a1dc467cc24519f14fbe1a3834b074616049f6898f079225b29f6c3c7079625c28ccd3db11160054862808b068e0d2c1d180770aaa16048cc889921ea225211bc011095e12dc23b833b02e21b9c02a852f1a72068c9038236a35b0d2c1a691ad0886051c3598f6ea7d70d2c1a691ad088604ec3538338a7d311444c54e679cce3b4c12f8dcaa7cf005425e86b30c8a07e47b753e58022005425e84b7275607e408d81a3211a04fc0aa814d1fa208de1418236a7c7247408491aca5a301f40c18d68a18b0d1c1a583a4a0571b8418092d120551f9689487e49123224422984551305224644a844f11211f963ec87e5110221f462b889c8fcb1154490890518ae264a3d8d0c50f621f929f0c0df082d4f7e174921aa7bb069c0088054879b0d2c1a683cca7b716ac1a4834b014a0f0a9ecc59f07754436900910d22791a3e052868ea7af3d348e453d594a20a8452e53d382d21b949e8c2a91fa14f3e10b8310a4a3139479450018bc60f42163d251058e40029e6c5c90b964f2e281904aa793) (ReplayFast.packedGroup 6 0x81c1068db6926705fc102820b1b6d23c647888ed11ee25ac49088b7124e26342c88475030205f40bf92bb0bda08e443589190d721aac359808d028e471c1698903123e24ac871893892570c5c0c0817d02fe1b640b08e631c7a383c15a82b704de09c47f8492782fa05fc7c7492191da05f40bf8f8f124124969d18306924323b447b92bb1242249448c886d078e25ba492c4b10972069c0be852f26bd248647692bb034e23c40be898d12322f549af491991e223b447b8921123221aa490c8f111da23dc1e583c912d50b6e42f885d05b6214a48ecf9f215224661e28864922f1154854490f85ba2322485c90b10ee0b6c464490b85b20bc443f490591c224ec16c8922920306040bf82cb059a051c3598bac917b058445e48fb85ba4e2247bc0a50b562eb2478c8ed0bda05fc0be8239027e1aac84948ef9b1a08046e248eb82fe47a2471c17f043e08742aa807721fd23462aa9314919706047918de704be3b8a460c18102fe0c0c82348b9898612c430048b580ee4c52458c30502fe4aba44cc17f0d23161c10f423b82fe08ea33ac6cb131519b608c86748cd719b4348866a911b271c4e184211389221e28281c5206121e604d80c290eb2d0c5188453166d218e27984d1035a1482416c6cf24860c9a3decf471d291bbe0af815d02b6275a33ac18102fe193c169451b82ba056c42f44c18022027c0518016897b1b6484f44b7879644ca257c45d0ca1128e04883c720b24b7a239cc4b187d0f3635986888697023c87293a48693007464043478c8a0c0c81c433988ea2302092c6ef0095048e1e585b8802300444ae401582d23d6a008c349219625342518349079a22640088015068e0d2c19c8863129211ac092937d0b0e0eac03b8123110d049644c921d0fc21c640b1834706960494477912f085a01dc2398954824b226490e87e70f0e049485882f1110d0ce643183c707960ce2251c349219625341a486d3079a226400a83471292221c22892a112662f7c46882f7215a01dc23588cb17c5122637091b482471b4c5f587dd1fba057c228810f024511ce2be83aa889738cc6dd82031d010d261a48964885b058c609434986922574446860712890d3617782a10f110d261a6889903fa112c217894d0d9a1304257860112ba128c41688270fc61fbc216834910c64b7c6078339867225521a4c6cd068e0d241a5932101124cf41d285550b02113488991f2885b1b3444c93310912336490e8933089a146c475869d08e60bfc21644a3913248c414882a1052e24cc47b8473898204b483c9210881738cc6dd82011b050d361a682fb05f221e21a6c34d01f2102c49987bd069a12f42058125126612bc0088347096e0d2c23981a509460e9c2c491010dca46d402a44a3802a022c02981b1116111ce205893302d2049423990531e763cfa239c4af06960d342058933002a12f41a380532202022c2c483a6869b102c4998125098212bc30088e3113219d43de887507e6128c0e9834b069a414c4ae8f3f1a3e1ac445c84430bf211ca251c899002212dc0d281cf1a3e128a43ac89901fa19d23dec4af096e14c4880852a894721d425188b888e7226445a88750c6a1ef2205c323098212bc30088e306960d34239840b04a60c2c6e9845f11d70d1c1a688d581fa1002239c473113240dc4c9898311aa0a842fc8895254a48c2471c347069a10bc232840091bf1b349d08fc325bd236e04c905c911b10ac44648d586920d3430386091991232e1a4834b2641231637185c89183166461b4899883e2234989834d083e22641a38401098212bc0b586eb0c0122f62c88d309133119444c9312915336ec8888e70914b057488c48a1844a088417f81fa913b1b642dd4899883e223244ac6350d9e199a448c05b003e1374100854106ae328c3c5488d86920d349f0488b80fa315241dc83b1b9122067148dc8907738fc1008d8e823f008c26e8c9f023d1f966e481a91c21112e2258dc9068e0d2c1a687e508d6100433f83a28fcb19d426084af0c0203e42608347069620ec13282571dce3cbc793825319160ac415e878b0fca396241dc4c1068e0d2c42a8ef104a6322c15882bd0f161d4441d48559dba097c782483b9dee401c726444b9b921304257834708963c44645878f100a20ec42a860090fb3e142214855869a3c5c1a58f15068e3c4432983cd08d640cc78c8f1d0866161c46d483b9e3e19d413280f91dd5112e6e4844b04ce098433a83fd10a9112e6e484c1095e005425e84b7069609844408c8b0f161d4441d887908960b8417683cd024a24cc46d81f7176a237c2288f2d200e395a41dcdc904c222048888347069621f404483ab0b0e20ec44348818cea0d1c07c8ef090fb4f7433a485581f23c12404c01b09ae20240c2484b8d9a3f7a41dc2fb12c91f963a890068edf0ff41d54675868e0d246a88675034e3a6c00e8ea7241a3e9a33ac4af116237249ac81b91c22411476445eb89ba06120c8c4fb0321169606f867486730ce44a1451b88aa215228bc5552019128e46288a911820a5c34c433986920d2c9ec423b81120872092c23b024a0ce4499442d9102228462b887c8673130419c912904a6026400884b7025a10b40d19175047e1aac7f691b5042a03e47d9442d8132438c88b90f90d56085485943398672440415680531842074a19cc3392166)) (q (ReplayFast.packedGroup 6 0xcdc15982951222075c08691250ef21ddc3b8872b0ec220d49d2867510be24ec851913d12690a56094826f04da088c1598cf10efa1dfc7f087710eb2449415a82950406117c6f3429584da33c43bf87ef052a09bc136866b0be6232a15ac12904e209bc11181fd056612c425f817f1c9e44f448a82b51ca2084c2c490a312010ad6138826d044607f4009817f0abe35bc491808b072e49d2094c27104de09b41118337056605fc09482cb066e088c136826f04e204a4159817f057624440eb8e4f052b0a541d082b482530acc441888f10fe18d40eb91e7022604a43bc87770ee2225c3bd87610efa10f489e823b06e649d444442cb926e246c36781d714d24d2c1078db48577043c137826d044605fc367815d05963152138c26f04da088c0bf866d0e0609c415d88ff10f605742298cff05973cf488c42bb864a06040bf82cd0d4e19b413682cb089a426415cc2bb08aa0ae2165c18102fe0b2c111829500ee09c413686cf02120b34319826f18aa11c42aa8e4488e31b3c334883f0f0e0c9c14d889a864b088c13788f08577223c22788928573114c4c04271852a09c415ac92b044509c60c0817f059601dc19b888304da19b449b84530e0623cc09d8109059a1a9c319826f05660c640be83a109323b8c7278e27127209c411586cd13d10a5613788eb044509be1368223066e0bcc17e888284db088c19b893f04da0bc444f426d84460acc2618181096205fc136892903ae39246da825f0c02394a136c17f1c6a09b41488337127e0acc0c0817f113e0574192877d0cda26242388703121a0b34319831902fa267c36a86090fd208ac704426d84460acc19b893f030205fc13681d7125219b4165870313120424486889f08e20574149826f0f0a0c92136c18102fa05fc7018e491c9609b4820890c84df0acc18c818102fa05fc1498edb1c3e392c1378229027108ee367938919e2214a0eec2b903ba0aea111c23b044623a414a82f510ed0a5626184b10569088e11d8223052a49940bf821f096212e42c0852a852b130c2588295113e0bb415ac2b50c023a5215ac1811e8d0a5614882ef056a057436788e302fe087c99981811e8e4a743bf87ef02ba1b3c2aa925f052a199215ac2ef098612c4300892111350a5603b818102fe18cc31b82cd123e246c0448581179a21744918cef122908ee11d8337127e130c258893d0c022482139c1811cb908ee19b893f05f6220a111c337044608ec49f88cd12220b8c9998337115a022414a423b856a08ec159827304460cdc2618181096212fc0be84b902fe23a4464882d0d9e38246168dbd1c6a062411581a9118e0c9c072877d11ae488c30388e6856b09cc1118337197a0a56007817d1c1236f40d580551a8d09ce11182b3063206040be817f1186228c45582950d9e08ec42b8e09185a38d472e808f02c223ec11582b50f0a1df409c9223019e09cc301828f114d1e9e3d38d5e905b243c46644638c064baa14ac8c305ba22aa111c22311861c0c486889f0566062419b893f02fa0bb47044223866e088c14a82ef11050a5617d8223866e0acc1118295031220b44514223830205fc16686330e0619b447988c711fe21ec0ae845304450a560be8dab0302386c0bf82cd0c661c0c336833708c620b414a82af1c3d20b633688ad116621cc367815d11c5088e67f82232239118e46688a311b221dc14c845304be20b219bc18102fe241411d91171266228c23182cd0d4e0cda231c905047624cc1598927222e228c0c4818102fa232423182451c35249e25884bf120a455411d8589120e249a499c4b1097e24148aa823b0b1224aa381c18102fa05fc16682cb0d621c0a495c17f1c89249e0bf8e45118d241688b8904924317e474a4919920e21ea111c55500ee088a483c18102fa4f0a19bc2b309860604258817d11d205a419b88e50c020aa42fc88c703123874715825b1b6124160078055096212e445785310769240643f807d10b923e626184b1097e12e497241dd83ba176a47bc1ab1a8d23c60fe801311db022c47548d180ee2342348d041114d183e28e85ba8b17162c46482f710fd162e16f82e110ed118e23182e305f22322231c8e905be24a21dac17d1a710ece36b85911fca480216dc1fd002605fc23142b391da23c415992bb1232250c1e3892710d90ace478892111da0acc0c0817d02fe4aec2f6823910ae1ae435586b3011a051c0a691c705a6438c42f885d10b60b6c0b2831710a60a4c122810d24da429c896841f08a2219c8e7886885672484476818102fa05fc2f682390d721acc0a391c705a60acc45588a7048a398a159c8ed056624bc93e85ec856723c40b180a908de23b447b817d02fe1b6c48083b30566247485889330bda08e435c858b011a471c49588f8856724040c0817f1cc60acc71e43b385620c8c0bf8943124e0ecc16a82dd120a1a444cd43b38122058c0be817f0bda08e435c858b0d66051c0a691c7120e0ecc14d899887671b6c1898789214e1c8c3c2844d083e1ed41da83b306b60dcc20d844912f6261430780d716f1240647688f1120206040be817f0bda3e3c11c86b325e2248a4a1c8f702fa05fc7c7896e92031b6c0b188f7120242a48588933122a19b44b48451111124ce2268ffc920323dc0bf82d51202245449988c92666087c03b855521e924ce0bf893321ea) (ReplayFast.packedGroup 6 0xb540b9938b243e4e242ab807900f61e143be872b0e361ed47f0810b0fa23fe41178029201e1d5437c8341177a213a0b8c17112a2076c11d8223129607f4159808f02520b540b182b9067a0ce445882ff122a24a42cc845519b21ecc3ed87dd1fc21ebc7ee91430216475464c807900f621341598173005a1be43aa900722790ce609482d5122219b44608937127e043c19c433d82520b5415986db215242c4860844d08aa11443c280770f6a0cf448a89291236450c36e857f0c86162c1b983ab07da110a19ec66d1182262215cc12905aa21fc3d1866d05fe227c44182b92151088e11d81db02e213e4111888502c604a416a82b3067a16b403e912f0e321f843c18cd9216224fc488864525dd0cf609482d508a20cf485488cc84470acc047812905aa237444989390446248227cc23b03b605c409482b309f2237448f889300fa19b4180815b225e26044ca8717021e0ae47ee93a489f3004c045823b03b6254409482d502fe058c27c887710fe19b4180888f113e145c86844f982c61b9415984f90b5a01f489787150e2e1c643d78fdd0fc2336432889151252246c8a1864306e6199c22684430afa162c1f683aa8ccf190c09482d5104a042495b4651825219b418089888b5b232433688d889f304a416a810f067a2324180833911d10cf60b1812905aa0acc03e833d225d08ee0ed817102520b54429886b10ba19b4434810f08a208ec180887106731b34824423b82520b54854885e845719b4434810f02520b5417f885f0db641220edc95102e204a416a82b3063208ac0ed885310ca21ac0af810d067211d4049885f268242c48548785089a115422887b5027221c443491432212102432183730475076e115895102520b54159808f0ca2058c0ed8581262a01dc05987150e2e3f847ee84f9021a048227cc323056622242d686ff1231076e0ed92890251076e32881630566023c11582b112a204a416a857f0cce076c441931500ee13e2333c2b302520b5436d88b5218119460b889510456224c4a185d08b5b220c8808872867322c439388708477110c1f088668457254409482b1061e004c045822b119d05de8a19109227a1bfc9228ca70f5905c600982b3044e003c05390cf0b5a25bc865899b10da225c0ad82b308ee0c642618013097e05dc18d81710dce08ec4918637021a4ec408d865102ae1b14067860306721b244cc45d1821a056c159808f02520b5427cc0b30e2e3f74090423b82b604a4159866d05fe2614470810f08a601f49d2907d225d05de4cd886d112e056c159859908ea214409482d506320c2c49d866d0d9e08ec4c290c10f0a1df43bf863508a601e403d872b0ef61ed47f087ef0fd2199c334810b1eca430c8848c9909f217440bb494380ee4cd2499c1cd114524ae01e8c0c924f114c9b7492180fa43b2489c0730aa207da487c187205e14149b5490da34e0efc9d7481f8796058c83747c3897212c429847a18f86201a3a3c4c7103e14aa292c7470321148e92b87a0893b149424e85229217141c9cc49059eda48b2415c2f9202d0046008882a9203004479448ff8022494247dc011238923c600891ae91df00449de435d80220d72098c011026123b60088b728dfb004437e46a380221a8a475c011271d18fe008863e91cf004488548e38022468203ac01100e9235e008916c8b4700442d145f1802217c2465c01122a122ce00891309157004490448a7802247d22d4c0110b5122760088b4c9137004480940838022020a44cc011233d2106008884090f7004482148478022211a425c0111ea9210e0088f52907f00447ab40178022005a263c011098d20d632e849e905b05f4234c46903611e8e460887e8eef3de4185477589aa210a3b0c6b30b951d6e0af884a8e07058419646758b2622722f5c2f519fd162e3219290848f05943ba40d181a2091a284c04318011266188812888e3008c2f5446396fa2f0a21ec0a321c10f963728fa8878b05849a3433788be0f92001c003188d0c96008822705664152166c2911e850b2e150925c856f060498142b58d9a41c20bcc17919650a56284906084e711cc6d38dbb035e348a138d3571b8909be4778e3c84db06040be80e511ae237426184b1097e12e421088e6845705fc2be8ee48137026c3a441d99af607fc6b4412983b2432c0944229a1623f8c11742238daa26420edc911021a220a0ecc1d90252161c69b81d9844606040bf8129208e0acc0be81d9119221dc46e810d02be09b41398e09056e08ac1148245118e076c89588cc84db06040bf8129208e162a0edc46f05660c640c0817d0db642c43c2877d0272118c3f441d9844606040bf8129208e0acc0eb891f030205fc09490470566075c0ec81db0b1605fc72281810252411c4758dbd07320e7c2be8e891d0a248c74583c50f45088e094912b04da06040bf8129208e09bc11188cc84df2264094426d83fa06040bf8129208e162c15a41238b261b5c7fc875b0245088e4858e348253004c11181fd04de23b4094844d04e2088c1598295243209b415dc1d7122509b625884bf044607f42c4827104de09b419b817f1ca2157c49188971276448c8ef8cf0852b04a4138826d04460acc14a887f08aa247a15ac17f1c690a560eb817f04de38d2094c27104de088c159817f0252451c43f4129825209c4137826d0446))) (q (q (ReplayFast.packedGroup 6 0xc1416d823b114504e6258817d097214ac091c1cd01f2072a059c1630165042e047881e816b130c25880b521961802066cd39039a22ba05ac00100ba254443083cb129501762cf8129098612c480180cd0c0100b66918013a37e350a007ce051b4e097c70c4001801e2544430800100260f1c4a04013a19e252a007c00110c20f244a0400182520b5415981710b26003c08581db011e00b4000938b243e42c411487850efa1e0c38d8fe10fe21f447fc8675003200a429f8209002500b60b1808f0dae164c3db87af22761d9438e880d1ff208bc05a80b3244e16ec01480190a7e004e26581b3220d00060b8810b03b604e4007816305661b5c2378593214a2ef4009826d000236a484b8435086e08aa000c2b304ea0dd41bb8343011e05cc0008fef103e2f045cb87db003200ac26584f10f9a15a47ca88010c7201741a2843a80030acc13a816308a210d421b8001240200b438c87e1254500061a181630566023c36b846f0b2604a416a8319000230e495184a309961f6c893801900563f843b887e922f60774117400186b61b5c23782b30b260c640c0817d083e00042dd8f6b102a20343018407204a3f840678123045d000628984cb09e220b47b98801100e200c37687110ff248e4290800108420d8a13ac37702c6023c36b85931ff244343b18fe10fc61c6c406922f016a489c2dd801909964522136c00f03b6058c0b886d708de0acc0bf842d229a123421a8437005a01dc6b9822b883e0d6c1598593063206040be8c6f0b7214d440a8603080e4094067812384ea0a3c20d88fc805b058c159808f0dae11bc2c9831924020ecc39087150a2610247f087e9105a08bc13a85248027076c0b8810b0272003c09182b3011e164c3b1822f177a00b47fc90a500be1b5c40a92270b76132c1a18013182e1eac92240138566164c36b88150b76132c289853f0ec608bc23783190302004c0b981fd0412080c04586fb1ad620b42ee85db0fd504e609482b312ea24d4182830111a622245f389148247058c159808f02521c6c059812312ea24d418288d300fa2222091c163011e1c6c05980b50dae1f8c2468c0f08de0c648528bbd00b608ac2048139023a11643ea879706fe4914091422b811e164c115880d1fc23fe411792450f323ec2115c593244e16ec1bf87992465076e0858171001e1b5c09482b310ca21c40ed885f060a0c04429885910ba057c08681d7227a1d8c3f187b5204a4a8c9179109019e102420f886906b6219c111c3e1082d076e0858865001e0acc0b8859302520b5448e90b102ca36bc3c2877d0f061ed47f087f1228644f433a84cb10a6076c228885d248a075c3cb8f62821705c4007810b0566214c66c87e10fe220e442c822b0e4e2172085c1710b5e042c0bbc1a70475042e007816302e21b5c159810b096e023c2c985b9102a1c6c05a8019101a3f843da80771b52115409482d521a2425c32985af096212fc0bf82230b123b9423f82b3111209b40bb88c68447058c36b82b3021612dc04785930b72205438d80b5003220347f087b51b52115409482d521a2425c637847f08de0ae44449223177a05dc20385248217042c2af8555056611545e08077011e207c021859324ee144c0b186d719b2449c0be93151265042e1598593011e1b5c444810b217a0acc047859302c6042c3b1822f1ff2155c2ae855f0dae11bc0be851305761edc38e80b50166010c0d980290446073442442bb8566023c2c9810b0ec608bc7fc85570aba157c36b846f063205cc8528bbd0686017c01682bb0366088c9008bc10e2a113c32c87e90df61834305852485770acc3b18ff9214a017c1a1808f0b2608bc27985130aae157436b846f063205cc40f844f0cb220b492286fb0fd61e943028f6684471de409482d505660c640b98019036645ec91c86370e1a1fac02e81dc8217155c2af81630fc61c6c3da9203016a02cc00c90a500b63e02007c885056605c42c9810b001e2194435885d219621c43658223120e216c62b886e84470434159809308ea04a416a818102fa146c42f832b0f0a1df48128fe12446033c117860304ea0a3c42d400f82e2042c111815b0566023c00780b30e2a3f847fc82b3057623e2007c00f002601f49be42238252088c18281710242432c49c41218566023c2c9812905aa0482111c1710216088c18a8ceb12d50c560ad8339132a43c446185af02fa2f544cf8de906290ce623a815b0566164c18c818102fa1b2c19c833d021a18dc87885d100ee4c542aa8c6f216a14d440a8603204a033c13a828f12050cf6878891e867316bc11d8ceb116d08ee5ea882c8447042c185812882434e2c468921e8217042c09088c112c10486007801326fa05c408581db02b60acc047812905aa01f4897921f0e2e3f74090899519d624fa090c12905aa06040bf93a3021204820edc12905aa0acc009817f10e20c0c180808b10b2217c28b90e8821705c4329866d0566164c094810b0622076c047919d19d623720edc6cb02520b54159886910b218d4229855f101e20e2085c1710d9619b415882b30b2604a416a831903fa0bfc28d810b10ca21a442f84750126043c31a845322320cac3d8855d0f0a1df43bd87b51fc21fa483b9109227a13dc0ed410b8cda042c229894682170ac4085892e83b717640bc410b8566023c36585930252) (ReplayFast.packedGroup 6 0x100c1fd8cc709ba008c1ab87950f221c243e48fa71756109c60a82a118c207147e88a708297001c1f98c58808b001c62c83f3017a002414880bd000e31641f58045068a2f6c5f2862502a2050c23e810723162f4c1bf879d2021011614886bb02a2061c14680bd0766001c62c83eb02863184313814b04ca341c6438251020e0fec25a8cc7251642ec0228ce082973184313800718b20fac14886bb02a2061c146814317b62f1c128810707f612d45e8928b21762f4c022c045202102f600383fd18b10026687826517b9001e13680090d7605440ba800726d6061c1468c61178a06b439783ff07f237ac0c6862704ae31d401183d6800f09b40038bc5017a113423d847904ca095c5d58c8707ce03ec2004007867249cc5e2817500120fdc1f7800718c230540a58265031d052e004815502a2050c0a58c8f176e325464b839302ee324219cc009178a02f45c382651755063e22686b50d5a2efc1cf843a817b05d46308009017a107c1fb8341191a0ce465d801d037249ec3ca8ca7031d0d060ba80bd07ee318439781bb0682188c132918717a10d060ba80bd07ee0d046308cc717ca32ec00e927b0f2a329c3d440bd808602f21a0c043001205440a1902c82eb05d41fb8340886b07148224341986a05d41fc8475034e14cc21a834088eb05d407d849909422dd426c8475003a3212250c49902ea0fe45f2449984da05d41fc847509ba008c5ad87950e12126413280fb1f4e2eaa24cc26d036a2dfc07d817488ef080c60b44758ff62f4c0ba87fb0012323c13283f919c10ece12c825717c90b6e281837082eb05d416d857d06810b6e5c6817484db00246144175817a14cc0298174831b095c63e40bd8766002605e87f7001102f65e28009089a1ad435680f9017a09b463082db06821a140c68437003606e48138c6c85b7002405e8bc501fa113435a86ad05b6063421dc685068110de5d5825f170509b600481c3017a03f422690451ebe138c1364435889a1ad435692ce86a313849d340bd830e1b0c35a86ad121e4dac0e190a080132f1400483f9017a0d4400483ff198102f61a880bd18c21fec004847708f611e41f883ff197e32e42018b2d165e11445164351801202f463084e109ba0d44011878b0f2a1bb43848437086a107c07c83f107be00ac7d3927b034e2fec298840309d60d8a21bc0bd18c21fec5fa80f924f62e4a21ac00907f2314a05ec0090a260fe405e81ad08ee11ec62981dd14ed10262278a0287bf2e7c5bb8b9d06ff100c7d843778a9219fc10b8588868311dc23c8875094211442278a36865702b43eb417588ee11f41bb4009889a002407e840124fe31b45e2825f184900260ba800907220fbc1fb832b08f611e467b8cf519ca100c2198b2c865711dc23d832b076233a4673848108062cba195c47708f211f45928b2309020caa0bacc3b0ff61022004c40908f611f40ba80090ebe3382004c175178a1ab435a844d0d0a102426d8341086a1fec66e83ef07ee19746688cd30baa10ec2fd8819103a1e5c3df8805086e332c219837f00120f7a21bd2870726304441b8bb8886b11ec23e875f19710d065e2834f02ea1024226825f11aa11ec23e927f0ebe31da0bacbc508ea126407e8341089a100413683d524fe173c0ba84fb04be2fb20bac4db02ea2d6c12f8c7482eb136c0ba878b0e66097c21a853d0a7e10dc9438c0a89332f1423a834102ea11346018d13198e13ec9698b5b0f1603f413685cf0e6614f429f85de88eb1ab435a844d0d0a11dc23d849907de0fdc6828d0d0806128c23a449987ee1ab435a844d0d0a11dc23d84991a1e0fbc23a8d070806128e251844f165d128e23b847b08f249e45a944998cba11d623b8479168611be59e8451146d10ee23d843b08b3108459a443b88ee2d0a21bc47b08f231e41f38ce6886b11ec23c8c8307ce3412204cc6d0812113423d8479178a097c61283e711a91026630844d0d6a1ab43b58abf073e1a1423b847d1892319c2d9865d1575101e4db89af089e26c21d9c1510286041a1bbc9db18910dd604885910abe3fa21a2c26518d90cf663d840318ed0b6e16d8d0e86732f2c5ee432b99d210cc6804315801a015216dc25f18f909b63ab840082ef11ec23c843316a904e636e9172824315bc2bc84c680bb469c657400f89c22dea000c001001e167c090805d0f86172a02ec121001e01740c0817d0d521b943ae817682430174136812112b204e4430427582d603f490a4139857223d4007910104da00042cf805d05b604e40e385c70b96160413a42db8c1244042cf817d00860734289892f0daa1c0c3c088290c5217e44b082bb8dba49a215cc18102fa0aac820426d801e06040be82912202410415c826d054223ca15cc26b052e09b213ac6dd093109b64848293127908ee0c0817d0d2108ae0c0817d2082231a0eec0f90399003e0c0817d001e4104155817197aa20b4457400f801e01740b88176801f003c48388f482e7398c760825f1b89003e02e826b0566003c0c4817283b735a46c0825f1b2d05de1578a63024105ce4578171897212c429582b3044e05f40e680f92639003e0c0817d001d04e60c0802c8243060405ace831b76097c72d405d8002017405a812905aa0acc0bf8139117219fc0b881771176215c45686d92182048403b93c082e304e445c81290cfe)) (q (ReplayFast.packedGroup 6 0x1884775441d8a1a10721d9c1870d6e0ecc142847d098d1e660c386b702ae212c21245e389aa40043fa436d8252026448085a1215645dc1b68bae879f470c9bf435389020f3c2f18352886b137c21a479789e21daa2ecccb10c4217643c647798cee10da3a3c1290e8d1dae2678bf28ed303fc076843a8ecb03b40ab4763899e493c839475784f649323aac02909e62e02390c03300ce1c823a6c5d1275d1d1e44e82d08e5f0d8c0d24101820203bc0ab47218252005a331c65d0cc63a52211c10f0c6a108a38ec02f25511c5e25d824e8e2b07c400b455d8aba272a386d34f1d7d1c0e8d985e68dff4de429546fb8a4e048237ccc650a651b9e35486b90b911b1608d81568d87037414685010a5515762ae8aac8d7f38e475646b59b9639041018ed08be30afc08d455d878e2aca201cf091d0108fe15e824c837f3e8441a4015837e014c0df81c7002a371473b83ff04ca3b0200ac23f09c606fc0e2800108fe276c2938403220201440e386b5002a131c1fd83ff07de005c2ae85bf0afa160418885f1022a478a2f8c36d23c5157607980e70b921b042f89301049a0ea408a855c8d6b1abc2e083fb01ce03cc00b843b07521836038855d80da0f7a11fc1bf07ee0dec4ed9101231606fc0e3837b047e276c2938001038a138c2018b1305262bda201cd030d52184c00a84c6847f39ec73983ef1cf2100c9f08b2e837f0dec30686b50aba00bc019823f09c6144c02189db01f203cc35f854d0afa17047e881be8d7f276c2ae802f006608fc2718513008603e42a6853109fe172437286dd037d1aee3f28e7a802b166c00a46b587fe03e46e286ad9d82099473b423f9ef635f411f469193ba278421089e48ceb0ecc128454d9e7e14042984441888215341c646678cc6127a328c9d316060f1c58241bf8ca219643338669037e19b64e083c714e919a64e883c715e506fe14c8189037d199e79889cc8cb34cdc4ea4651a6d229ec4f08af7164a2b6c58981890b320a645fb464393ce2cac1e38b4286bb0d7422446398c86046a306c04f0ab9182e18d86e507b515762ae84b900aa059c00b808522dd0e261c484448c0b120443a45e99dca179e55b8aaf08422aca2f0c455089e28ba2efc115002d177627181df0bb7167c96245d98ff212722e8c39924e9173618f80dd02ad16e60b3809902ad06fe0df874d1f81077e0ef93768b5b04c4349438787c20e1a2aec4e30a61151626f8b608a5b0af47be4525807600dc0ab45218bde3332195c01d0655146e2668f5c81930c8418f80c90d6d145e0c18dcc89f71914180868889f3167c3a483bf256113de18d8283050211ec27ac06f02ad130e6e88ed70372356225bc2332635128e2c0909c800f001c49544a1800e242a24cc0070e8d11f6003854488f7001c6fd40f1800e03c223cc00718a111d60038bf088db001c9cb443b800e4bfa21cc0070bcd10de00385e0884f001c9cd4425800e3d121f3c00721290f7e0038f8687b7001c64e43d7800e3e921d9c0070bd10dde003889a86db001c8a04363800e40ba1afc00710890d160038fba8683001c7c4433d800e3dd2134c0070b9905de00386c482af001c0ab417597fe358a024c3b1005601241e84155800e24ac1b64151800e05f433786770ae640bc2634143806607148664045896a0112064caf703122b6a062c421261e062457a40bd821e4122022c4ad0a5900562b785c880130ab4188400782a203f4062834102ea02f40038c5907f60d1419e800917ca2f6c5e88b7509b200741ab878b0f2a1e4437687bf0e121f241bf80448013001c62c83fb186a02f40bb82d50286002401184dd06ae1e2c3c886ed0f92005468382691756100c3e390110ed200ac21286d3104e0d8c27b8628802b137401183570f221f243c586ed02ee054435f8155002a2e741ef901104f61884126825118c20af425a81c31ede067a00ac4dd00460d5c3c887c90f2a1c240158fa7008e06e40c18b890bea17e430f8c4d0f221f243c587bf0dda05dc16a8009000e11ec201835f07ba0f6c21283c70192429c5cb9049141a28f451d801514490cf61a0800718b20fec1a2835b018a05d405e814308da321c5e38b6718f610dc63a833d0baa006c0158cb10f161e543c886ed0f7e1c243e4836306be0f741ed80472022109427a84f70122031c0648163078e187c5eb84391fe10d161a0800718b20fec06280bd178a0d146638bab24f61ea21a2c00718b20fec1a28b8f197222fc0c787090ffe1fec630862110c50d165bf927b150903161a08bdd173e001c62c83fb1982031493d8a3e818b001c62c83fb19822e7c00d814318fa05dc0a8847908fa47ec3c587950ea21c247d3818f034e06e40c18bfd18c209ec0c6824d04a23da400682bd0976089c60d838d018a33a21a0c0f902a10ce6107911084db13941bb4177817a31b40bb8c2e831f006c01481ab009506360e191ee82ef099c5e2404596ca1754003846d16d20114015901107ba0d7c21280470c3e031c0648091078e058c80f848c82eb001c1f58c5882a300246144143978a097c0038ca518b1002614886ad02863f44004814b853e0a8c58b404597b6100c5b44009800e31641f980bd000e31640a58be5008a2da41f58bdb08f6002420186251665052e05e800718b20fac02282910d5a11ec0a182651a0e300c3d4814b0012) (ReplayFast.packedGroup 6 0x3f6453b45118c2a14423aac5a126c11d3e41b861a8403365c6e882011c8d1afe6df8ea304be397a305c6bf0ac6186c305905d00921f0c455460b808205b42e091b5063601240fe80b720961d94163860a8e973fac6a446bf8082186c2e091b50d6b03e405f461b8ac61ffa2f1d04f1145158e2be80418082171a1b8ca0713fa0a6c4ff403d807a037c1b84541804613cc0d6876a887f06cc3aa430d809e177c18643d3871a10fc1d643d180e21bf41c6405787620f4402b8d5e837b16e483340b990e2482a020c04910de1f0c05c908109c617748228085037a010400b41bd810a210a05cc61b1b9e012445690ab017214141e981bd11390f4e0b69066837b22c445690ab009202e48668025208a13240c3861b0a2616bc05485410522158c2f193050fea06f43c6874b0e9e1ee47f0878307a632647e08ad08ac742ac0a18d228a8322c405c88ad215601248668025234e330c82284e1028621bc30d85af01521dd46958d211a66350429f85631a5e0e5c69683b1161a29d41528b288173186c05c8dce80bf150402f40b9809221bc30d8bc3116222b43e18f5f0b5e1dcc6d9889d1b4e14fc05c87f302da182c2cf887b09c237442b186b5072e370c02f86bf23162fba2b1c4d50cba158a02fc05f076249ac65440b9915a227430d8da7015202e49ae80290ee9186e30d88ad21560124866800d0f8621b230dc8b50c3622b4054889d1c2e137401481ab1a2122d645690ab116a050c9ae48b5915a4d7405c88378dca03e48da40b990de1b9c45680491c8a02dc05c8f5f106e22d42e680dd24960a3a45ac049055d20de4568049089620dc53185c90d723cfa30dc8ad215601243e1861b219a0034436461b8b5e21bc02487bb0f8622b485588b10c3622d405482031c02227401481ab260922d6456935c8c37080c05481430c36380444e80231e561e2c3c686ed0f720f441d7918b0d7e32a471d806900220e32458c271115b012443787bb03fa2e6404c80670b4223ac82e45dd8bba005241bc1fd106e391216cc3fb07510b4616882d9143a0b9c51445dda1021772437c1fd10223b9402488a31fee21ba451c7bb2562435a44fcbb318c6083c5e1489d9e823a821aecdbd1d22351c0dc835c8e8f36f474881b91a8d186e6028c6304062f0a302c5010c350f3e03781f70b4223aa16cc2d905e62882168c2f105fa0b9458040bb8dba1a1a024c6050092171c02990fd017645540fe91770ec20f3c1688afe879f45541e78cce8c0b069c05d805321fa01240e685c70b5e02a43a6835d9b7a3a446a38e8709a2006c8e54049809243f402980bb22aa02a40d381fd0a4e070c827835d073e333c8bb874715fe36f47048d471d0a00a498f435d8092070c82785270a5243f402980bb22aa069c0fe8e45258e244c46285c90dba4dfc8bb812901523a2c7048e931a8e00a49828e85073a0d7474783f70c0a3a32024d0fd00a602ec8aa81a703a614a429380490b820db48bb8ccf0e8e22740fe8afe913b0e7c6de8d471d0a1374054804c8093014c0e490fd0176069c02481fd1c8a019c8ff85c90dba226e8aa937e809302a47458dbd1d26351c26b801b009201347424049815216bc1c992751d124ebc0248e8683ff30140ff8bc2840b36ec0ff8e3283b347a40ec820b040a36ca42cc1fd247a2162431ce6f1b06082c6dd4811902236f46c2820f1d2502ee88081fd0622440402980bb03fa45dc82e8307274606044554859980a47ac5d942b3899e132c75040bb90c602ec66782b3175d02ee0fe886300a6059c87c80bb01322162434c28b111e1aa435c8f4e90c7218c82788690386171a434c86303fa3194437486383fa218c43492c70fe521a62e3886910c707f487e92c710c5225e21d808a9127151c3a4488f8f6e0a2a444c1691eb122163db90f291070f6c825487781f621da43fc06f23b911ee190847b001a4ea4478486582d20c6c7df900510c9154e2a984c690ef03f40e4487380de07e2438cfb50c9d21be41b8fa890db232c435c8ab20b918be368862e90d331940e380be89b3136426e92d31bfd1936270867108d9192616986490c99219e03483c290cb14142124863906e1722430c4df273e4de433d867308d9217e5248455089e290242ec64f20d91fde28193ac868b0c740bb83450fed216e2a9813090af192416947b38d62215a23cc7b308f121668ed87b5247a02540ab484d8a9e213242bc5530f6d193e327928e8b8b1b742e2485389ca2f3c2c44851897e12c42c4484f9f164602426c2c503e921261c287488fab2c143ea8af6908b0c3c0b6808522ee1d8406182d3012e20e60c08016906f1b7418847618d4e1d8241acda10c46368a413c2a703a52096003836e903b14940ce48198d620b04147481586c61092407cc89027e4ac42598424901b1edc0bb4807801a23aa401c0a1002d200653b8a6f15024f2453d42b382ce026415947ff83fa0c423fdc36303451fde32484c68fd73d8430a84c68fcb0a5c92947d7897607e23eacc571681193632684c68fa3284c79c47c99b3618846ce47b78c2e184c26342b3844e0acc19081ef0586210c0ab476389e21d8a3dac2c300de30723d9c2c302ad1ec6339867b02ed1ebe5778297162d1ea60a0815301851e9648983a68f3b1e743d28f250c4a3c6a3d2c6230c4e3c7a3d1c0eb01ee055a3ceceef1dda))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c861078b6c8d77059439d46af8302235a1a6c01100020d32302c06b00de0f7a2e8ca6308961d9452943d387a60e9a2dcc3a7071a117c1d64427884e0bb417d9309163d166614592c91095159e327830a8947223c0be8286886b08840fd829384420af411241bda592239a09ac7af05264c42008c435026a022400841af8e9e29ec8538a6e826b04d40d7416d8d6e06a45e1413582da177400881bd0442128c1d3813508be4a122a9ca0115020bd453742cb8c0e0b2a2a7ca67151e2a3462b8a6c85c70b8c51a44f795ce2b145728c57159511ee36485f90c5111ce3ea8b42886b014c0d74427945a108451a441d8976153c302817686f320fc20c416f82de40221b1c3e108890d3643d855285c7287c51b8c5714350aee5a48a350e4e2c2214acadf03122bea115cd531c2606ac6e542298022022499a41bd8b0200420d7d30d002105b687d801081c32a941508ab6802300440d78053011b4b84435405d954a1c8402e40578fd605da008c057030e1adc148801101c2059c0de81af0382070c155905d0ec24ba404c872f249a1b7437185e30119038602b86e502da06f407081c10386209c88a9177052a446a0dec1870d6e00cc8bb852481c305b48aa86e500ae05f4070841d2156168404c906909ee11ea070c1870d6e419c866876106c5015e02b81bd2136004455281af00a607342898167037a08a482e8097203a0aac1488011156e2a6430480110afa1b9c2f180e084531b7486941bd837a015e008910100ae294a0dec291002206f40d781c70556417404a809721ce144c1158b1d04522a6c5618aa70c1217e4314882f0f0e4b8c508422b91ca005a114cab715322ae45528b1d0c1217e41bc834c837b06bc02981cc835f015c0088a5281c31c8421a40c185de1d9a046ca0b15722acc8288aa480af069c0608057011a14148c981bc811b030404681af18ca059c43c801104520a64135822b01ba0a3494686a90d62109c0708017012a10ec87b422988e636ea046c0570182069c04685050ace06f60c386b702ce45dc0de408d834e015c3e1808d01ba0c7c0b380c1017e417421d8097002d03b66de88f71c11023602b81a70f863d7c04680c1209e059c43c80110152417404b901d18e61fcc43d84e3152a2a640c48d351c2e382c7068774811b03042318057034e004426f85bf0b8202fc3e187bb279a34ec2dc80fd26b5015e06081750182236c15d80dd01da069c9e981870d6e059c0608879002202fc8bb905d0ec2419c21d8525011a0d8c02b86dd0dc62a845598aad152a2a9455c82e30b3208a215dc0c111b603b40d381870d6e059c06091771039068e2d0909081db34e4060c167034e013c07681a3209e004407c8c6501821ae435740c185760302076c0c10dba069c07687550b9516e62f385e302df1ac43f540ed81821b7400881b1020a05bc9b285cb0d7230642f140c1809e059c0d380ed0182068e0a187bb275242ac04c83cf0b9903be151829f155103060d380ed02ce013c91580ef01ba05f445580170b9a10ec06040ef834e03b43aa8e1502ce013c2e880f918ca00440d182990b72143407785e31cf517462e893ae8b73069c915804f0346067425990ab079e16e2076c011209e03b435c80f918ca1abe79f876481db1abc0b7810501d91abe07c86af01db319482780110eca03bc0d380ed0a9a0a3426f86e68d5f03e435d80ed009e1abc80e81a70f761f0c00885e70bc61aa47a781308d5f069c02781670f8649d447790b681db004407686b90b3a167c0d8810522be4f140b785e681db06c4186911b01d90c3635785ca81db38543c180ed009e059c25c88ab002e055c08a830d15fe49523c1c167002204149b285e70ba24ba48af45d1a16e17442e3476595322a545a58aa48e9b0c44737472185da282a381c2e9153d1a2e359868a864f1b54193460b8d62216a2f1c41f0e0511864928310835f1adc23081af03522dc214cca9715520a6454e44618d6e2e140d58bc8887f107c2108b9b14a910d65528ab72652282a1b6c187033e039635b836280bb2a943918ab280af09ec6eb82d2808301740724011808215f421a860b22aa0104008843f06da333c9bf805686db170426f904f0a0a0db202bc60b087e10d402080111d1616bc0548e3500ae1ea428184608bc306ac704443f886a182c094835d810a232a024ce351d163824743805f1d11004621a80410022012466785e3209e10d430580410b5e02a43a6835c8093004430580490b5e02a485592d70bc636f46a3835d09a2006c8d3843f1c110046305915526fe00422b1c035002d004621a80410ac60e7c30590ab025201242d78c2b1d0a1784019904d1c2a02141d0801108de3a3a2f0cdbd0bc24b5a2b1c4350c1601046678721209d015e1cc8e8700ae3a2221ac0bf0ac610d42f1c60b113510d6020857d0082182c0ec804903fa1d9421a85e28ecb182c02080c10b5e3a443b087651d0e1e0c74283910736486474787b9889211ba3c1c4f11b7a361400f81830ed51d963058041009216bc0548c191c2a3a447458dbd0eca3a141c8839b121a3a3c92a874e8ecb322c2a0878d1c121ee468d93ae8bc31504704446f90ea1784237474f950229ec22a8a008c37379c6b081b91e41024e049923e8c17182c02081fd0e9e15f430d911b1faa02fc963884482eb05d48fb4615883e) (ReplayFast.packedGroup 6 0x36c14e8a5d010a294402f89fb05da0a843ce8dd907fe444477440db810a0a7406d902101ba037c53182da81b7056406d82630cf619cc042830701960b542aa805f053a4014000812f05a60b345468a0714e6271c5488f9f117a11445418cd515110b4e2b6857705a6092c442412f82b2036c1318683010a032c02f829d14c60b3473d8e7d151a281c53989c70902120c03e9165025e1e0a131c08504c6408406e8a6301be0a7416dca771cf5098e45c812901b602140ac86770cde13942fe826314c615cc26387b701ca3cfa169c56d10f62032131c8631cde3ddc10240db810a0c4445c8085062204a40ac829d179e139499291cd110a18c45318800810b056414e8fbf1fb648440428a5914aa29742108a4d13f60a5c34c8a5f0cfe2152042c263010a0564908867f02d23efc14e861514fe299414b8854810b05a408380db02b221a40088851002e021487b426382d2098c3708fd084c7222490882d5053a1d3a105c2631175056616981590f4a1f0a0acc2d304160b5416d805f053a0c440ac8a5914ba296c4fd8a5113720b347cf868108a20c1c4628a5682b30b4c16d800104160b5402f8869053a401435d8a630b9a05643f28a8d14e6281c54889c7116a1b6c858878300fa22363c2812f267d1f963f282cb220a189c8f847e59102189c9a846bb88063ddc22542d384160b6c02f8869053a40140b48fbf1fb6041c06d905d02d23f4437086a705a6296452e8a5b13f6293452a87e513710b4e00086bb059a37ac187801705a6019c56047e58842303c1e587df0eda1f9452f8301149e0a5c8d447e58c12057c3f246bb951a281c54889c71f922a4a105c2db00be0a74908888d1c8a296452e8a510f861aec10547c3853a408406e80df0f852236908812905b6017c14e87a50596204452c8a5d0416294435dc2cd0be6223435d8a54911b0ff41f8914b20110b2e1658f768cdb05a447145d187fe1dba21fc66d14f50b6e02f85c6841729645288a5b137227ec8818a5e80bf14cc21f820b10d20a74008908d00be2e6c16d88db14ee20ea16dc4df10d223642a6405f8022230c105843f053a174402f8a631119017e434908d1ed200442df83990e924a0416d8a6300bd174621f85bf0b82137c06f8fd90fee05040088001024205be2b7816e887f14cc1058869053a16bc84685d111c23b9452c8a5d087e38fc7658dc911ba363a470c8690ba223643738f3e91bb14fc39047c38f86296452e8a51109b293452a829b084239ea3e1ca63089517461058869211a3da446185d08417082c29947a582fe21a487b82cba042019c421420b90d20a740088f770596137c825923d0b824114280850307b63dec8d9884d14ee082c46d42cb80223ddc4618513053a1e943e18a7723e229745288a55059627ea3e1c8c3053a3e2c45f8a528f4b21a40088f770f86037c3fb853109c61b9c20d8f4d1ef61e92446ce7b1a8a360c73b80ad11191f0e461829d0f86236e52c8a5d14aa26e42108bf882df10e40b748c382d22c82434c13f20e91f5697c89c6853b0a740ba47c394c6100a14ec53304e614148c98107027e23640b4904b11861f0c3dd86e7053a21a445f85e70bc62e6c486803f0faa423246cc01125023ddc84690cc853b14cc139850520961b9c8c9810702d2230c0088f4d2752178c940829d0805235e46b8d18917f2044436830691733d2445c88bf1d29235e6ce81b91ad9230e4618e7a91ab0f0405190cc91a7402c73b450b87b6131a1b4d28d06d2307c285828c8e9f29f44e08a7b0e9e3e7454048d18b56029412048cf80fa28c2466c50522a50b6616c83a69193003408d8524918f138c81e47c98f92367a42acddb11762154180824c918b0fc490548c39aa206d46e4450d88a627aa20acf831e9a105420b850d252d038e5cd819d234e067c07193ac9183164c84b425984b236e2131d3b71bca098c6fb48bf84ca36f245dcddb1dd6099c78248b99e9239ba45bc5a3077522d654683cb138d22ce9a3832d16362d7a177c2ef16320bec51148b1a4160c2a413c4bb104d22b658b851d16290b765408a6f05ba29aa177c2ef05da28da451c46b0759121e2408487223122760d68f208b874a9c2e1489b84fa0afc0ab487990f239fa447cba5234d1ece35c87b2911712a483148798b663a0243aca53156e147455a447d89ca11f4337858890bf088442f822490e30c14112486f8d2a3df2362c31b065e0bfc362486d9dca0af440848659b7a4444742482f83fa20ba42fc1e50615216e6e18e6104be3ad2425c29304a519f633e8852901b0c7c4064847a7ae47b2127c2c91fce093a422d08b20321a3a3ffc0230ffd185e30b90d487c70f8c26348379f320d82417c9131dc9209e2568588859b0b349a18e7f0c423a0a407c5a307811ffe0108d688feb474445947eb8a3a39fa3eac073002d017e73b8e071ce638cc02f8e74813348ac0199229013208f2105cdc91b1e082c74647b588fe217a3d7c14310c91ea60bf871482a3160c0a8478385e224823bac0dd25e51d9e39d88fe8df708c4407422984521bea23bc4d708ed17b62f688f08c971cec423416d82da309a1c4c15f1f710e1e3258386822f045c1c444fb8dc213ea090c22902411d9610b87b4845308a4000473ba5760002072c18701c90d2e0ad834a8b6b1b442da472f85e2222a393c15f24bd)) (q (ReplayFast.packedGroup 6 0x1554148911720b61aa409588c3056a123c34c85b516911a6634d83cb0d3228c234dca330d330bec3f245b58b6a2d0a247c9e313ce279445d89ac856b0ad446e8b3f1462123c5a042b593ce27844f28699135904ae15485870aaa04ac15a905b0d52445c2db815b0d8e2d045a28b4911b61154649869b1b511b1e20a86c7091e2cfa363c415255a16d22dbc2e32252219a2dac41f168e116428e80df239e11bc2db42b593ce27844f285f911e504ae88b82a90b0e1554148812b082a0ad45a08b451692236c51a816319261a6c84b42b5856a2cfc518848f91762d0a15ad21d056a17e447842b5a43a23c42da82b5146504ae82d86c7222e27843e1848f0256057c4da89a3134e26cc62b8f8d135244a44d2448f891e23dc47a89b291ef4ab422a82fb21a23a3c22f89ec91eb26d42da89a28f8727244fc89b713ee16d43e148f3935a0ad44f348f1968e16d454048dd87962d1c5a28699146522ee17d851d1d2108e61928238889311245b147c382be123a20aca8114fe29ec9568a00846738dc8888db2809b02b4026404186f601020acc0ad1a9101060208219017e010410b81d502b208cc2c38291082a34e40fe82ef11e110565378a7d1382464453042dd85de2192119c1fd0082085c0d388650b0e0bba0acc04103ca05fc2aa85870dd222ec16e8233046205649c8842b082905662aa91ed05ae056216ecd3923920b740ac441586424e4428787c3082922ee02081cd035f06540f3817f002d06266df8e9f03723522020c0410522161c0448189039a06ba0c4c0fd008202241cc83a10b0e086c0fe855505de06242ba858503fa0fc40c386b70252015c8c088dc83130bbc0c488bb2116115c3ab87bc917705644ed81a711752066133881891e3469c46e48eba3023e0c92648dd9b7a351c00d88dc91cb0734155924c91bb36f47488d47172a3a1a448c3bd0776028c826485ba2223a5a40cd1111d45192e84593af0c964dec11c480d9ad244446c347ff93b637148888e98819b371474c8d8d1c7a2244758404181fa0334020415982b2276c212cdc51d7a06e46a640cd82fa0332020c8e5008106be69c88c3035d08761928f6e808303d42c380410556066c0d3858703fa08740e6830b249a0c742c287ff072a0ff421284b504a222dc4064425a49a0694212803725fa0ef4406c6bf13b644446e247ff8a86400c97383d08a8710047da864f0d7e11bc8888dca87a311bc134cdcb22223a720cdc0f50642422c46e8325032a3dbc134821d002e150c1e89327061501062c386e901d203d40fe8555055e087416a830b0336010469c88190b0a15d440692cd0b460562020c2b1055e0a4413d864f0082200423788e9072a0ff47e286bf03b6216c3ff835700b61e2c3ca87510e26401c03f8e3d015a34fa474cdcb1d9e06e46a9419b91ba0c940cd85df0b99239e80486bd00ad239645590f691bb08e404e880291b3236446e48e191c24cac51b48e185f60b8458548df962a2d1c17a8a3291bb099c6b381ab1c61236e5a482fb1469236613381b9035a34f2462d1a7033a424401b83c29187270453e83cb14f5219e50d8a15146a26b45008e2114650626177846f10cd024e0c48092917b00dc1e045118b4614421e6c6ab07991d763ae82ae8a230d9428848bb9e1e44446f148b593ce2d1c1e48b2a90cf186c6f391111e251f567c182ae80af037c20c86a900ad1f0e21c88fa8b6b14742da40578d621ae402b46398d621ae435e8056837734540dd8d7481df03bc9ea4483833e039432284828aa712a425984b504a62212241c1870d6e067c0ce881d01ca003431c437185ca0bf4585430d803a00a4640420594620f1c51541d18f8643ec0e841af8aa606ba0e8c7c3002200042e385790ade1edc3e1830d09061f0c0e88889061a00442d78d1f040a35dc6c38d930a8235a2102c2050faa01f41b848638c4a189c6d2412f825e294a186c8630b021f0c0e8805f0022022c07b80eb26020c3444b48638f86171a42aca6f150229ec4e08a5311be29d2428ce811ce236ec19c8d82909b0fcc1d64007800e055c0aa809f002d1f966c28e8b015a351a3dbc7b71e7d1f0e44487c31e7e184c28081210dcd1f0e0e48a631b7639c46a2927b1c0d1e960a383c089eb01ac27a4479a56211e23c4c0eb112d18fe31f8fa28ed739c46dd844b22211d7e43d85c88e9f282c1748aa08e473a54749865d1d1d18560318866890735fc2d7861509051aee4df89c5277e27221b0c90506c119669978f33135518567388e07264639fa241c4831b3917b629f8ba28aef196458944839a32366400e8d7909e636743b58d988893114c5ac440988aa1022213c42726d10da62d087f485b746cc53b42d38b4217b2165c14b14de0a761508a7e837f135c0df818485334dcc3af40db9be63cd202fc0db00be05d452942639df2188477d42058532423a0acc9c114de29d445e8a7c80bf017c323853281b7036c02f833b0bae0c42097c9c100fa280206dc05f1ffe4014434816b0b9a036c531886281b721a4802805f02d617347ff81290596298c1028e6e810b4ebc1b4405f810a0a7406d8a5914a2297402f902101ba037c426405f81b60a744dc805f05aa27ec52e808514a229640ac900506220c1c15086450d061e243c2872b2692295c224920b07320f8452a84211aba1c8c0568d9a80bf) (ReplayFast.packedGroup 6 0x333204ac51d0a2d022626c8df0810705f401f801680a701bc16487d704a5013e008808300a614cc2978083009e03740b3831f08762424044817d0a5e0d74041408980a609ac0d8823b1195020e2978089010600442998083009e0374297807710d605fc25f84b1030204a4483882d09460c4423082912196042405b4083809e03740b3852f063e10ec15582b9002e065c0e4404f8022025402985330a5e0254027808302520454041852f012a030c34e8053009e04a40b38099002e039c21d81b1063a2d5c615411580ce005a061c0f9012902de5378a7b14021b6c8b24097811a4b545054095810604a4435408d85d60bdc51140838a5e004404a808d009e014c04b82150106026425c8294812f14bc046805301ce02dc027809502ce025c18d84890df20f7c453823d061e06c44578114812f0044183831d02e2240a046c167012a00440468533018605d445788aa811b023404ac52f011214bc00886b5028e025404b80b7056e005c0bf83b48d6b03e482e437190ce126a173c6b506e228dc1738a1e8d6b1d3c55c405d81c20172297c0bf00a6013c35a801121ae025400b84b902fa0a56258852f036222ba062c0c5052924368fc8e8091a31aa4358914b07fa1a1a42ec85d197509068c0824111a24af223ec6b10d4e11f2485d3670b9906a60d48ddc8eef482c3bb490982ce03e406188ab025200440bf8095012e20e48bb80bf01120ed623082ad242e0ed4457490584f63da238bc2930e2e10d2127c24f02ad240e21d8016835337e40d48e2e918b283c4624115822a232a1a2c34508e9240652b8a59089e297a47fd3531b991f0e0ff8c2a8327064c8e446758c421f0a2dac5b50ce923f67668e6504be372247cc2571cbd23c647887b691ef3af46e281b71ced154e86a8553245123d62c0804091e7066c75d48f187662212302c605002d2276713889d1bcd23961298dd286eb1b2c1ba48dd8c724b02127c06f049d0b461688aa282f700dc0bd489f8d9e420a42cc30119bd1bee42c889e8a97051c37d42358a9608d2220c07108811e66000801112a10d2e18c834a8c171ae4305441d8a961072326c6790c99108e2298422879305f43cc43b383020eca1bac3c906e91f4614887d0918b2b0c55e8453142111262248a471496113c52148bb84a2374a19ac335066622463559212911f0f3496542df85ee4d3416f8a1c8893112422a845116b9219e2a492db223d08d611a92b08c271524958425d84ba36e2144c4b50c260a222d4c3250b523dba42ed1450f1518e63548638901b3bf44068f02909305d481e8272901b18943138f368d83058c95c426384c63bda0a9c1530d821d221b7c749077a169c1b746c78bde133235dcf4d0d1e2312213c1c303820aac1df88e5084d19661df91a71121133626085a30e91109e1dd83bd006e4bda0cdcd53015a364202bc19b00ae14ca158c4c10e91066e020837b0b0e0e7c02b83f707de1f5407c8291055e0ac469c8a7703350ac6020837b073e0e4402b80f907de0fdc1cd800104f6223c158419b97f21aea0bdc2310339015e020839b0002139c02b81c707ee0e441cf82ab276a0fbc2959307096a140c12885e113b605ea02bc04100020e7c2c38057042e109c93180f9061607340cd80f5057e33342928dd4884f01041cf83910736000407c80fd276a07341f787ff056305ec4ed817989820ef202bc5750b0e01041cf83910736000427381fd07de1b1c93183f701f20aac9da80570dd2094412686750b9e0ac440692dd09820ef419e88eb059219642138e911c6a3a547448e0909e613340bc465997f21964746480d83ca066a363c58700820e7c1c8839b07ee03e40fe81cd0ffe4ed49f086c7084e1ef23ffd3af077e23aa3e1cdcd0f4b097c73446c79aa23b247538dc917f23eb20bdcd4d1b8a3a9475d8e631d62363475b801b005605ea020c0f900811a6e15f830a8d33133c5d8464b84fe0b040bb45e189820f022dbce9f222237322dac31d0499079e0f382388a87005c26088488a0f141c923448f898223bc1de436b814e493216ec9bb137a315c4e44233a0da1002053d08b014d02869c880a1014a0daa053c64b275e12a494c4041808210bc0534041a61a161c05380410466085c26f852b096a07848e68bbb09be14ac28184b50a660004185846508020aac066825110b908ce02084df014e161c9d38ffb03fa0bbc09542199aca097c6ad41319ba238640d58d58819b04c48d940a7814e02240208587014e485c10d81290432137c0fe839905de03342a2903d009103360d384df0a5612d428188b70ffd029e020921701fa033201cc039014d04ae6de8d470bc22192066c0cd0a660102066c5870082123c15581fd0082161c0d381c305ba085c18585430562069c1ca8fc504662034066812b1b4e36fc9078d22891f137c445852a85bb069c2c381fd05b911b6337867708d90b8e0ac8c30856b3a2c76082671b8905668888bc2825744440ac92368083010467580410256086c7e78041055a0aa4095832f042e0c6c15a89db1186422c69c91a7103a42443d242b580820ab4154812b05fe0c142aa8473082a0b8c15d92ad168e147475e412b808204ac0448fce8257161c020855502560e64154911720b61aac15a89db11860efc1dd91a71a710ad620a85b71d160bec75e88db0a3a2d1a095c5870082))) (q (q (ReplayFast.packedGroup 6 0x1a142fe88ec85cb1344347403d85ca00f42e344739ebe41aa195d19b0b9100f68ad803d06024f4c126801111120c6c9b688ab01d203f407c82e50dca05a42e48fa90dce3dfc3238c451dca0cac20c855d02823ae2195c3f107de076c016817301121afc40580050655068e77285e311f900f644480f922020b9437285c90b3a14c42718f5f20d6166c7bf86e722b622240b4831b0022068c95e901d007a055497d800d07a64a0495a86c4834713249e9910105ca1b942e481a308e629fc54085f91ab23a8c706834888e74f4c88082e50dca17240d18f7f0dce456c444816900223f4c07e825101d2191c9ad91b30d220c6c0168131015a076c44b82ff08e6475c2fc845885cb2224172851781fa0022172d11b0b7e222417280fd03c10b962c0851727a644040d1859f0b421acc2be888922b605a42d7856b1c1e3af46e282e50a823a62172c39107360e7c94d8ebb120209bc07482e48ad7004421f4517911203e437293d3220234e40d185ca86eb294c0ad83750d96294c53a8fc9124e29ec5e68a78881b1034050450d975e4d8a244d38303a512166ea84c708f3066412842e58a92085c5b5847883af075c172914e82a7054c1e4c6d30daa2c4a0a9cb410db62c5a04dc5a70e9204fc0a383bb0136054c07c83e70a1e140c0e54309844e23aa114c4d10b663dc4390421d900e01520a7c2571cd904660568fae822f072c072931c819303241f98008819300241fb80090192003400880010b7e150c114856f0a4e17040a78439022e0c2410e811910ed0c2694280670749053e2be8581063a0c6c16883091855046626f93a711e20692064c5270b0212142be856f09be16fc2e080090022000423683a50912005c07d80f701fa21dc47880c9032a00dc1e4939d23b604640a74489802215bc26f800111b912161fb800887673e2c1d9928c88db052438744638f6a291222ac23b14bd08f6846823d12220692143c4550a1908ee3918287047511867048d470052351c7498e85088313541a4431f919a16847b442e38f6643ca0a4cbc30292499c634416d88c603e40b642df8d6e061c07d83f701fa07420a4c14905c60b7c61342e382920c7c18d8a6285bf0c7c6f586b7030e1af418d875c829311040d3831f1bd60c6c0a482df05c5052691a814906361182220c1a703fa0b8e1ff82e2879f372c6c8820f1da1044e0899188849318ec124917c85cf131c11ac1990f6d07fe272850b08d907be26f86fe839f1b8c834416f809e00041bb88e282230eec11a83bc8127073c02f406f8d621aa4072848880931aa413f85b4801316042df80490012024c0e192ab0022000403781ef018b200c7bd406f818a0024049854923b64ac4037833c8013012406285c10b7e00241cf8229074210e421b8400801304440248093038e00442be82e70c8e179c00481d88283432c2f34111809203142e085bf09be0044000816f0451024e2c08092819346048f68516812701242df85c1018a08a421b857d22020c4445c40498b0200440498315018a15bc0a0857d0b7e000407c80f3002e0ddc444890326ee4e041888033079e11040244093818a15bc0a0857d09be4f2c7af81210a0a03241cc83a100224f6408881ff000218cc35880cd012507fe9ad843f1d71024e08893d914ee3f4c115848116822cbc5a18b250d92181c237869527561dd456d809315ed03267af81210a0a0044000856f279603140a086b10b8216fc26f81ff1f6e032432385e3019a048428280110afa155453b8691090a2d0459b8b430d92249c51844859fa615f40088555090a12041e3822b072a4f645158c41124e2caa064cbf901910b9e5fc883b139507fe0908505002215f42df92ab029f0b9c18781d90fad05062e0888281934d6c4e040c583fe17040a0856b189e1adc0a7831f0642412c3fb8a77018a03220ffc5c1028215ac627814f0636160491e82290dd607fc6558c2a8dd74a7c2f344af872a100224bc4b509661bac25784969223149c0e9490f8386231a484c533208a0742483c0010bc1240e02793709197013c4f248bd838a22be01980548e1f03dc387478989a21d4e0dc802b0c2d1c3e02787888d33189c34c408180b21d4c387880519e602041748c1680e301c408048ab81ea03a444b48a78d521b943ae486b8daa18a205dc77301751a3e01481ab0c2d0906120868e8c5f007c920862e85bf0c7416f8c2a835337746d681a890cf377c31386251bf91de62568ccc8adb074c02f450b8dba1384337856d0b7e1de4285482d9f6a482c12647d78fca272a3a7c187239117d626985f51f29078e29f81e28df32e2c83d8c8a8d6b088497681e906151a7675191111ba11a2e355868a86a3003402ac04f00a906360c680f90d0d063607c8e9b1b9244449ad83511d9a3724627826711fa3a340c6827b25fa00dc19e4687a6aa4d12331c067042a1986027808a8c5f007c0c2461780363eaa297c9e500fa28d228bd24d117a069226ccab513960f2c55944bf9cd2350c0dc8db889630d9446e44898506067a1dacd691a2e06e46c9435d895a094215bc4e700810a5658a8a33167217ac5a342878cc2198c76c423b9da2197c769421989a6132c76b41b18d561acc343417fa22208620b8c2870c2e43ca0b3c4d7217e2e4208ac6450dbe1a1a061d03f0c5d02de5008a350a3a28ca04cc27b1812) (ReplayFast.packedGroup 6 0x194171813d08321aa47bf805d23164bec2948011000218e430583870392069c08d813b0679046e0088001000e046c0f582c31eee2044468913f118a4e0423083fb1d1d04f60a2813d029a0cfc0aa406781be0b8c032852901920044000841b082e182c1f7834500ce0c6a1a2c01100020324032841707de069c11183f107d60eb431f808b03fa0f4218dc3eb07550b8e17180690022000441f8527011607f41cb839300ca14a406481a7253e1b9c1348499239e11ba171c5290a4e004400082e311ba0c6c006838b20390c6e293801100020324032801706ce0c6c37392be86370f841f583ef17c50b8e032852900220004171855101990b8e03280c9034e00440008ee50442037c9f083f107de088c1f582690c7e2312143c3ed16f50a1676c82031c8d07b60fe846c80cb0fcc0328876838b0e4c3894197880e0a1c4f7845113e503860fe86eb0e190196032805d07ee0a12032c05d01ee44040758529274e071406481a70022000421d846d03fa005c012819700c900ee01b803a80bb017429493a7038a03240d3801100020384802803d03da089442883ff07de0fec3bb86470c7e11bc73e41ed838a14a49d3805d05c6038400888d313950386171805d0a524e9c06485270022000401e813501c2065c110801703d207b435a84c7110a1b7496c847485c7017429493a70192004400081fd08062044772803d0d7a04d41838885032e1c52168c03d062105ae0b585cc847b0b5c737405d8a524e9c0e280c9034e004402e8025032a065c94081fd0f5e019609a8dbb1d02351426b861680bb004400080170a524e9c0e2806300ce08f431d918105a21854033806900c6019429480c9002200043d9908d0c764e9c29387af0b9a05ac17183450d4e1b741a6824b0616087c722831b0bce0172168c0670a520324008800100d21ecc031908d00ca4e9c355887b0b3e173409e828b049617943d79085010e466c18882d10a6d18ee29493a7038a1a0409f8699104a019c034823d195e3e0c7c5863b010920960088001002d1a6606480110002003401f86e70d251a0629493a7038a3f6233cc1fd1eee2202142c0c9075909fe13f8285039117fe278869887db013c33f83ff07da37ba102c20513590fb61f686790bca06042ff875e87db1794941830304a20af40c085ff0d020e4c86583ed07ea13347c189db1d7209c42f3481d9a9244446914681a5060c0c940868107460604477481581ca0682405d1111b9d14d66e582611cf9000e00185348697000c1a547e980063daa398c0030e611c2e001870a8e3f000c38f46a580061a92338c0030fd105de33c867102ed200e07e87fb81f6074a2ccc8390b311fde01492588faf191423a47c38afa276a144c5a1051242440e84387870e18e2179c2f30aed1ed6427836a8f63189c0db9014830b006c0d581848203018c0328100894322bc234424f89ca19dc2b984a1098d01c6267835680db01b4038403b8076065c127476982c24e1a0adc15b08451ade28984688a4b149435b41ff8cfe04a40ff414982921da20b7c14902dd08f60a4823c83ff05240ff460d82921832038c14900e113d60a484f48a17052428547a98292226a325c1490c950d160a48344849f052412746058292181223ac14908e9001e0a480068f470524464447d829211f23bac1490f6110760a4841c8c9b0524326470f82922092381c1490f4504060a481008df7052443046f38292205235bc1490ff518be0a4881c8a4b0524292415582920552250c149094112660a4849881e30524078443b829210ea21cc149087110de0a4843687cf05241f345bf829239521efc14907bd0f6e0a483da86ef05241bb433d82920cf20bbc14902ed055e0a481568b371b8c2cd45418a822ad22b5c14909ea07ea2a0c07d146505460a481508a6f0c6c74541f98f5244da0fac8ad14dd02760a481f903ea21cc04e833c8a5f1b942df44b182d615aa1a1c38f27690c8601e82ae863b49347c19034822347b448981108637087c722855c85bf167c8f688d4845308a489c8b90853312c41b7425582921502108c59f05324f6205bc875016e01f4097870f0a5d06b6020885282db013c4ed4115860604520b3cebd09e23a920acc4d709a23b52059c08f0165016e1a1805b0de505260a48c6924ce2f0a0a4c3ff02b2052437d8bc318621adc0d6911082b3056416f8c31063a0c846158c0524b630f412a911f246a07d46318bb30a6e1354108831d063605b45e1862f02ce0bd438142558292095447a822484ab30ac613926304aa308a0acc1d505be30c40b687c302b11376028801685bf317426e8c6302922f0c0b686fb05be498c611831d06360c1c12b8041115113766188bc302da05245d986fb09ba00840c287410f260d5216fc2df00111cee26790728e4736540568ebe8a3700a431093b92046122e0d9851a884310842454713a4423b02387c51d13c5011e05680190e121c4c02380051f3508be2c9822e8c1f1b4430746ff8cb2276a089c63d02251bae0a488aa84830294120434182920d02024c6b900911b1e1808cd6856f15ec15b46c182ca013c36046c59f8222ca35ec1fd117d1ac60d388488b531cec2d4463b83021b1a319c149112d0a6628182988bc7013c4dc45bf8b9603242e4459b82d646322b5c42f1131150627a81f68993478400880010dba)) (q (ReplayFast.packedGroup 6 0x11dc2918e0f1d7203e46a683fd1d8205cc15a85d9199a1a0c2d788268a473a6401184d1086e13cc28f80710b5e19f47604425884a03e447b44779d323714888831fa2ba09c438686631d15010607c8d4c801f37140078ebb0082038673b826507fa3b02020c00f1d760ff407c80411d3235346e28173056a49ec70781c304f645a43bc831f2079010600783fb1d75003e2ed80f90a46176c6e280e11d32010475b8d4d1916003c745825b1cc6326c2e2400f8f161efc27084371d72003c7318b8b08ed176e29184e11b8a39dc12b82611cc60a1c7454523886e0104070844d080103860208eb71b8a10dc75c80e100120ffc760813d1a9a006c1328e77121e383c7e980290a5a3a94291837e8a5b140c2b140e181c206fe1ff8ec081c3371475f84d70be604f46a682651cee06fc3a082671d1605cc2968e0f030a013c070452d8a0a070c13d9169118e2104846819e837f1e7c6e28ebf027a35341328e770036138c29685af002203840df93a71fa514b60208eb71b8a10dc1328e7709c63ae44878e0f06fe11de20a8ea4827b013c2ee8015027a01741c140419b8a0fac02083f11d820fbc75d8ebf0cba3a64645878f100a099c12f84771d16398c2968e3c808310dc00485db07e20fbc02086fb0569176e6e28e770b9b09941f88ec08b8b49ec70745a989c24e5221bc4371b8a09942d445ad8ef240f22d4c0fd1ced10de1fc8ec080e33a6475c80710c421ff2007c3ed001d1056281841687b719fc33b866f0b0615cc1d7800102220f642fe84c702a2203c45b83db028e0e441cc901b15fe3a147438d851d22382441b873a87b319fc89542f9886e05420c1c3d922f201c2065c60d002d02e607e8183276a03d407480f9009e0a4401e80cb05561554177810902a623cc3f2846f06164f3c05c41538b0218ca084c9e7135a27844ea89e50bf21c9a065c183007a03f49da855505f203f40c1803d082a0fc43ea8009276a03d407480f905224d54234803d009e222c0a9869105de21040848581019504260ab8109084a186c3f2848100ee4c2c5894415830600f41778183007a03f415780090aaa4ed417c846904f600f42c083110f790be65408a7b009e27040b18a6f01fa0a441578a7f018217e453b8727244a460c5174183809e03f49da80f90aaa060c02083ff0722015c90b82ad03ee230c20a41f788d21bfc212418383ee214c41380fd276a013c15a84d905f236f43de818304a20aac46142f985ee0be451b41f781fa4ed407a80f9009e1554188921706623efc15681f708d2109416289da863b13342d4831c8ac7137c20b4551a3ca2d1229bc6c10dde289a298d3810e9914ae12b8e6a8a53373c293c25f1cd5126624c939e8a4b141420b450b89c6105a264c4b30956105a251c0df085644d224cd3930a65120e3d4825288c3167c9bb445588fa19dc21b824e829f09940a7441d89be074a20bc53100ba14aa203c39309c6420411e43d18d1a11521c1c4e3262e4324295423d8bb60eea09ec3f70002138c00a860d07061a8409e845b120d068e02e83d10dc608f40d1805e847b0da402e83d10dca298c1e886dd0dca16841b4840710d243ac185823c880f16840088001100e221c3028f8e87a300247d443b385ea245a1d5c04f00010e2e2818374846b013c00084a9096608d21c3d185094508a60dc822886eb1a5c02e90a0869b1bc41d887a70f350b1e1fb81d0858b0b1c7a682c510890b1e24182c684bb099c12e42c58d760c04162908b058f067c31782c706d90b162a8887f058a14921a2c19f08d10c6e010801d00463452171d28d03320eca16bced90c463b52169c57d0b8a2e9c264423fa2e21cc210ec05d0b8d08366508f9283ef29f454089c1140204bc1ba41eb80ba07320d1c04f062a00047af87bb03d607dc10188b901e6039c07d863306ee00249b8924b0dce068a101d06b09c21b74285875e83d7168410e41c5809e230a0d5c04f00023f6401a8315002d05566ab81ab1b9d019601783c280bb0194323805c81930044000854280cf0c2c149831080bb019406481a70022000402e81552202019c6d38d231b9e00a42208dbf07fe0fec31f81c505ae0c2c6de41c587de0fec6e5920b08dd019e033815503d6440406481a7002200040e291111d420fbc1ff83fb1db218fc768826708de22c474941eb80ca017416981c9055603d407480c9002207f43198ee503d620420e2c06702aa019402e82d303920aac07a80e9019200440e281fd041a080c10786331e9636140f5c4f503ee0b4436e841c838b135c0aa806500ba069c88881c507fe071e6a4868f1c15071626b815500ca01740d385af038e356470c869d10121bd429e81c51d69071e0338155038e069c88885e700ca01740e482ab019216bc13381eb07f6352435f84611012093414982bd072e1f020f5c155034e099c12f806500ba072415580c9002200042d7863f03d6350c6a9882d08dd07ae404801b0a7e06fc7338e41047e3a3a0e3c06500ba072406481a7002216bc7658dc9023635440c6801b07fe0fec76681bf1d8d055603380650a52071c0aa80c900220004073805101e6181400b843b044217a20aacdc91cf6099412b82611d9a39941438e8c827b158c2d6411b8cf247c2033c2e300ce046c006901d013e0cfa08dc2e30192046c1f783eb0745046e03385270192) (ReplayFast.packedGroup 6 0x8cc4078017248e4a4c2df4233813e166498e401f81c20334136805f009e05a400083151fa21aa4355801f0466096c1e0426d81c203342de81691fa21aa4355801f04660f040a383e710d108ce92390050e1d038607084b50502222c10dc2530169038601e937881b7013c12c40cd809e078422140bd89ca137c2bc804f03c20b22038c0bf019a02f4908807124ca086c06583a4819b02fc908807124ca086c10b85850b0207841c8839b01c205b42c381e11fe605a444c86a723460ffc406844901b501c62c080bf00e216142c0916b017e14b45f081ff0aea02f47f980cd0d4e13748d18232817f107487186e5091102f6027839504da160447a83a108d6117c1fe8585017a07840009211042e038412c40bd817e000405e800d0cd902f69ca80bf03c20bc44ed880d11b62d2459d8b41146a2d1436580bc85e302fc0008335042e01d2164c003059a09d62a889e484db11ac0f0839504ea013c07c81ef055a00f413641ef801207ba13ac46b07d607841ca804f007a05a49bc8fd10d521aac938938504b109b60fb81e683ff01740ff806084d72e841bf42038982203a0f3c26b000503b636a82a122cd03261e586d902c201f468582f1111a1e0a05dc4ab0976151c45b400f80ba469c16f40078406433c00780c925da087c11284c924c21b9c003801101f202ec02e8f5f20d60a44000803d01fa210c20d80ed274e1de417787bc81db017417780ed1001001e008800100ba140c8d3803d108603d43ae82c9000d031607a826c801f03240088001001e079c062400f84060324282805d06d2003a101c581019102ee064805d1ebe15fc0088001040602ea064c01101fa002424b827501921b747bf855d0005032613a80fd0012125c008849d1d1a000c2ae85e7087a032224ec0090022000c2ae8f7f0dca4e020a4c1490115125e4088e4503fa00447bb448f809e3dda0b8c171245111864618461087d121e37e84a2886f10dc53f41bb89ae34920dbc5010ac506d60dd81b7036a34720dfc2ad037d12163d1881482d74014434816a890733c43e790c288fb117c2ac417786ea222c28084ff02ed11de02786ea847708ec55c445788d211161668a7e888700f412c427184e20a32220c0010982096221bca130fa239ea213c48304a10bae17682eb14150ce600e80231a450a161428dd084bb09747a342f9895a0ce2086c2e102190b9e33b82f88193167c06440b3879602ca16fc05d05bd0ae615c82e6869b12e41a64425884e196211ac2ab046905f60be8484840f03e42a94081840e02021bbc3230d890b9e15582e686df1a9c24b417181ba05c21b1d2f5167d0d362548510867312ec2f28884866f00044ed838108ae0c7c254835907460e942c283370d66110c940917e866f0e045789385028e0d8a18fc381066e133218ec3cb0005084e178807d04250c6e77986211de9036e06d8efe85b3362c6c9834d1b110ad632c846885030bfc9084183899e060a138d1bb208105162228443028a46f2137cdd11db23a8c6cb84c3067109664ed8002829f05d445440b5816a053c12c8dd084db0a04118815683d707ac453426b9186456421f402b8056110212dc14706ed093e990800102f1077e18d8cb71a5200646b841bfa7020c4400a41ab9e9a1fd48d34191a51a020c349418191160dd20b9c6cf0c222252094c5351d1d043608691b680c345ac8354041a34e42441e0403180823a3200ac0030062005403085c706f605b2018c129006205cc1c9871d0d720fbc9388507091d05ce018812907260ac2018c3590061019602784d880630fdc0328381071e018409481730bba240c02a81df006200cc355868b0b464a7c249846f1e32227453b417380ca04a4065c0510195019616c806180ca01841c88129013623ec3188167a48e05e2070c71d00eb130403a874906de4a7c2d1406580c216041cd8e8b236205b2030c3f701f20184032807187220e0c00a4065873646c4030839b0722139c09483ff0f3a223c00182b113e1018607c83ef07fe000c2be80090c8e0e6c1c885550f3a1d84676844300c2112478c406196922d0458b84871675010673786271d2100d601a8064803f037c0d5841a801f067c1f282ae800710dc75c800f1d7a000c00f8621037d007e0018041073e000c02080611cc60ffc760839b001e371475e84d107de3adc2ea801f0e7e1fb42fd865301721ab200fcdc51b1a007c001804107fe3b0400784251d7a09946388e77056a07f41378549057a0272030c0031b8a097c0df404180c205cc0308dc50d5a010421b8eb9001e3af40308ec10c423afc00183fb1d760fbc75b85d50e0e206c3fc88230e863714356826718fe122c745827122d2383a030c3ff0007003c2128dc51d32444418f80e11d763a646e2800f086e322c3c687f90f221fb401184251d7a3ae4621855500c23b04038862109da13bc7a8849d0cb6195c001406181c2371403081671cc6096c745867f0171059e03084e51b8a3a640078425222207f475e8c8b0f1a1fe43c5874509a206042f28c9b1bd6383c135851f032216bc752860108fa093a030c4e51b8a3a640078437084a322c3c687f900463af42688eb91cee060c31387b104ae09842e68e0f093a13ac0b38e631d1605f42d785e504da018418e40e19b8a03846e2800f1d7a109421b8e9919161e343fc911103fa)))) (q (q (q (ReplayFast.packedGroup 6 0x107c0088555015e0e0410286430aee476437780c0815f01342d7846f02cd025e9c080af012e01f405c41679d3a364476787631d5104860ba843e81ff15e4001804d002200d402e85c101f603fc1c8839b047a41141399089087d03fe02e8579006a2422042c4b508f101ce0398642809b013407d8085006a0fdc9d781d0810b021407d804c810b0214050c05d03310216296804d006a02148d382c6810b013401a840d0142472420783651e9a0a2c87d91a504960482026c581002200d4026937100bd01ce179855c809b01348c08178809b00d40398085001216040c9804d02ce004400080ff1f063e2c2f781dd098e151c19f8147226e094a0eec0350022000420e84c109ba183419f407382ce16040bc850f23024ebc926836b014a152419f91a500e6002497487612012004400080350af2461416784dd2009059e00490fb02ce00d4481805e82cf00240bc918102ce4ba48044179806a00240e541678822104c004850f275e167c3ba852f062200d42bd81670ae20e1a0b3c0350396085c1b540759ce639fc3cb8e7080e30004273816721961f0c1c8807100e9024e0e981f7118501d61fb816721960e443e1800102f2059c86587c307220efc2c3839f0002139c049871d00e9024e273800102ce432c2b987c307220efc0ee8587006a024a0eec50f11d60f8c8c0416786f607c41bd857513b60e4400081dd0136077c0b341dd89ce0e6c4ed8001063e00d40ee848903d107c626c84e7072207f44138001099a276a0f7c9ad13aa279c24189de83d3230c23788e88377136c0dd41e78e2e08840f4824c83bf0d6446e41dd806a12620e1c1570d360a3a0e0c431140a10242288a08836706cc28d41bf87f61a320dac4e30a4906c60a383250c5d06b642f831080eb01d426089f503e607c414c419d85762d020ccc03503a506260da88d68293079432740c9809e2d0451a89e5162e2d140648ab6822b0cdc23740f18b260d8205fc60900fd018627080bf009e000420b80612586140c86585e101b503961e080da819b1b4c314903f091901fe4358be917510016002807e817f05dc003409f8b261b442dd40958a0a105c04f81c30129027e04f84ad0435027e26f933b02860c0c112868d036204541a38533013e4c341cb83bb0199027e0e19181249a3e2c01f8225043e13243579260812b14cc046c57d0dba17242ce83750dba0caa02bc6c7060200d481440538c9616d2026c54912264ac419f4035806a160401a857d00a6013407293810622025401a805d0b5e069c7428e911b0a02fc01081c11bc23822026c035002205240264053809a06fc04a404d817e00d601a83ff009900d607c805306f6013c0268259035a00d41bd804f084a0962029c095009a07fc0e6404d800603e404a804f01ca015c029804d0df60732026c09f073202347e28095034e070407886bf005a01340ed40f186f6013c07280570a8e014c18389db057a0afc160852104f6422c257835d0b1219ec08186f2813f013c1bd89db084a03c4254809e81e30dec02789db0002025404f80710136073204fc0950ac60772046c37b009e276c02980e500ae000404a84e7072202340788147013e028c183818900e213740e64189877e062445b850f0eae19220c4cdd510ad03c61bd804f13b60e443a485a7077a02541f780fd01f21ffc2b181cc811b013c072805706f6276c1c883bf00a615243b292b10679014e072804f00ae0dec02984e7073e0e4400189db09b20efc1cd888f03b2184c3a4405386f6013c12c80f9009e0dec07280570006136404a81a700a6070c7e2808d1d0a351c1868e0880a7013c1bd80e500ae000c26c83af012a069c0468e951d0a3a446a38cbb003a1e2c3fb86ed1c1233f4743825d0eae14841df80a5211612bc02980f082733a446a38e8510ba3a1a07fc4b503320d32072c2ad012b0dec04a40b9954a2ae488c8ab0812f288c51b9119145d025600180950afa025c1ca80b8817b19a457b40978272013c04b843f08d2025445780be812f04e404a856f0afa02f42cf8659067e13e488d8469013e294c02783110116076204ac139009e276c46182b5017a04e402788c3072203fc082839511d2276c26c80950702160c237409587220e640ef83950702151c02780010b12194c01a819d08d2130c0c488e91e0e025c33d867301ca131c2e780951041067627d850d03b21b84339832f08d2469424240bd856e013c47a85810722276c4618659017a11a207fc8f502720dec02788c313b6136423480ff075e19641ca80f903be0ed40c4935511d20d4c24088ce81ff0e6407f84fd02a7013c0fb40ff81f6015407f804f115e0e641d0871d092a11a421f80028273145c299412f89c61052084c5b10caa1a92066c13904b101ae03580730785025e04b80cc81c30c443f240cd9b0a1d1c09740bf8afa160407e864701ea013c0748153007a0c4417785550522013c3f281088083067401b8040817b151411e401f807a007a038d16b0a5a22da01ac58700020f6c1db8454803f007c02780350dc2161c0f082ad22560aa40b4921704b20b1423481e6806b007c01a88f5073602e201ac01f009e07849bc81ef055a0aa412c81e7108e0d1200fc4c5019a007c01a859f0a5d00d60b48fd10d520ccc00f80bf01c2033403880bd259616242a380350936422c413856324ca) (ReplayFast.packedGroup 6 0x2ae02782c88153116c8c081ca80e300c4005401b809e01c2002c01b015a001408c40a3853e0a7202dc46b00b501ee004877280b702341694057899201341c640118022279a00ac0091efd00460b0832300620b2c19687850fc600545a4816100ae166c59a8003001200445a186430842415c1c0844d014608449ec91950b85015e00180110b36190c82b814708be128a00ac16100620c8c165832d0f0a1cac59e90cf1686005451b810f05de2d4200ad0cf08dd002e51980150016016c02b82fb168e1b1c1ec84fa80af015c05480ff1e0e002c747405b80ae02a407f8f071466002c58382e11d1d015e0548a3301fe2cfc0af8f07002a013c4f180570a820c1417f8b47160e470400a804f13c6015c2a082ff160e090c122812d15f1015e05480ff1e0e002c02b8ab500b6364202bc0ff167e013c4f180a9167228cc16a8b6f0e521c649008b270e4a1f343b8801502d23c1c005807b168e015c583863d229e075c0868fbd21b2075456e8af904860dcc1548f8b048101ee0548b3914660b5407f8b3f16de1cac41e8f07019d016e0548b3914660b5407f8b3f00ee2dbc3928771009e278c783801500160c1417f8b47160e372c366815b04be3ef200ac0ff167e2c5436d804f13c602a459c8a33021e3c1c3978ab5015601ec005858700b601dc17693890f0a1dec1d683a9018e0052067c63510562d12063c30306e6436458340ab815602a403b8294815703fc59f80a916722d1c2278b1502ca002c51988df090644641b98fca80f7013c4f180ff167e2c5400580a900f628cc78382ed033642a203dc07700b72d1407f8b1501522ce45198f07021e03b2005c04f01fe2cfc4f1816308d62d1c366844d01522ce4519810f00162c5414a88df0e5e120c03c911902e642a429e84d3078e3e443d5837c801702a459c8a33021e03fc59f89e302c611ac5a386cd089a253c4a9800313b6002c55a854105fa4e9449384230eb61c9439585610ab6107c3e690c326720dcc1ea85d5077e2b741a580cf018e101402d83dd16621f1437b84a508320364253835b168a180c0c585970c421cda005c0ff08d62d1c4f18a330006276c0548b39021e2cfc0b186cd089a07f403d8add00160c6404780ab21864ce406a8423047e1d6c87f84d30baa031c2028f910f420f7206aca3308d60bec5a340ab82c61f4c39682fb024d01ee89483bf21162c1c1b981d505d2044a005c46b168e278c5198003015601ec03c81fd01fe2cfc1e389db01522ce408781630f322b7418c800b0712107c06a871f0fa6430c99c837307aa0d8c80486b90561035607f8b3f146611ac5a389e302c6000c1e381fd00f201ec0558add00160e241b180ff167e28cc2358b4713c6058c00183c703fa01e403d80ab15ba002c1c4841f019e276c3cc83eb0b4a10641b386b90a85016e06a80d316623f3457c400b863202a459c8a33021e03fc59f846b168e1b34226894f12a61f6c3ee8fe10f9a1c2c3f790c32672031c1ea800b01aa034c5988af90b4a10ac80493c71f7d002e02d800b27be1eb4409837d0b2a08b207fc0ff19d62c54519815d168a02a459c845305ea17e40b940ffa1962d1a054c37b01fe02a400140ff809e278a054c0a908be0cda070ce171c32197470940c19daa3b5c32e8ece80e3002403840018002181205cc06d017203042cf805d00224dda060c05d00060044867843f0546476205cc1fd017200447bb8009089502e600484028163068c0a1408b8682022a057c4e9050d025e00485c880eb01d409a807308fe013c04b40a1a392096204bc19304b101d656882a115bd01ce01882ca80db00242e3404d85be14ca018c0090439008602783da8013013401093d907320e54036800900060084026859f1f2e4f642c085cb0dba0dcc88d80110aaa0e0423781ef012e3642010c06d0c8e01b401a80090006160400880010ade1f0c8ec8579003e0b340398031050e221403a81a70022000c2c0806d001200d48ec82cd0be61f0c00f80730aee190c364804d0b5e155405e829b064e1dfc3f786650cd618d431b844d1882194434a83910732008203ac0030af200442c0806d001200d48ec82cd0f86007c0398031050e15bc000805f087e2214234888b206101b62c0806d074204dc008857d009a01b41cc93d900ea03fc20f80a110aa03ec01a8174814301b400880a10202022a03ad1010022000c026806d07324f6401a833b01fe03ec090406d81fe0fdc20f806d01f601d401e804d0afa4e0409b80af075e0c4409c40af8006004401a82050aba190c21f857719e21e143f1838913c201f40c44075809a0e549ec803507ee01b407d81d101fe15e400880010ec201d405786e3039e117470a86a318be12141258288815f000c0088035024101d607f8003009a0e549ec806d01f6004401a8491024100866c18e71004201d2036c0ff0af2004400080af0dc602c4890813b00da3f1c351406d815e02c41fb83a506e601349d9857d006a0cec9c0801117c607bc03680e0816315f40018035015e0cec9c080110aaa113422e80b9012e02c205cc9ad13aa279c45289de81630cec9c083111b0902be07f8003009a15f420f80110aaa02bc226839527b208142ae864305fa44042bb86ef113e40dc3c2877f164a278438d8759012201f405882d9042502be88083f700060e940d380ff0afa)) (q (ReplayFast.packedGroup 6 0x56007800902d9003e867800f01f2005400181cf00b607dc018803d00f600742fc8e82803b003c0188003002a00f403d80cf0332073c0ee88af0be6059c35b8f3f017e02f200ac00f0062004602a802f0229003e043803100da00740088f5f083e000c289829100b600f4081837b019e01dc1888369001e06640fb81cf0bf218b2007c015026e003c21381ea80ef00c4190801c802304342d08097021a021c0408011275e198c8454011821a054c043806d0102000c16f806d003a066402d80110a0a01dc20b82030bd6048423b830b0ef20522086c647007a021c040803100da433400e815d042a3da413d800f0006016c03b81f70332080c2f585670241025e371809681c3373c6de865f1ba1021e03680070039020601e8647000601b402d807700620024008808102be29bc203847d140217ac53c408180b60044043801d00da0184004813101020e7411580e10cba0552040c01d00da0184098805b001216bc044874b06720d5c3ca878f0e12201418881fd042a020432e926f0aca08ac1cb8e3a80232c645a186db0021021e02d82ef1a8e002424b8dbd1d26382426b868e80f7073c0c7815e803b06a40e08087035207040048e811a8a016c2d7810d219e0074738839d072648ec73e813b00f61ee200ec1fd09aa007493783570bda39d43c78e33072e201410a8e7d0cce39ba0e0c03d00b614c20d4c03d00e5063e152819882db470c42f413d810e1ad2010ce711a8a063c07d800303d2008409e803f10f201c2010c021073a07049da839300aa1c740b64021838200841a18903027a00fc0b6813723da0f049b0838f06b20e040e281ef0352436c23740219206008401f85d0804339ec09e82190636219c01082630762083c66281e283d335140c781e903f3069c09e84a083d307a453f85b300e107a609e8e7e83c714f409e8f0b0b66083c390820d034e240c77a41c1827a01b20c7c03f1d0102066ab8dcf031e385a02cc029009714fc02c80190096049438087050ea21ccc040824903c5030e61992a30d3e030a0d8c0351dc904fe09f81b080a7014c23a41b78c42122a0cec09310e1064e00486fa8323002424d417d80121fca0b3c0090dcd054e00483e482a3069c0a9414d832607e20a3c619032100ee0ca803a827305b42128469024f07340e2411592063f5a088c1cf0bf207da067c1390d82033c0e040bb806a374a056c4e5050d02ae1e687d70d11024e675801e807f0dec00f40218f92218c41a401f807e002401093790ac6024c05d803f001200849bc92fb014a007c01a87fb0159007e05d803f001200849bc809325f6029405683b9006a007c374814709ca02aa05dc093007e008401a811103964ebc093811509ca02ea093c093006a04440e593af007e008408a80fb0839045600485892596224a088c03f004200244139379006a02b43b380bb01f605d408b40bb801200d405540ad8012024c8d38126812700fc0108009006a036c0018111017601942c484e501260e640564093806a00fc010800901b602ec2c484e50156000c07d8092815b080447f840b0c4607ca010c0ad007e002401a80210df645ac2b181b70a5a4c1c0ff850501b60f040a6828d1175008601a80ad0396008400480ab01f600d40e980ac8043160c01f8009006a19fc0a882e70bca036c2d5802106e21ed2056c0090a6602b401a800b000607cc28e82a31cfd02b60048116808302b4134403f800600242c28035008231ac01f81fd003603ec1f986b1022a09a2020c03f00821614004803501f612220a3c035039608cc9264041801214cc01a8003038a052c00587eb03e500fe0a38009007e14cc0048041024f11a408bc1c5000501060048f4d01b647b4020403f8b0a00d401f81cb0a5a00248b581ef01b500fe0a38009006a161c00f86e9007e08748f681270d664b0c08b41278012161c00f86e9028e05e401fc575275e460401f850f02ce05f421c812682fb16ac97b4165801a05f20a3c009006a08b42ba85850b0e051c0b282b903d2092c16681f3033905962c280350aea05940a38587045a08d45bd82cd02ea29fa11ac03306a220e2119c03503960b8c8c0422d8012158c11a8532843b002406d4217a5da20e2109c86f10f908460328002840f0c64047871e80af015c02ec3f71099015e02e8f5f08da00f402d808701f60fdc07e81d107f20fa41f98017074600fc02b920b11622392102c2a30a3a183c34f847a819f0584067404f90163a82008c04f0021000602780008407013c10241f7809e190a050c04f0141024e027809283e7013c13a4115809e045205dc3ab017500e60278038817b013c05e41f1875619b20f7c3ab040507a61d582f883bf013c22041dd809e11820ebc3ab090d06461d58190839f013c8ec40cb8756032a0e0c04f0a6d065e02781968117013c045411b809e046a05bc04f016d066e1d584b08333013c2bb41938756177a0c5c3ab040d062602782dc82f30eac2f04173809e22d20b3c3ab11cd05961d587b682bf013c21f415d809e4a020adc3ab06f1051e1d588848287013c94a4139809e1bba09bc3ab0981049e1d588fa8243013c6204119809e2d3a089c3ab113104361d58842802f0eac00b41018756131a07fc04f13a903b602789e681b3013c4e640d5809e273a067c04f1361031e02789d8815b07045458409150d) (ReplayFast.packedGroup 6 0x1cc1ff8ded002a013c19c83570f161bb402e80691b823aac0dc8d4a80e70ff41ff8035075901b601a8ded08d244440e3406990b6370202ec0fd07fe063403080351bda0fc4036805d0b6e3b0c0348dcc80db03f41ff818d07e201846918d4f103a01a637c8469193612fa02ec7530f8e371a027ce9f1b7e35243a98e96800b35540268d931dae006c01a800904323734786804f1d92099c12f83ef1d2239a476183fb0baa3b3c0028b91034e11a48b0827b057e04fc19e400598b600d400487410e7e1cf438887ed100a1c1c60b8569093e187c30e8e430a7614e48b487e908d20012027cdcd009a006c01a800c809b001c00d804d00060e4c082837b0271013600d8035073a000c026805d000e036c865804e809b001c004804d018101761f7801b07260e7402e8003049e001c07c87ff02a2049a02ec4951122124a027c00702e5006e003801b009e0b340fc8a7f00a2072c02d83930006046404d83bf034a01740548341028d01760038003049e046202dc04f059a006c01f81f914fe014407380f300b613d47728221156d016e41c80b4809f03ec00dc04f003639fc1328ed68037001c0ba81d314fa000c00d80558b660022027c0070006373400d804d00110076408822505d6282c17d805500b6013c00e405b94160bec8958ab880af432c003805706b2013c1fb805b098a008c05a8137060e0afc1ef848900bd016e003846b003e11dc02d88590dc21a14320809d0362084202dc04f08ee015c1fb83ef08d6007c81d830701ea008c0749009026e055c15f82c311fa3b940a04057803e015c3308069046d015e00f88a2809f013c85c40559b2e36141338d68809f007c05d86df08ce02aa026c5b30015011600380e4807b001c299402f800e432c00f846b0d1600bc48181df01c900c60038116805f432c00f846b22961a2c85c92ed07fe0fc41fc815b0053001c0fe85330d0e036c53b8469026e06ac1e04023800e036a007c3f7007e008c1f9800f0745008e01f805c803b031c555807d1451003e07e8069001e001c21783f901b622e423e81370be21c0a007c0fd07f202d2006c3f7003a003c006826501fa053a00ec007001e003413280fd003a0fdc454400f801a0fe41fb826f000e003c00ec1a70a65003e1fb869c801b0024107800d1dbe03f40148d8304ae3602006c009041e03f41328d82801300246ab80fb1b9e00246ab800f001a3b62007cecb001e0ffc750400f803a3a040078ed9004613846e782571cd609841438e9280470074740800f1db2373c01180091aae3b5448681831c2e44441308257006607f47498e6b07da20e4014806325260f7a00ec00901f2355a007cdcf0012355c006c0f904ca3a02004c00d00123a0400e800f0086388c16b83ff1b9e013c014852a801b010c007800903a6388c53f4009803a36540078dcf02b2010c7118ed5001231fc3a08711000a000a004c0fd1d96002476c801d10223b940078ed51b2a1c8c0d98e1722d214a2004c3ff003a003c0218e231d42013c0fe88111dca003476c80091c2e00bc1618031008a00f41fe8ed0808b0b0c062403d805239ac6e7882f07e23acc08f8ec48063152c19e402f801e010c711801d009e003476c8ee503fa40643b74009801e010c71180091da900a64369282801b373c7508c8b0f1a1fe400e800f0086388c0278ee5102203f47658ed50a5206dc006401d803a03f400780431c46007401483931d66000c6e78ed503a600bc0fe8c7f05ca1ce470b86ed0cb21bc49d78eac805f11b400e402983da013a00ec00f0086388c00e804f03fa00542b6401d9d96003c0218e23003a074c1ff8436803b003c001839d1da212046e78ed5002a31fc3a087cb07fe3b643108428801f001c0078e810086373c13285a91db1003e0308ed9001e14a40038015102207f44368307049a094c1538044801f001c0078ea11b9e322c3ca874300c2022476c8471030a069c29485ad1c2d00560fe84768023123c722400f800e0fdc765800f1b2a00641f78ec50a6606d409781a71c2e09ac756400f87fe3b641f78ec507f63b441fb8ecb0726373c759800308661204293821306f62cda006d1691c2d002601482b306923a82003c015002201b4030803d00620c8414180070012168400e83d7012a0c1a004c015002201b40da84c90062003c00491a7219a0134006803707a60cf200ac0150012015c036401d801e00240d64015807a004400390cf0062005402f875501720c4418380ef0dba19141eb8e7b06be18642f340158022003c0188009003a00cc0588015034205c425a884a803b00bc0ba801c805f004400780310012132428281b5034606848d3800d009a16e200ec011003a01cc73d401d8062433c53b80e3034601b2008c06d003a004401881d1005e142c2ce84e302fa153409a402f83a2142c280812f219e00c4139802f07ee39ea017c41f05b5004686780310022077400140118062010c00e802f00420d3c23480110012003c01884c906a216e2017c03d0295007600e806d000e0234168401d807a01b401884c9001e0024046801d239200bc1d3838502ce10d43ae402f80620c8400380dd00da003c004850b00ce481200ec0030062001c867806d019e144c14882d5001e00240cc81cf02221b541948781105218a430180670eb9001e03680311ebe023483580071171))) (q (q (ReplayFast.packedGroup 6 0x82025c04507e20ff4941920b001e00fc00a80330096022c1a080f3043e4d9c0b7404b808a0ffc01f80150066001c014885104c22192022c03301f222e2021c7a51dad00ce01983ff00d203e400d403381f200cc0038029222223e44544033807e001c01480e700660d441a0885104ca011434e403381e6003c00b816f00660162010c0430042098412b8ee0808b00fc06585d08053069c25081a7007900661bd8018804b32d4167813b02250066012801915a10096022801900522b4a00cc37b15be2b6c150802501b20f143c287e3048e0f2c419844d00321b6402e8a15261e48bc0258ad880bb009406c83cb106611341e28323019e1b647fe8ad4804b00940388a60805300a400c802514c243c456d404fa196007c1ff81be80970e04863401980320002022c019000200a6370802521c6298200cc0d9142a009453080710032440c568401980164e347e4802514c22b2400c8a94804b069c0124027801e082a012ca61004a009c01e8508804f01cc0138a610552012c01481690126228411080e909e900a6530802700e64db4154807502d20094021804505fe0cc401e8469009a469c037909106da067c8cb80fd06de00a2022ca61004e4db4154807501263fec10f905b0d5601147af8f6904a20974098404588d2469c0bd8044809712cc3dd8344804b01cc013807905fe0c1402e8a61009e01dc1518d450552009428e804a80ef01dc06a8a19159e4e34576404f804e0bfc1828a6101f2062c073804f08d211cc05a4079804e2984908912b055201d407c8d471ab2099c691407580c2222c1a2405d80ea009c18282ff00ba33ac013405d804e298402e8ae509ee147415182a9007a39fa03ac0271ff601745308ae50a3a3fec908912b142e2b9c17d85f91d22018474a4073800e2a52013c0d9002201cc56d90cb15c2298450a8cf10f0e058403a86d9062600f456f84690a3a0a948d38e7f004e00d456b80090c0e000c084807e80eb01cc1bd805c80e7002c50a801114c20a7c00880d907960ecc23f8023048e20cc226845115c22b641c08adf218e4c3a020c007008101a6271812f00f601a41fb83fb276901a60bc802280b30afc0274051a41620b492d8144809f09c4126401186f62c4c07f8011079602e2008cb1701fe058c53782a3013a463c01e801100162c3c0618f01083e0abc8c18b1108a2288a008c16314de0a8c1bd83c9000e12343ef87e110521fc4008800b125a24c493b82050d3e16342c785f5019900461bd8010809700f46aa402788ca33ea012c077004a01a462b804e80330bfc88b4011803e0022006c3f5085e0062003c007007e07f40088810800f07f400684770cc611b40a1866100c60f7c2b681930896046c0048007050a189401384c5219602f2006c03f009603dc07581fd1dca003401e84c900a221da006c04b01f600346b4800903fa3c3440180b080a321fc0288702809700fc0048027009607f402b404b83fa012c40881d9003e13942eb8190809701cc025405184620952025c3ff03fa00fc0258def0621012e77281fd098a05a419d8fd1061e0ff435382c307e20f3c223846e804f00042af800a80330e4c02680b700450006000837b168500065a4800100ea107c22c8f8307c22cf40138a3680032d2457e829715fa2d24076800b0796058c00081a70a3a38840618ae1083e116406f80ed001628dc0138b3d239e088c35c835b1e9a46ac4188b2a80032d2423f8a8100a22b8400c8b1900460284845819502d20ab4000804b1cf6035c2158b348003107c22c80011fb100660288ae116921824076816308fe02343c0877d0eda0064099809104f21d3c595401981da002c1e58833062e1b5c0b1896312be09dc3b48019146e01e408e80d10e16034c092405195022d2400586d701da0f2c0b1847f12c6257c2c9808f00a22c640468277097a1da440b91910efa145428c82091fc21dc402c822e80a303b40478b4908fe002c04f841f08b2037c0b482ad020e010c028881f089a075c237409f8016164c30483170dae03b41e5816312c6257c90e80c3085a23043ef87db0a2a146441486710c5614ec2e98f9480eb03b400583cb169248743f387870fb63f840b180751f82030c58c85130a3a2a0415387d915c2023c060822e80eb2d24151829101da002c1e58b49243a1f843f887db1fc22a0403a808f045e031c04f407595c21f6403a404b8c1203b400583cb243a1f7c3b6847f04f2061c0504027801603b4228802705ee42ba013c0ed00160f2c36b922f0fb61dc423f896312be2ae40138ae1004616ac052908b21d6075458588e121bd009e1e586d7245e1f843f887190fb61dc47f087e7021e11440b18593011e081c1178ff90166042c893922724ee009c27984cb0095031e28980c1830e072a002c0c1000903162c880f0800f001c2d4400b800e002a050c007014102fe00381f2817b001c06440bb800e29f205cc007162902de003838280cb001c03240b1800e02da055c00708c502a6003916a813b001c0fa409b800e21d204bc0070d6102360038376810f001c3264083800e1b0a040c00725b901f6003931880f7001c9614077800e2ba2034c007159901760038ae2809f001c5634025800e2baa00ac061006a01cc1ff8ded002a03a407a80f90876005c012804f010611a440e8617069236fa027c061006a) (ReplayFast.packedGroup 5 0x1a400a8017800a010a008c021000e069c0028011002a05fc00a8007000a31fc3a0879319761afa008c513002a0134008401391d63aba008c015006a0044002802100250046002800903b608a40014005805200440348005242202bc00d4005802201a400283ff0099001600883ff006a005c003801100d2008400e83fb004e026c002402980220ffc008802f002e004401483ff003b00fc003801100d20084112801d0e8e0fec1e8402980520fb4056806680530044034805b006a0124013c03500420884149884b049a12ec13e80f5006615aa00bc017002201a401081d3039a00a4013402f80d20132014c03508ee087c10b80f50075009e00883ff000e0044034802103a600d400b8225009e0fec11d4017802201a401081d3039a09ec97e804b006d00460138015004e005c008802900a1004600b802100221d1c13384c2802300bc0038a53002e009c01a8089000e004410f81e522c200e2017c027006a001c00880170042069c0e68195042e11dc00e8864804f004400b8021004e00fc022805f043e079494188b8802300bc0088017008201844828051800e008402882671d4604c48884051800e00840954041805e004401a800909ae001c00b8015013200e601c8267004223648888040807300846a38d27222200e2020cd650d1e38b2017c011002a001c0d3801710322192008c019002e008402288b9242200440078deb00be00fc0b5821f07fa00bc1f881d500a204a4020819701560a7c8c84045802e00840e981c90a0a01142f284e104a2040413f8c07029a4a0a022c0171171009e20f83f9004d00e63478e24802f011401c801725fa012e192833c808b005c12682bd007209442568deb001e00840228239208a025c22240458072005c12682bd000e003c01f8021034e01144348f6f0d56438c8e9876a808b00e401081c9032a005c126803f05fe0c0c09e88388073005c025825125fa37ac01c833d08ee00fc02b813700ce02041988052806f094425a92fd034a00dc19e40398096005c97e8fb51bd6003c01f81e7067a04dc200806300721194022404b802e09446f5800f009612d40cf8f5f08ad012e00b8251095a12ec7da824d1bd6003c01f8021039249340b281f10336100402281e70093015c0334045872e093c011403384f609f40248015001e00fc3fa8239064a03d47df86ab1216162c0e140178066005c13d803d000e00840364033802e003c01080071f7e00440518e71222200f40ba40178556008413f8c0703a6003c7df80170622021c02b4017802e00840e4808503a600fc1ba8095027900a63bc93a6804300cc02280150096001c01483ff2222)) (q (ReplayFast.packedGroup 4 0x2d02006c00d001e00540bb81cb07e20c240178030808317e42fb895b0e69003601f8009001a0014000400d8036119400680028077002c02a8002807300a4010830d002d00de0168027005217fc0094005800a4192019c00501c1006605080188063029c00c402f835e0062016c0051b9900a60028dbe804f00146e44021800a348a00ec0051b75006e0028dd0802f00146d34013800a3702008c22703f5003600085f9017d001601f800d00220014010801302ea09cc65680b48027001c009800d2222009a009c00d00d20ffc00d400d801a00240038013002e01a400a80050d7e11dc0ed8021005a0d543ca80470005005e00a8005004212fc12f84c28027005400980690039004e0068477002a004453f80070bc6003c0028021005a23f433a8712801b004400a800d000a008401681b9007a005a006c00d002a0072006c011002600341ce93b50061004e11080110176001400a800f07de29fc00981e50052067409681e10a9e0c740c440298442004400a800f07de004c0f280f501d213d442f82af005212dc3fa4029a19600448e4815f0005004e0088a7f00d206ec00380050042005c01688fd0d1e1e2433a80131c310046010801103a6001c0d3911100d2009e0028e5f04ae39c2008c011002a069c00ec007000a444435f40118022) (q (ReplayFast.packedGroup 3 0xf40044001801e0004865801f00121324002801500fa0dd40bb838b0a02141410f8023003201ac0de80111bd619140124005801201a400090cb003e069c04a800501f2022401c40058002432c00f90b90002002405483030435000600280090002002c0c08032801700d4049856309be007409a850501050026016803f00750016006800f034e00141ff801502ee00dc00e4005801a004c0078027000a069c00d803f0012002c03488bd005200ac010400b807e00242698013005a13c4310800b0002255c2ab8040800b048c0bb800d0026069c0918017001603140008513003617e401f80091196001432e927708ca) (ReplayFast.packedGroup 0 0x6f6001c00180650002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28509 : (runProg 6 (evenMask 217) (s28509,get4 s28509 0) p28509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h74 h76 h82 h88 h90 h100 h102 h104 h106 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28509 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1082,(R (R (R Z5063 u36 36) u78 78) u100 100),Z1082,Z1082⟩,⟨(R u106 Z2183 106),Z6288,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R Z7293 u24 24) u88 88),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4144 u78 78),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1375,(R (R Z5276 u36 36) u100 100),Z1375,Z1375⟩,⟨Z2465,Z6438,Z2465,Z2465⟩,⟨Z3222,(R (R Z7510 u24 24) u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u76 Z609 76),Z4452,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1530,Z5662,Z1530,Z1530⟩,⟨(R u113 Z2622 113),Z6656,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3351,(R Z7670 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4694,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1899 102),Z5978,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2795 102),(R (R Z6946 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3848,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5137 u78 78),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2248,Z6348,Z2248,Z2248⟩,⟨Z3085,Z7339,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z343 79),(R Z4188 u78 78),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1407 26),(R (R Z5353 u36 36) u100 100),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2514 49),Z6492,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3242 63),(R (R Z7529 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z692 u10 10),Z4500,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5762 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2671 u36 36),(R Z6749 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3408,Z7727,Z3408,Z3408⟩⟩,⟨⟨Z966,(R Z4732 u124 124),Z966,Z966⟩,⟨(R u102 Z1970 102),Z6016,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2841 127),Z7028,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3651⟩⟩,⟨⟨⟨Z139,Z3880,Z139,Z139⟩,⟨Z1181,(R Z5184 u78 78),Z1181,Z1181⟩,⟨Z2341,(R (R Z6372 u24 24) u88 88),Z2341,Z2341⟩,⟨(R u127 Z3152 127),(R (R Z7407 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4248 u124 124),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1480,Z5411,Z1480,Z1480⟩,⟨(R u113 Z2537 113),Z6552,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3261 127),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4558 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5784 u36 36) u100 100) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2719 49),Z6781,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3495⟩,⟨⟨Z1004,(R (R Z4774 u36 36) u100 100),Z1004,Z1004⟩,⟨(R Z2028 u104 104),(R Z6172 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2896,(R (R (R Z7206 u24 24) u82 82) u88 88),Z2896,Z2896⟩,Z3703⟩⟩,⟨⟨⟨Z218,(R (R Z4010 u36 36) u100 100),Z218,Z218⟩,⟨(R u26 Z1299 26),(R (R Z5212 u36 36) u100 100),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u106 Z2380 106),(R (R Z6392 u24 24) u88 88),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3196,(R (R Z7493 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z555 79),Z4302,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1506 26),(R (R Z5472 u36 36) u100 100),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2569 113),Z6600,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3294 127),Z7578,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4586 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1788 u36 36),Z5870,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2771,Z6835,Z2771,Z2771⟩,Z3540⟩,⟨⟨Z1046,(R (R Z4864 u36 36) u100 100),Z1046,Z1046⟩,⟨(R u106 Z2110 106),(R Z6223 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2940 113),(R Z7237 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3817,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1086,(R Z5072 u78 78),Z1086,Z1086⟩,⟨Z2198,Z6298,Z2198,Z2198⟩,⟨(R u63 Z3025 63),(R (R Z7309 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4158 u78 78),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1389,(R Z5305 u124 124),Z1389,Z1389⟩,⟨Z2475,Z6450,Z2475,Z2475⟩,⟨Z3226,(R (R Z7514 u24 24) u88 88),Z3226,Z3226⟩⟩,⟨⟨Z618,(R Z4462 u124 124),Z618,Z618⟩,⟨(R Z1548 u90 90),(R (R (R Z5670 u36 36) u100 100) u124 124),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2633 113),Z6675,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3359,Z7685,Z3359,Z3359⟩⟩,⟨⟨Z922,Z4706,Z922,Z922⟩,⟨(R u102 Z1906 102),Z5986,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2801,(R (R Z6950 u24 24) u88 88),Z2801,Z2801⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1141,(R Z5147 u78 78),Z1141,Z1141⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R Z6356 u24 24) u88 88),(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨Z3093,Z7350,Z3093,Z3093⟩⟩,⟨⟨Z353,Z4204,Z353,Z353⟩,⟨(R u76 Z1426 76),(R Z5371 u124 124),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2525 113),Z6500,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3249 127),(R (R Z7535 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4510,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1629,(R (R (R Z5766 u36 36) u100 100) u124 124),Z1629,Z1629⟩,⟨Z2686,(R Z6754 u82 82),Z2686,Z2686⟩,⟨Z3455,Z7766,Z3455,Z3455⟩⟩,⟨⟨Z972,(R Z4756 u78 78),Z972,Z972⟩,⟨(R (R u102 Z1974 102) u104 104),Z6026,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2850 127),(R Z7176 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3666⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3907,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1254,(R Z5191 u78 78),Z1254,Z1254⟩,⟨Z2345,(R (R (R Z6376 u24 24) u88 88) u104 104),Z2345,Z2345⟩,⟨(R u127 Z3163 127),Z7412,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4266,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1490,(R (R Z5444 u36 36) u100 100),Z1490,Z1490⟩,⟨Z2541,Z6570,Z2541,Z2541⟩,⟨(R u63 Z3265 63),(R (R Z7558 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4572 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5788 u36 36) u100 100) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2733 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3506⟩,⟨⟨(R (R Z1017 u82 82) u88 88),Z4783,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2040,(R Z6186 u82 82),Z2040,Z2040⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R (R Z7210 u24 24) u82 82) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4030,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 (R Z1311 u10 10) 26),(R Z5245 u124 124),(R u26 (R Z1311 u10 10) 26),(R u26 (R Z1311 u10 10) 26)⟩,⟨(R u102 Z2388 102),(R (R Z6398 u24 24) u88 88),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3201,(R (R Z7498 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z4310,(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1510,(R Z5506 u124 124),Z1510,Z1510⟩,⟨(R u113 Z2575 113),Z6612,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R Z3316 u124 124),Z7633,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4630,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1812 u100 100),Z5910,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2778 u38 38),(R (R (R Z6903 u24 24) u82 82) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3564⟩,⟨⟨Z1057,(R Z4881 u124 124),Z1057,Z1057⟩,⟨(R u106 (R u74 Z2166 74) 106),(R (R Z6238 u24 24) u88 88),(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u113 Z2953 113),(R Z7245 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1096,(R Z5084 u78 78),Z1096,Z1096⟩,⟨Z2229,Z6316,Z2229,Z2229⟩,⟨(R u127 Z3056 127),(R (R Z7315 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4172 u78 78),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1394,(R Z5310 u124 124),Z1394,Z1394⟩,⟨Z2493,Z6464,Z2493,Z2493⟩,⟨(R u63 Z3232 63),(R (R Z7519 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4470,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1552 u78 78) u90 90),(R (R Z5712 u36 36) u100 100),(R (R Z1552 u78 78) u90 90),(R (R Z1552 u78 78) u90 90)⟩,⟨Z2645,Z6706,Z2645,Z2645⟩,⟨Z3378,Z7692,Z3378,Z3378⟩⟩,⟨⟨Z941,(R Z4714 u124 124),Z941,Z941⟩,⟨(R u102 Z1956 102),Z5994,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2814 63),(R (R Z6955 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,(R (R (R Z5153 u36 36) u78 78) u100 100),Z1167,Z1167⟩,⟨Z2295,(R (R Z6362 u24 24) u88 88),Z2295,Z2295⟩,⟨Z3097,Z7396,Z3097,Z3097⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4216 u36 36) u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1447,(R (R Z5377 u36 36) u100 100),Z1447,Z1447⟩,⟨(R u113 Z2529 113),Z6520,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3253 127),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4515 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1645,(R (R Z5776 u36 36) u100 100),Z1645,Z1645⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z6761 u82 82),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3462,(R Z7824 u104 104),Z3462,Z3462⟩⟩,⟨⟨Z979,(R Z4764 u78 78),Z979,Z979⟩,⟨Z1978,Z6042,Z1978,Z1978⟩,⟨Z2862,(R Z7187 u82 82),Z2862,Z2862⟩,Z3682⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3963,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R Z1285 u73 73) u90 90),Z5197,(R (R Z1285 u73 73) u90 90),(R (R Z1285 u73 73) u90 90)⟩,⟨Z2352,(R (R Z6383 u24 24) u88 88),Z2352,Z2352⟩,⟨Z3175,Z7442,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4276 u36 36) u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1497,(R (R Z5454 u36 36) u100 100),Z1497,Z1497⟩,⟨(R u49 Z2545 49),Z6580,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3269 63),(R (R Z7562 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4578 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5836,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2745 113),(R (R Z6801 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3517⟩,⟨⟨(R Z1021 u88 88),(R (R Z4828 u36 36) u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6196 u82 82),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2914 49),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4046,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1356,Z5262,Z1356,Z1356⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6408,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3210,(R (R Z7502 u24 24) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u76 Z601 76),Z4424,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1514,(R Z5606 u124 124),Z1514,Z1514⟩,⟨(R u49 Z2597 49),Z6628,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3320,Z7647,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z794 79),Z4640,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1817,(R Z5962 u82 82),Z1817,Z1817⟩,⟨Z2783,(R Z6907 u82 82),Z2783,Z2783⟩,Z3589⟩,⟨⟨Z1069,(R Z4899 u124 124),Z1069,Z1069⟩,⟨(R u106 (R u74 Z2172 74) 106),Z6252,(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨Z2961,(R Z7256 u82 82),Z2961,Z2961⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3842,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1112,(R (R Z5100 u78 78) u124 124),Z1112,Z1112⟩,⟨Z2238,Z6328,Z2238,Z2238⟩,⟨(R u127 Z3063 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4180 u78 78),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1399,(R (R Z5342 u36 36) u100 100),Z1399,Z1399⟩,⟨(R Z2504 u104 104),Z6476,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3237 63),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4492,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5716 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2658,Z6719,Z2658,Z2658⟩,⟨Z3395,Z7723,Z3395,Z3395⟩⟩,⟨⟨Z952,(R Z4722 u124 124),Z952,Z952⟩,⟨(R u102 Z1960 102),(R Z6004 u104 104),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2826 63),Z6972,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1176 u88 88),(R Z5178 u78 78),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2312,(R (R Z6367 u24 24) u88 88),Z2312,Z2312⟩,⟨(R u63 Z3136 63),(R (R Z7402 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z390,Z4240,Z390,Z390⟩,⟨Z1470,(R (R Z5381 u36 36) u100 100),Z1470,Z1470⟩,⟨(R u113 Z2533 113),Z6536,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3257 127),(R (R (R Z7547 u24 24) u88 88) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4538,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1656 u88 88),(R (R Z5780 u36 36) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2701 49),Z6768,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3488,Z7846,Z3488,Z3488⟩⟩,⟨⟨Z986,Z4768,Z986,Z986⟩,⟨Z2022,Z6068,Z2022,Z2022⟩,⟨(R Z2883 u24 24),(R (R (R Z7202 u24 24) u82 82) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3986,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1292 26),Z5204,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z6388 u24 24) u88 88),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3185,Z7482,Z3185,Z3185⟩⟩,⟨⟨(R Z536 u12 12),Z4294,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1502,(R (R Z5468 u36 36) u100 100),Z1502,Z1502⟩,⟨(R u49 Z2549 49),Z6594,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3273 63),(R (R Z7566 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z758,(R (R (R Z4582 u36 36) u100 100) u124 124),Z758,Z758⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5864 u124 124),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2757,(R (R Z6805 u24 24) u88 88),Z2757,Z2757⟩,Z3528⟩,⟨⟨Z1026,Z4858,Z1026,Z1026⟩,⟨Z2099,(R Z6211 u82 82),Z2099,Z2099⟩,⟨(R u49 Z2926 49),(R Z7227 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3756⟩⟩,⟨⟨⟨Z249,(R Z4128 u78 78),Z249,Z249⟩,⟨Z1366,(R (R Z5272 u36 36) u100 100),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6420,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3216,(R (R Z7506 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z4438,(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨(R u26 Z1518 26),(R (R Z5614 u36 36) u100 100),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2609 49),(R Z6638 u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3325,Z7664,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4680,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1892 u38 38),Z5970,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2791 102),Z6920,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3595⟩,⟨⟨Z1074,(R Z4903 u124 124),Z1074,Z1074⟩,⟨(R u106 (R u74 Z2178 74) 106),(R Z6268 u104 104),(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u26 Z2978 26),(R Z7287 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3811,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1083,(R Z5068 u78 78),Z1083,Z1083⟩,⟨Z2191,Z6292,Z2191,Z2191⟩,⟨Z3018,Z7296,Z3018,Z3018⟩⟩,⟨⟨Z276,(R Z4146 u78 78),Z276,Z276⟩,⟨Z1376,(R Z5290 u124 124),Z1376,Z1376⟩,⟨Z2466,Z6444,Z2466,Z2466⟩,⟨Z3223,(R (R Z7511 u24 24) u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u76 Z610 76),Z4454,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1535,(R (R Z5664 u36 36) u100 100),Z1535,Z1535⟩,⟨(R u113 Z2623 113),Z6660,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3352,(R Z7672 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u26 Z875 26),Z4696,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u102 Z1900 102),Z5980,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2796 102),(R (R Z6947 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3849,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1127 u82 82),(R (R (R Z5138 u36 36) u78 78) u100 100),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R (R Z2263 u36 36) u42 42),(R (R Z6350 u24 24) u88 88),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3086,Z7340,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z344 79),Z4190,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1409 26),Z5362,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2515 49),Z6494,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3244 63),(R (R Z7530 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z693 u10 10),Z4502,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1606,(R (R Z5763 u36 36) u100 100),Z1606,Z1606⟩,⟨(R Z2672 u36 36),(R (R (R Z6750 u24 24) u82 82) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3430,Z7729,Z3430,Z3430⟩⟩,⟨⟨Z967,(R Z4751 u78 78),Z967,Z967⟩,⟨(R (R u102 Z1971 102) u104 104),Z6022,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z2846 127),Z7030,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3661⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨Z1235,(R (R Z5185 u78 78) u124 124),Z1235,Z1235⟩,⟨Z2342,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2342,Z2342⟩,⟨(R u127 Z3153 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4250,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1481,Z5414,Z1481,Z1481⟩,⟨(R u113 Z2538 113),Z6556,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3262 127),(R (R Z7554 u24 24) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4560 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5785 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2727 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3496⟩,⟨⟨Z1005,Z4778,Z1005,Z1005⟩,⟨Z2029,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2029,Z2029⟩,⟨(R Z2906 u104 104),(R (R (R Z7207 u24 24) u82 82) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4012 u36 36) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1301 26),Z5236,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u102 Z2382 102),(R (R Z6394 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3197,(R (R (R Z7494 u24 24) u88 88) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z556 79),Z4304,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1507 26),Z5503,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2570 113),(R Z6602 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3298 127),Z7584,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4587 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1789 u36 36),(R Z5871 u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2774 u38 38),Z6836,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3542⟩,⟨⟨Z1048,(R (R Z4865 u36 36) u100 100),Z1048,Z1048⟩,⟨(R u106 Z2112 106),(R Z6227 u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2943 113),(R (R Z7241 u82 82) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1093,(R (R (R Z5078 u36 36) u78 78) u100 100),Z1093,Z1093⟩,⟨Z2217,Z6300,Z2217,Z2217⟩,⟨(R u63 Z3030 63),(R (R Z7310 u24 24) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z294 u66 66) u78 78),(R Z4160 u78 78),(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨Z1390,Z5306,Z1390,Z1390⟩,⟨Z2477,Z6454,Z2477,Z2477⟩,⟨Z3227,(R (R (R Z7515 u24 24) u88 88) u104 104),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z619 15),(R Z4464 u124 124),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1549 u78 78) u90 90),(R (R Z5671 u36 36) u100 100),(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u113 Z2634 113),Z6676,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3365,Z7686,Z3365,Z3365⟩⟩,⟨⟨Z935,Z4708,Z935,Z935⟩,⟨Z1913,Z5988,Z1913,Z1913⟩,⟨Z2806,(R (R Z6951 u24 24) u88 88),Z2806,Z2806⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1142,(R (R (R Z5149 u36 36) u78 78) u100 100),Z1142,Z1142⟩,⟨(R u106 (R u76 Z2272 76) 106),(R (R Z6358 u24 24) u88 88),(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨Z3094,Z7352,Z3094,Z3094⟩⟩,⟨⟨Z357,Z4206,Z357,Z357⟩,⟨(R u76 Z1428 76),Z5372,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2526 113),Z6504,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3250 127),(R (R Z7536 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4512,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1630 u24 24),(R (R Z5767 u36 36) u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z6755 u82 82),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3456,Z7768,Z3456,Z3456⟩⟩,⟨⟨Z973,(R Z4757 u78 78),Z973,Z973⟩,⟨(R u102 Z1975 102),Z6028,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2852 127),(R Z7177 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3668⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3910,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1274,(R (R Z5192 u78 78) u124 124),Z1274,Z1274⟩,⟨Z2347,(R (R Z6379 u24 24) u88 88),Z2347,Z2347⟩,⟨(R u127 Z3164 127),Z7423,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4268,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1494,Z5450,Z1494,Z1494⟩,⟨(R u49 Z2542 49),Z6572,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3266 63),(R (R Z7559 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4574 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5824,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),(R (R Z6797 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3508⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R (R Z4789 u36 36) u100 100),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2050,(R Z6188 u82 82),Z2050,Z2050⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R (R Z7211 u24 24) u82 82) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4034,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1341,(R (R Z5248 u36 36) u100 100),Z1341,Z1341⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R Z6399 u24 24) u88 88),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3202,(R (R Z7499 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u76 (R u74 Z595 74) 76),Z4312,(R u76 (R u74 Z595 74) 76),(R u76 (R u74 Z595 74) 76)⟩,⟨(R u26 Z1511 26),Z5507,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2594,Z6616,Z2594,Z2594⟩,⟨Z3317,Z7638,Z3317,Z3317⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4634,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1813 u100 100),Z5943,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2779 u38 38),(R Z6904 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3572⟩,⟨⟨Z1058,Z4894,Z1058,Z1058⟩,⟨(R u106 (R u74 Z2169 74) 106),(R (R Z6240 u24 24) u88 88),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u113 Z2955 113),(R Z7247 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1100 u24 24),(R Z5087 u78 78),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2230,Z6319,Z2230,Z2230⟩,⟨(R u127 Z3057 127),(R (R Z7316 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4174 u78 78),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1395 26),(R Z5312 u124 124),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2501 u104 104),(R Z6468 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3233 63),(R (R Z7520 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4474 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5713 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2647,Z6712,Z2647,Z2647⟩,⟨Z3380,Z7693,Z3380,Z3380⟩⟩,⟨⟨Z948,(R Z4716 u124 124),Z948,Z948⟩,⟨(R u102 Z1957 102),Z5996,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2815 63),(R (R Z6956 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1168,(R (R (R Z5154 u36 36) u78 78) u100 100),Z1168,Z1168⟩,⟨Z2300,(R (R Z6363 u24 24) u88 88),Z2300,Z2300⟩,⟨Z3124,(R (R Z7399 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R Z377 u24 24),Z4234,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1452,(R (R Z5378 u36 36) u100 100),Z1452,Z1452⟩,⟨(R u113 Z2530 113),Z6522,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3254 127),(R (R Z7544 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4516 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1653 u88 88),(R (R (R Z5777 u36 36) u100 100) u124 124),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z6763 u82 82),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3464,(R Z7826 u104 104),Z3464,Z3464⟩⟩,⟨⟨Z980,(R Z4765 u78 78),Z980,Z980⟩,⟨Z2001,(R (R Z6046 u24 24) u88 88),Z2001,Z2001⟩,⟨Z2871,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2871,Z2871⟩,Z3684⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z3978 u78 78),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R (R Z1286 u73 73) u90 90),(R (R Z5198 u36 36) u100 100),(R (R Z1286 u73 73) u90 90),(R (R Z1286 u73 73) u90 90)⟩,⟨Z2358,(R (R Z6384 u24 24) u88 88),Z2358,Z2358⟩,⟨Z3177,Z7443,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z529 15),Z4282,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1499,Z5460,Z1499,Z1499⟩,⟨(R u49 Z2546 49),Z6584,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3270 63),(R (R Z7563 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4579 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5853,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2750,(R (R Z6802 u24 24) u88 88),Z2750,Z2750⟩,Z3521⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R (R Z4839 u36 36) u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6200 u82 82),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u49 Z2917 49),(R Z7215 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4122 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1357,(R Z5266 u124 124),Z1357,Z1357⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6410,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3212,(R (R Z7503 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4426,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨Z1515,(R (R Z5609 u36 36) u100 100),Z1515,Z1515⟩,⟨(R u49 Z2598 49),(R Z6630 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3321,Z7657,Z3321,Z3321⟩⟩,⟨⟨Z811,(R Z4644 u124 124),Z811,Z811⟩,⟨Z1871,(R Z5963 u82 82),Z1871,Z1871⟩,⟨(R u102 Z2787 102),(R (R Z6910 u82 82) u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3591⟩,⟨⟨Z1070,Z4900,Z1070,Z1070⟩,⟨(R u106 (R u74 Z2175 74) 106),Z6256,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨Z2965,(R (R Z7274 u82 82) u104 104),Z2965,Z2965⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3843,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1122,(R (R (R Z5117 u36 36) u78 78) u100 100),Z1122,Z1122⟩,⟨Z2240,Z6332,Z2240,Z2240⟩,⟨(R Z3068 u124 124),Z7321,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4182 u78 78) u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1401,Z5348,Z1401,Z1401⟩,⟨(R Z2505 u104 104),Z6480,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3238 63),(R (R Z7526 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z669 u73 73) u78 78),Z4494,(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5747,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2660,Z6721,Z2660,Z2660⟩,⟨Z3397,Z7724,Z3397,Z3397⟩⟩,⟨⟨Z960,Z4726,Z960,Z960⟩,⟨(R u102 Z1967 102),Z6007,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2834 127),Z6977,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1177 u88 88),(R Z5180 u78 78),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2318,(R (R Z6368 u24 24) u88 88),Z2318,Z2318⟩,⟨(R u63 Z3137 63),(R (R Z7403 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4242,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1471,Z5405,Z1471,Z1471⟩,⟨(R u113 Z2534 113),Z6540,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3258 127),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4542,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1657 u88 88),(R (R (R Z5781 u36 36) u100 100) u124 124),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2705 49),Z6776,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3489,Z7848,Z3489,Z3489⟩⟩,⟨⟨Z990,Z4771,Z990,Z990⟩,⟨(R Z2024 u104 104),Z6079,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2884 u24 24),(R (R (R Z7203 u24 24) u82 82) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3998,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1293 26),Z5205,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u106 Z2375 106),(R (R Z6389 u24 24) u88 88),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3189,(R (R Z7489 u24 24) u88 88),Z3189,Z3189⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4296,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1503,(R (R Z5469 u36 36) u100 100),Z1503,Z1503⟩,⟨(R u49 Z2550 49),Z6595,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3274 63),Z7567,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4583 u36 36) u100 100) u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,Z5867,Z1765,Z1765⟩,⟨Z2762,Z6808,Z2762,Z2762⟩,Z3536⟩,⟨⟨Z1027,(R (R Z4860 u36 36) u100 100),Z1027,Z1027⟩,⟨(R Z2104 u42 42),(R Z6212 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2927 49),(R Z7233 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3758⟩⟩,⟨⟨⟨Z258,(R Z4138 u78 78),Z258,Z258⟩,⟨Z1369,(R (R Z5273 u36 36) u100 100),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6428,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3218,(R (R Z7507 u24 24) u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u76 (R u74 Z606 74) 76),Z4440,(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,⟨(R u26 Z1519 26),(R (R (R Z5615 u36 36) u100 100) u124 124),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2610 49),(R Z6648 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3326,Z7666,Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4682,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1893 u38 38),Z5972,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2792,(R (R Z6932 u24 24) u88 88),Z2792,Z2792⟩,Z3613⟩,⟨⟨Z1075,(R Z5057 u78 78),Z1075,Z1075⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6272,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R Z2986 u42 42),(R Z7290 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3813,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1084,(R Z5069 u78 78),Z1084,Z1084⟩,⟨Z2193,(R (R Z6294 u24 24) u88 88),Z2193,Z2193⟩,⟨(R u63 Z3019 63),(R (R Z7307 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u102 Z277 102),(R (R (R Z4150 u36 36) u78 78) u100 100),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1382,(R Z5301 u124 124),Z1382,Z1382⟩,⟨Z2471,Z6446,Z2471,Z2471⟩,⟨Z3224,(R (R Z7512 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u76 Z611 76),Z4456,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1541,(R (R Z5668 u36 36) u100 100),Z1541,Z1541⟩,⟨(R u113 Z2624 113),Z6668,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3353,Z7681,Z3353,Z3353⟩⟩,⟨⟨Z887,Z4698,Z887,Z887⟩,⟨(R u102 Z1901 102),Z5982,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2798 102),(R (R Z6948 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3618⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z5142 u78 78),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R Z6352 u24 24) u88 88),(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨Z3087,Z7343,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z346 79),Z4192,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1412,(R (R Z5363 u36 36) u100 100),Z1412,Z1412⟩,⟨(R u49 Z2518 49),Z6496,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3247 63),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z694 u10 10),Z4504,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1627 u24 24),(R (R Z5764 u36 36) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2673 u36 36),(R Z6752 u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3451,Z7731,Z3451,Z3451⟩⟩,⟨⟨Z969,(R Z4753 u78 78),Z969,Z969⟩,⟨(R (R u102 Z1972 102) u104 104),Z6023,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2847 127),Z7035,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3663⟩⟩,⟨⟨⟨Z147,Z3885,Z147,Z147⟩,⟨(R u26 Z1236 26),(R Z5187 u78 78),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2343,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2343,Z2343⟩,⟨(R u127 Z3154 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4252,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1482,Z5439,Z1482,Z1482⟩,⟨(R u113 Z2539 113),Z6566,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3263 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4568 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5786 u36 36) u100 100) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2731 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3498⟩,⟨⟨Z1006,Z4780,Z1006,Z1006⟩,⟨Z2038,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2038,Z2038⟩,⟨(R Z2907 u88 88),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4018,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1303 26),(R (R Z5237 u36 36) u100 100),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u106 (R u102 Z2385 102) 106),(R (R Z6395 u24 24) u88 88),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3199,(R (R Z7496 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z557 79),(R Z4306 u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1508,(R Z5504 u124 124),Z1508,Z1508⟩,⟨(R u113 Z2572 113),(R Z6604 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3299 127),Z7587,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4588 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1808,(R Z5886 u82 82),Z1808,Z1808⟩,⟨(R Z2776 u38 38),Z6847,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3543⟩,⟨⟨Z1051,(R (R (R Z4866 u36 36) u100 100) u124 124),Z1051,Z1051⟩,⟨(R u106 Z2115 106),(R Z6232 u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2947 113),(R Z7243 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1094,(R Z5082 u78 78),Z1094,Z1094⟩,⟨Z2223,Z6312,Z2223,Z2223⟩,⟨(R u63 Z3031 63),(R (R Z7311 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z300,(R Z4168 u78 78),Z300,Z300⟩,⟨Z1392,(R Z5308 u124 124),Z1392,Z1392⟩,⟨Z2478,Z6456,Z2478,Z2478⟩,⟨Z3228,(R (R Z7517 u24 24) u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z621 15),Z4466,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1550 u78 78),(R (R Z5709 u36 36) u100 100),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u113 Z2635 113),Z6684,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3372,Z7687,Z3372,Z3372⟩⟩,⟨⟨Z939,Z4710,Z939,Z939⟩,⟨Z1923,Z5990,Z1923,Z1923⟩,⟨(R u63 Z2808 63),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3863,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z5151 u36 36) u78 78) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u76 Z2275 76),(R (R Z6359 u24 24) u88 88),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3095,Z7361,Z3095,Z3095⟩⟩,⟨⟨Z366,Z4210,Z366,Z366⟩,⟨(R u76 Z1437 76),(R (R Z5374 u36 36) u100 100),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u113 Z2527 113),Z6512,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3251 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4513 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1631 u24 24),(R (R Z5774 u36 36) u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2695 u124 124),(R Z6756 u82 82),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3458,Z7808,Z3458,Z3458⟩⟩,⟨⟨Z974,(R (R (R Z4758 u36 36) u78 78) u100 100),Z974,Z974⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6035 u82 82),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2855,(R Z7184 u82 82),Z2855,Z2855⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3927,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R (R Z1282 u73 73) u90 90),Z5195,(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨Z2348,(R (R Z6380 u24 24) u88 88),Z2348,Z2348⟩,⟨(R u127 Z3165 127),Z7429,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z429 u10 10),Z4270,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1495,Z5451,Z1495,Z1495⟩,⟨(R u49 Z2543 49),(R Z6574 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3267 63),(R (R Z7560 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4576 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5833 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3510⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R (R Z4803 u36 36) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6192 u82 82),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R (R Z7212 u24 24) u82 82) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4038,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1343,Z5254,Z1343,Z1343⟩,⟨Z2401,(R (R Z6400 u24 24) u88 88),Z2401,Z2401⟩,⟨Z3203,(R (R Z7500 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4330 u36 36) u100 100),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u26 Z1512 26),(R Z5508 u124 124),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2595 49),Z6619,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3318,Z7640,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z792 79),Z4636,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1814 u100 100),Z5947,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2781,(R Z6905 u82 82),Z2781,Z2781⟩,Z3575⟩,⟨⟨Z1059,(R Z4896 u124 124),Z1059,Z1059⟩,⟨(R u106 Z2170 106),Z6244,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2956 113),(R Z7254 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3831,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1110,(R (R (R Z5092 u36 36) u78 78) u100 100),Z1110,Z1110⟩,⟨Z2236,Z6320,Z2236,Z2236⟩,⟨(R u127 Z3061 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4176 u78 78),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1396 26),(R (R Z5317 u36 36) u100 100),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2502 u104 104),Z6472,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3234 63),(R (R Z7521 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4482,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5714 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2652,(R Z6714 u82 82),Z2652,Z2652⟩,⟨Z3392,Z7707,Z3392,Z3392⟩⟩,⟨⟨Z949,Z4718,Z949,Z949⟩,⟨(R u102 Z1958 102),Z5998,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2821 63),(R (R Z6957 u24 24) u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1171,(R (R (R (R Z5155 u36 36) u78 78) u100 100) u124 124),Z1171,Z1171⟩,⟨Z2303,(R (R Z6364 u24 24) u88 88),Z2303,Z2303⟩,⟨(R u63 Z3127 63),(R (R Z7400 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z378 u24 24),Z4236,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1464,(R (R Z5379 u36 36) u100 100),Z1464,Z1464⟩,⟨(R u113 Z2531 113),Z6526,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3255 127),(R (R Z7545 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4522,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1654 u88 88),(R (R Z5778 u36 36) u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z6765 u24 24) u88 88),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3465,(R Z7829 u104 104),Z3465,Z3465⟩⟩,⟨⟨Z984,(R (R Z4766 u78 78) u124 124),Z984,Z984⟩,⟨Z2002,(R (R Z6048 u24 24) u88 88),Z2002,Z2002⟩,⟨Z2880,(R Z7191 u82 82),Z2880,Z2880⟩,Z3686⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z3980 u78 78),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨(R u26 Z1289 26),Z5202,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2364,(R (R Z6386 u24 24) u88 88),Z2364,Z2364⟩,⟨Z3182,Z7445,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z530 15),Z4284,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1500,(R (R Z5465 u36 36) u100 100),Z1500,Z1500⟩,⟨(R u49 Z2547 49),Z6588,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3271 63),(R (R Z7564 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4580 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5855 u124 124),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2753,(R (R Z6803 u24 24) u88 88),Z2753,Z2753⟩,Z3524⟩,⟨⟨Z1023,(R (R Z4849 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2083,(R Z6203 u82 82),Z2083,Z2083⟩,⟨(R u49 Z2920 49),(R Z7216 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3742⟩⟩,⟨⟨⟨Z244,(R Z4124 u78 78),Z244,Z244⟩,⟨Z1361,(R (R Z5269 u36 36) u100 100),Z1361,Z1361⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6412,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3213,(R (R Z7504 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R (R Z4430 u36 36) u100 100),(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨Z1516,(R (R Z5611 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u49 Z2606 49),(R Z6632 u104 104),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3323,Z7659,Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4646,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1885,(R Z5964 u82 82),Z1885,Z1885⟩,⟨(R u102 Z2789 102),(R Z6914 u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3593⟩,⟨⟨Z1071,(R Z4901 u124 124),Z1071,Z1071⟩,⟨(R u106 Z2176 106),Z6260,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u26 Z2969 26),(R (R Z7276 u82 82) u104 104),(R u26 Z2969 26),(R u26 Z2969 26)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3845,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5127 u78 78),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2241,Z6336,Z2241,Z2241⟩,⟨Z3074,Z7331,Z3074,Z3074⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4184 u78 78) u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1403,(R Z5350 u124 124),Z1403,Z1403⟩,⟨(R u49 Z2509 49),Z6488,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3239 63),(R (R Z7527 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z680,Z4496,Z680,Z680⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5749,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2665,Z6728,Z2665,Z2665⟩,⟨Z3399,Z7725,Z3399,Z3399⟩⟩,⟨⟨Z964,Z4728,Z964,Z964⟩,⟨(R u102 Z1968 102),Z6008,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2837 127),Z6979,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1179 u88 88),(R Z5182 u78 78),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2319,(R (R Z6370 u24 24) u88 88),Z2319,Z2319⟩,⟨(R u63 Z3140 63),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4244,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1478,Z5408,Z1478,Z1478⟩,⟨(R u113 Z2535 113),(R Z6544 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3259 127),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4546 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1659,(R (R Z5782 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u49 Z2706 49),Z6778,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3491,Z7852,Z3491,Z3491⟩⟩,⟨⟨(R Z992 u24 24),Z4772,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R Z2025 u104 104),Z6084,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2885 u24 24),(R (R (R Z7204 u24 24) u82 82) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4002,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u26 Z1295 26),(R Z5206 u124 124),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u102 Z2376 102),(R (R Z6390 u24 24) u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3194,(R (R Z7490 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4298,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1504,(R (R Z5470 u36 36) u100 100),Z1504,Z1504⟩,⟨(R u49 Z2551 49),Z6596,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3292 127),Z7573,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4584 u36 36) u100 100) u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1786 u36 36),(R Z5868 u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2764,Z6824,Z2764,Z2764⟩,Z3538⟩,⟨⟨Z1038,(R (R Z4862 u36 36) u100 100),Z1038,Z1038⟩,⟨(R Z2107 u42 42),(R Z6216 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2930 49),(R Z7234 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3759⟩⟩,⟨⟨⟨Z261,(R Z4140 u78 78),Z261,Z261⟩,⟨Z1370,(R (R Z5274 u36 36) u100 100),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6432,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3220,(R (R Z7508 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u76 (R u74 Z607 74) 76),Z4446,(R u76 (R u74 Z607 74) 76),(R u76 (R u74 Z607 74) 76)⟩,⟨Z1520,(R (R Z5616 u36 36) u100 100),Z1520,Z1520⟩,⟨Z2619,(R Z6650 u104 104),Z2619,Z2619⟩,⟨Z3327,(R Z7668 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4688 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1894 u38 38),(R (R Z5974 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2793 102),Z6935,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3614⟩,⟨⟨Z1076,(R Z5060 u78 78),Z1076,Z1076⟩,⟨(R u106 (R u74 Z2181 74) 106),Z6276,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u106 Z2997 106),(R Z7291 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3816,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1085,(R (R Z5071 u78 78) u124 124),Z1085,Z1085⟩,⟨Z2197,(R (R Z6296 u24 24) u88 88),Z2197,Z2197⟩,⟨(R u63 Z3024 63),(R (R Z7308 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u102 Z283 102),(R (R (R Z4152 u36 36) u78 78) u100 100),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1388,Z5303,Z1388,Z1388⟩,⟨Z2472,Z6448,Z2472,Z2472⟩,⟨Z3225,(R (R Z7513 u24 24) u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u76 Z616 76),Z4458,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5669 u36 36) u100 100),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u113 Z2632 113),Z6672,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3357,Z7682,Z3357,Z3357⟩⟩,⟨⟨Z917,Z4700,Z917,Z917⟩,⟨(R u102 Z1905 102),Z5984,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2799 102),(R (R Z6949 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3859,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1129,(R Z5144 u78 78),Z1129,Z1129⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R Z6354 u24 24) u88 88),(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨Z3091,Z7349,Z3091,Z3091⟩⟩,⟨⟨Z349,Z4202,Z349,Z349⟩,⟨Z1425,Z5369,Z1425,Z1425⟩,⟨(R u49 Z2524 49),Z6498,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3248 127),(R (R Z7534 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z695,(R Z4508 u124 124),Z695,Z695⟩,⟨(R Z1628 u24 24),(R (R Z5765 u36 36) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2680,(R Z6753 u82 82),Z2680,Z2680⟩,⟨Z3452,Z7762,Z3452,Z3452⟩⟩,⟨⟨Z970,(R Z4755 u78 78),Z970,Z970⟩,⟨(R (R u102 Z1973 102) u104 104),Z6024,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2849 127),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3886,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u26 Z1238 26),(R (R Z5188 u78 78) u124 124),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2344,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2344,Z2344⟩,⟨(R u127 Z3162 127),(R (R Z7410 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4262,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1483,Z5440,Z1483,Z1483⟩,⟨(R u113 Z2540 113),Z6568,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3264,(R (R Z7557 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4570 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5787 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2732 113),(R (R Z6795 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3505⟩,⟨⟨Z1016,(R Z4782 u124 124),Z1016,Z1016⟩,⟨Z2039,(R Z6184 u82 82),Z2039,Z2039⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R (R Z7209 u24 24) u82 82) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4026,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1306 26),Z5243,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u106 Z2386 106),(R (R Z6396 u24 24) u88 88),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3200,(R (R Z7497 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R Z4308 u124 124),(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨Z1509,Z5505,Z1509,Z1509⟩,⟨(R u113 Z2573 113),Z6608,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3300 127),Z7626,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4628,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1809,Z5902,Z1809,Z1809⟩,⟨(R Z2777 u38 38),Z6882,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3563⟩,⟨⟨Z1052,(R (R Z4867 u36 36) u100 100),Z1052,Z1052⟩,⟨(R Z2135 u73 73),Z6236,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u113 Z2952 113),(R Z7244 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,(R Z5083 u78 78),Z1095,Z1095⟩,⟨Z2224,Z6314,Z2224,Z2224⟩,⟨(R u63 Z3037 63),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4170 u78 78),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1393,Z5309,Z1393,Z1393⟩,⟨Z2479,Z6460,Z2479,Z2479⟩,⟨Z3229,(R (R Z7518 u24 24) u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z622 15),Z4468,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1551 u78 78) u90 90),(R (R Z5711 u36 36) u100 100),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u113 Z2636 113),Z6688,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3375,(R Z7690 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z940,Z4712,Z940,Z940⟩,⟨(R u102 Z1955 102),Z5992,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2811 63),(R (R Z6954 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3864,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1154 u24 24),(R (R (R Z5152 u36 36) u78 78) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 (R u76 Z2281 76) 106),(R (R Z6360 u24 24) u88 88),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3096,Z7392,Z3096,Z3096⟩⟩,⟨⟨Z368,(R (R Z4214 u36 36) u100 100),Z368,Z368⟩,⟨(R (R Z1442 u90 90) u124 124),(R (R Z5376 u36 36) u100 100),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u113 Z2528 113),Z6516,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3252 127),(R (R Z7538 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4514 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1644,(R (R Z5775 u36 36) u100 100),Z1644,Z1644⟩,⟨(R Z2696 u100 100),(R Z6760 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3460,Z7811,Z3460,Z3460⟩⟩,⟨⟨Z978,(R Z4763 u78 78),Z978,Z978⟩,⟨Z1977,Z6040,Z1977,Z1977⟩,⟨Z2859,(R Z7185 u82 82),Z2859,Z2859⟩,Z3680⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3943,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1283 u90 90),Z5196,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2351,(R (R Z6382 u24 24) u88 88),Z2351,Z2351⟩,⟨(R u127 Z3166 127),Z7440,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z512,(R (R Z4274 u36 36) u100 100),Z512,Z512⟩,⟨Z1496,(R Z5452 u124 124),Z1496,Z1496⟩,⟨(R u49 Z2544 49),(R Z6576 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3268 63),(R (R Z7561 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4577 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1712,(R Z5835 u124 124),Z1712,Z1712⟩,⟨(R u113 Z2744 113),(R (R Z6800 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3512⟩,⟨⟨(R Z1020 u82 82),(R Z4811 u124 124),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6194 u82 82),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2912,(R (R (R Z7213 u24 24) u82 82) u88 88),Z2912,Z2912⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4042 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1355,(R (R Z5258 u36 36) u100 100),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6406,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3208,(R (R Z7501 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z4332 u36 36) u100 100),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u26 Z1513 26),(R (R Z5598 u36 36) u100 100),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2596 49),Z6623,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3319,Z7642,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z793 79),Z4638,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1815 u100 100),Z5956,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2782 102),(R Z6906 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3578⟩,⟨⟨Z1063,Z4897,Z1063,Z1063⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6248,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u113 Z2958 113),(R Z7255 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3832,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1111,(R Z5098 u78 78),Z1111,Z1111⟩,⟨Z2237,(R Z6322 u104 104),Z2237,Z2237⟩,⟨(R u127 Z3062 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4178 u78 78),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1398 26),Z5341,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2503,Z6474,Z2503,Z2503⟩,⟨(R u63 Z3235 63),(R (R Z7522 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4484,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5715 u36 36) u100 100) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2654,(R (R Z6717 u24 24) u88 88),Z2654,Z2654⟩,⟨Z3393,Z7718,Z3393,Z3393⟩⟩,⟨⟨Z951,Z4720,Z951,Z951⟩,⟨(R u102 Z1959 102),(R Z6002 u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2824 63),(R (R Z6958 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1174,(R (R (R Z5156 u36 36) u78 78) u100 100),Z1174,Z1174⟩,⟨Z2304,(R (R Z6366 u24 24) u88 88),Z2304,Z2304⟩,⟨(R u63 Z3128 63),(R (R Z7401 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z380,Z4238,Z380,Z380⟩,⟨Z1465,(R (R (R Z5380 u36 36) u100 100) u124 124),Z1465,Z1465⟩,⟨(R u113 Z2532 113),Z6534,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3256 127),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4534,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1655,(R (R Z5779 u36 36) u100 100),Z1655,Z1655⟩,⟨Z2700,Z6767,Z2700,Z2700⟩,⟨Z3467,(R Z7831 u104 104),Z3467,Z3467⟩⟩,⟨⟨Z985,(R Z4767 u78 78),Z985,Z985⟩,⟨Z2015,Z6056,Z2015,Z2015⟩,⟨(R Z2882 u24 24),(R (R Z7195 u82 82) u104 104),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3688⟩⟩,⟨⟨⟨Z194,Z3982,Z194,Z194⟩,⟨(R u26 Z1290 26),Z5203,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6387 u24 24) u88 88),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3183,Z7479,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z531 15),Z4290,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1501 26),(R (R Z5467 u36 36) u100 100),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2548 49),Z6591,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3272 63),(R (R Z7565 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4581 u36 36) u100 100) u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5863,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2755,(R (R Z6804 u24 24) u88 88),Z2755,Z2755⟩,Z3525⟩,⟨⟨Z1025,Z4855,Z1025,Z1025⟩,⟨Z2095,(R Z6204 u82 82),Z2095,Z2095⟩,⟨(R u49 Z2921 49),(R Z7226 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3746⟩⟩,⟨⟨⟨Z247,(R Z4126 u78 78),Z247,Z247⟩,⟨Z1364,(R (R Z5271 u36 36) u100 100),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6416,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3214,(R (R (R Z7505 u24 24) u88 88) u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u76 (R u74 Z604 74) 76),(R (R Z4432 u36 36) u100 100),(R u76 (R u74 Z604 74) 76),(R u76 (R u74 Z604 74) 76)⟩,⟨(R u26 Z1517 26),(R (R Z5613 u36 36) u100 100),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2608 49),(R Z6636 u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3324,Z7662,Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4648,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1886,Z5968,Z1886,Z1886⟩,⟨Z2790,(R (R Z6918 u24 24) u88 88),Z2790,Z2790⟩,Z3594⟩,⟨⟨Z1072,Z4902,Z1072,Z1072⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6264,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u26 Z2972 26),(R Z7286 u82 82),(R u26 Z2972 26),(R u26 Z2972 26)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3847,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R (R Z5128 u36 36) u78 78) u100 100),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2242,Z6344,Z2242,Z2242⟩,⟨Z3083,Z7332,Z3083,Z3083⟩⟩,⟨⟨(R u79 Z341 79),(R Z4186 u78 78),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1405 26),Z5352,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u49 Z2510 49),Z6490,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3241 63),(R (R Z7528 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z691,Z4498,Z691,Z691⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5752 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2670 u36 36),(R Z6748 u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3405,Z7726,Z3405,Z3405⟩⟩,⟨⟨Z965,(R Z4730 u124 124),Z965,Z965⟩,⟨(R u102 Z1969 102),Z6012,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2840 127),Z6981,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1180 u88 88),(R Z5183 u78 78),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2330,(R (R Z6371 u24 24) u88 88),Z2330,Z2330⟩,⟨(R u127 Z3151 127),(R (R Z7406 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4247 u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1479,Z5409,Z1479,Z1479⟩,⟨(R u113 Z2536 113),Z6548,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3260 127),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4550,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5783 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),(R (R Z6779 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3493⟩,⟨⟨(R Z995 u24 24),Z4773,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2027 u104 104),Z6100,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2886,(R (R (R Z7205 u24 24) u82 82) u88 88),Z2886,Z2886⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4006,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1297 26),Z5207,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z6391 u24 24) u88 88),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3195,(R (R Z7491 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4300,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u26 Z1505 26),(R (R (R Z5471 u36 36) u100 100) u124 124),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2568 113),Z6598,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3293 127),Z7577,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4585 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1787 u36 36),(R Z5869 u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2768,Z6826,Z2768,Z2768⟩,Z3539⟩,⟨⟨Z1045,(R (R Z4863 u36 36) u100 100),Z1045,Z1045⟩,⟨(R Z2108 u42 42),(R Z6220 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2932 49),(R Z7235 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3760⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4142 u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1371,(R (R (R Z5275 u36 36) u100 100) u124 124),Z1371,Z1371⟩,⟨Z2454,Z6436,Z2454,Z2454⟩,⟨Z3221,(R (R Z7509 u24 24) u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u76 Z608 76),Z4450,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1528,(R (R Z5653 u36 36) u100 100),Z1528,Z1528⟩,⟨(R u113 Z2621 113),Z6655,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3328,(R Z7669 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4692,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1896 u38 38),(R (R Z5976 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2794,(R Z6939 u104 104),Z2794,Z2794⟩,Z3615⟩,⟨⟨Z1081,(R Z5062 u78 78),Z1081,Z1081⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6280,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u106 Z3008 106),(R Z7292 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28509 ok28509)
